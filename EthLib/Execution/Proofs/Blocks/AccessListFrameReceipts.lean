module

public import EthLib.Execution.Proofs.Blocks.AccessListComplete
import EthLib.Execution.Proofs.Transactions.FrameNoninterference
import EthLib.Execution.Proofs.Evm.Gas.Prices
import EthLib.Execution.Proofs.Transactions.FrameReceiptTransport

/-!
# `Execution.Proofs.Blocks.AccessListFrameReceipts`

An accepted EIP-8141 frame transaction puts its sender, payer and coinbase in the block access list.

Each frame target is named too, unless its receipt exempts it or it verifies a proof natively.

This holds across atomic batch rollbacks.

Sources: [protocol verifiers][verifiers] and [behavior] in EIP-8141, [gas checks][gas] in EIP-7928.

[verifiers]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#protocol-verifiers
[behavior]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#behavior
[gas]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-7928.md#gas-validation-before-state-access
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.FrameTransactions
open EthLib.Execution.State
open EthLib.Execution.Transactions

/-- The target of a frame is named in the block access list, or one of three exemptions holds.

The exemptions read only the transaction, the frame, its receipt and the fork. -/
def FrameTargetNamedOrExempt (fork : Fork) (tx : FrameTransaction) (bal : BlockAccessList)
    (receipt : FrameReceipt) (frame : Frame) : Prop :=
  let target := tx.resolveTarget frame
  let budget := frame.limits.execution.toNat
  bal.NamesAccount target ∨
    -- EIP-8141, Protocol Verifiers: native evaluation in a proof frame reads no state.
    (frame.mode = .proof ∧ isProtocolVerifier fork target = true) ∨
    -- EIP-8141, Behavior: a frame of a failed atomic batch is skipped, and never runs.
    receipt = skippedReceipt ∨
    -- EIP-8141, Behavior: a frame that cannot pay the access charge halts.
    -- EIP-7928: an access that fails its gas check is not recorded.
    -- A frame that halts later with its whole budget used is exempt too.
    (receipt = failedReceipt budget ∧
      -- The receipt hides the warm set, so this takes the largest charge.
      budget < accountAccessCost fork (AccessKind.of target (precompileAddresses fork)))

variable {fork : Fork} {blockEnv : BlockEnvironment fork} {env : FrameTxEnv}
  {price : Nat} {pre : Address → Option Address} {i : Nat} {f : Frame} {run : FrameRun}
  {out : FrameOutcome} {bal : BlockAccessList} {tx : FrameTransaction}
  {used : BlockGas} {state : TransactionState} {inc : FrameIncluded fork}

-- The warm set of a frame holds the precompiles, so its access charge is at most the largest one.
private theorem accessBound (env : BlockEnvironment fork) (run : FrameRun) (a : Address) :
    accountAccessCost fork (AccessKind.of a (frameWarm fork env run)) ≤
      accountAccessCost fork (AccessKind.of a (precompileAddresses fork)) := by
  unfold AccessKind.of
  by_cases hw : a ∈ frameWarm fork env run
  · rw [ite_eq_left hw]
    exact accountAccessCost_le _ _
  have hp : a ∉ precompileAddresses fork := fun h =>
    hw (Std.ExtTreeSet.mem_insertMany_list.mpr (.inr (List.contains_iff_mem.mpr h)))
  simp only [ite_eq_right hw, ite_eq_right hp, Nat.le_refl]

-- Recording the read of a contract verifier twice has the same effect as recording it once.
private theorem claimRead
    (h : proveClaim fork blockEnv env price pre i f run = .ok (true, state))
    (hn : ¬isProtocolVerifier fork (env.tx.resolveTarget f) = true) :
    env.tx.resolveTarget f ∈ state.accountReads := by
  have hr : proveClaim fork blockEnv env price pre i f
      { run with state := run.state.recordAccountRead (env.tx.resolveTarget f) } =
      .ok (true, state) := by
    unfold proveClaim at h ⊢
    dsimp only at h ⊢
    split at h
    · cases h
    rename_i hb
    rw [ite_eq_right hb, ite_eq_right hn, TransactionState.recordAccountRead_recordAccountRead]
    exact h
  exact (proveClaim_readsMore hr).readsLe.accountReads _
    ((TransactionState.mem_accountReads_recordAccountRead _ _ _).mpr (.inl rfl))

private theorem frameRequired
    (h : executeFrame fork blockEnv env price pre i f run = .ok out)
    (hp : ¬(f.mode = .proof ∧ out.receipt.status = .failure))
    (reads : ∀ a ∈ out.run.state.accountReads, bal.NamesAccount a) :
    FrameTargetNamedOrExempt fork env.tx bal out.receipt f := by
  unfold executeFrame at h
  dsimp only at h
  rcases frameResult_cases h with ⟨hm, h⟩ | ⟨hm, h⟩
  · obtain ⟨⟨holds, state⟩, hc, h⟩ := bind_ok_iff.mp h
    cases h
    by_cases hn : isProtocolVerifier fork (env.tx.resolveTarget f) = true
    · exact .inr (.inl ⟨hm, hn⟩)
    cases holds
    · exact (hp ⟨hm, rfl⟩).elim
    · exact .inl (reads _ (claimRead hc hn))
  rcases frameResult_cases h with ⟨low, h⟩ | ⟨paid, h⟩
  · cases h
    exact .inr (.inr (.inr ⟨rfl, Nat.lt_of_lt_of_le low (accessBound blockEnv run _)⟩))
  -- The warm set depends on the journal, not on the reads of the transaction.
  have hr : executeFrame fork blockEnv env price pre i f
      { run with state := run.state.recordAccountRead (env.tx.resolveTarget f) } = .ok out := by
    unfold executeFrame frameWarm
    unfold frameWarm at paid
    dsimp only
    rw [ite_eq_right hm, ite_eq_right paid, TransactionState.recordAccountRead_recordAccountRead]
    exact h
  exact .inl (reads _ ((FrameSteps.executeFrame_readsLe hr).accountReads _
    ((TransactionState.mem_accountReads_recordAccountRead _ _ _).mpr (.inl rfl))))

-- A refill or an unrolled batch keeps a skipped or failed receipt as it was.
private theorem FrameTargetNamedOrExempt.adjust {r : FrameReceipt}
    (h : FrameTargetNamedOrExempt fork tx bal r f)
    (g : FrameReceipt → FrameReceipt) (hs : g skippedReceipt = skippedReceipt)
    (hf : ∀ n, g (failedReceipt n) = failedReceipt n) :
    FrameTargetNamedOrExempt fork tx bal (g r) f := by
  refine h.imp_right (Or.imp_right (Or.imp (fun hr => ?_) fun ⟨hr, low⟩ => ⟨?_, low⟩))
  · rw [hr, hs]
  · rw [hr, hf]

private theorem transactionRequired {res : FrameTxOutput} {base blob : Nat}
    (hc : checkFrameInclusion blockEnv.chainId blockEnv used state tx = .ok inc)
    (h : processFrameTransaction fork blockEnv inc.validation (inc.env tx) inc.fees
      base blob inc.state pre = .ok res)
    (reads : ∀ a ∈ res.state.accountReads, bal.NamesAccount a) :
    (∀ a ∈ [tx.sender, res.payer, blockEnv.coinbase], bal.NamesAccount a) ∧
      List.Forall₂ (FrameTargetNamedOrExempt fork tx bal) res.receipts tx.frames := by
  have sender := (readsLe_processFrameTransaction h).accountReads _ (reads_checkFrameInclusion hc)
  refine ⟨?_, processFrameTransaction_receipts_forall₂ (fun _ _ => .inr (.inr (.inl rfl)))
    (fun _ _ hr => hr.adjust FrameReceipt.unrolled rfl fun _ => rfl)
    (fun _ _ n hr => hr.adjust
      (fun r => { r with gasUsed := { r.gasUsed with state := r.gasUsed.state - n } })
      (by delta skippedReceipt; simp) (by delta failedReceipt; simp))
    (fun _ _ _ _ _ hf hp _ hr => frameRequired hf hp fun a ha => reads a (hr.accountReads a ha))
    h⟩
  unfold processFrameTransaction at h
  obtain ⟨run, -, h⟩ := bind_ok_iff.mp h
  cases hpayer : run.st.payer with
  | none =>
    simp [hpayer] at h
  | some payer =>
    simp only [hpayer] at h
    obtain ⟨paid, hp, h⟩ := bind_ok_iff.mp h
    obtain ⟨tipped, ht, h⟩ := bind_ok_iff.mp h
    cases h
    have named := reads _ sender
    change ∀ a ∈ tipped.accountReads, bal.NamesAccount a at reads
    -- The payer gets its refund and the coinbase its tip, and each credit reads its target.
    simp only [(TransactionState.reads_createEther (mapError_ok_iff.mp ht)).1,
      (TransactionState.reads_createEther (mapError_ok_iff.mp hp)).1,
      Std.ExtTreeSet.mem_insert, Std.compare_eq_iff_eq] at reads
    simp only [List.forall_mem_cons]
    exact ⟨named, reads _ (.inr (.inl rfl)), reads _ (.inl rfl), fun _ h => nomatch h⟩

/-- An accepted frame transaction names its sender, payer, coinbase and each target not exempt. -/
theorem applyBody_namesAccount_frame {fork : Fork} {config : ChainConfig}
    {env : BlockEnvironment fork} {block : Block fork Transaction} {start : BlockState}
    {out : BlockOutput fork}
    -- The full body executes successfully.
    (h : applyBody config env block start = .ok out)
    -- The transaction at index `i` is a frame transaction.
    {i : Nat} {tx : FrameTransaction} (htx : block.transactions[i]? = some (.frame tx)) :
    -- The block access list that the body builds.
    let bal := out.body.accessListBuilder.build
    -- Its receipt gives the payer and the frame receipts, even after an atomic rollback.
    ∃ (since : Fork.hegota ≤ fork) (gas : Nat) (payer : Address) (rs : List FrameReceipt),
      -- The receipt at index `i` is a frame receipt, from Hegotá.
      out.receipts[i]? = some (.frame, .frame since gas payer rs) ∧
      -- The sender, payer and coinbase are named in the block access list.
      (∀ a ∈ [tx.sender, payer, env.coinbase], bal.NamesAccount a) ∧
      -- Each frame target is named, or its frame, its receipt and the fork exempt it.
      List.Forall₂ (FrameTargetNamedOrExempt fork tx bal) rs tx.frames := by
  obtain ⟨run, rfl⟩ := applyBody_steps h
  obtain ⟨hi, get⟩ := List.getElem?_eq_some_iff.mp htx
  obtain ⟨before, after, hb, step, ext, rest, eq⟩ := (applyTransactions_steps
    (fun a b => a.body.accessListBuilder.Extends b.body.accessListBuilder ∧
      List.IsPrefix a.receipts b.receipts)
    (fun _ => ⟨.refl _, List.prefix_refl _⟩)
    (fun ab bc => ⟨ab.1.trans bc.1, ab.2.trans bc.2⟩)
    (fun hs => by
      obtain ⟨_, hr, -⟩ := applyBodyTransaction_receipts hs
      exact ⟨applyBodyTransaction_extends hs, by rw [hr]; exact List.prefix_append _ _⟩)
    run.txsOk).2 i hi
  rw [get, applyBodyTransaction_unfold] at step
  obtain ⟨inc, finished, hc, hf, join, -, -, recs, -⟩ := applyFrameTransaction_eq_ok step
  obtain ⟨_, -, withdraw⟩ := run.withdrawnOk (Nat.le_trans (by decide) inc.since)
  have hw : run.txs.body.accessListBuilder.Extends run.withdrawn.accessListBuilder :=
    (BodyState.joinCall_covers withdraw).1
  have final := ext.trans (hw.trans (blockRequests_covers run.requestedOk).1)
  have covers := ((BodyState.joinCall_covers join).2.mono final).build
  refine ⟨inc.since, after.cumulativeGasUsed, finished.payer, finished.receipts, ?_,
    transactionRequired hc hf covers.accountRead⟩
  have len : before.receipts.length = i := by
    rw [applyTransactions_receipts_length hb, List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
  change run.txs.receipts[i]? = _
  simp [← eq, recs, List.append_assoc, len]

end EthLib.Execution.Blocks
