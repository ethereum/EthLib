module

public import EthLib.Execution.Proofs.Blocks.AccessListComplete
public import EthLib.Execution.Proofs.Transactions.FrameNoninterference
public import EthLib.Execution.Proofs.Transactions.FrameValidity
import EthLib.Execution.Proofs.Evm.Gas.Prices
import EthLib.Execution.Proofs.Transactions.FrameReceiptTransport
import Mathlib.Data.List.Forall2

/-!
# `Execution.Proofs.Blocks.AccessListFrameReceipts`

An accepted EIP-8141 frame transaction names its sender, payer, and coinbase in the access list.

Each frame target is named too unless it is a native verifier proof, skipped, or unaffordable.

This holds across atomic batch rollbacks.
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.FrameTransactions
open EthLib.Execution.State
open EthLib.Execution.Transactions

/-- A frame target is named in the block access list unless exempt. -/
def FrameTargetRequired (fork : Fork) (tx : FrameTransaction) (bal : BlockAccessList)
    (f : Frame) (r : FrameReceipt) : Prop :=
  let a := tx.resolveTarget f
  let budget := f.limits.execution.toNat
  bal.NamesAccount a ∨ (f.mode = .proof ∧ isProtocolVerifier fork a = true) ∨
    ((f.mode = .default ∨ f.mode = .sender) ∧
      (r = skippedReceipt ∨ (r = failedReceipt budget ∧
        budget < accountAccessCost fork (AccessKind.of a (precompileAddresses fork)))))

variable {fork : Fork} {blockEnv : BlockEnvironment fork} {env : FrameTxEnv}
  {price : Nat} {pre : Address → Option Address} {i : Nat} {f : Frame} {run : FrameRun}
  {out : FrameOutcome} {bal : BlockAccessList} {tx : FrameTransaction}
  {used : BlockGas} {state : TransactionState} {inc : FrameIncluded fork}

private theorem ordinaryMode {m : FrameMode} (hp : m ≠ .proof) (hv : m ≠ .verify) :
    m = .default ∨ m = .sender := by
  cases m <;> simp_all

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

-- Recording a contract verifier twice has the same effect as recording it once.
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
    (hv : ¬(f.mode = .verify ∧ out.receipt.status = .failure))
    (reads : ∀ a ∈ out.run.state.accountReads, bal.NamesAccount a) :
    FrameTargetRequired fork env.tx bal f out.receipt := by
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
    exact .inr (.inr ⟨ordinaryMode hm (fun he => hv ⟨he, rfl⟩), .inr
      ⟨rfl, Nat.lt_of_lt_of_le low (accessBound blockEnv run _)⟩⟩)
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

private theorem FrameTargetRequired.adjust {r : FrameReceipt}
    (h : FrameTargetRequired fork tx bal f r)
    (g : FrameReceipt → FrameReceipt) (hs : g skippedReceipt = skippedReceipt)
    (hf : ∀ n, g (failedReceipt n) = failedReceipt n) :
    FrameTargetRequired fork tx bal f (g r) := by
  refine h.imp_right (Or.imp_right ?_)
  rintro ⟨hm, rfl | ⟨rfl, low⟩⟩
  · exact ⟨hm, .inl hs⟩
  · exact ⟨hm, .inr ⟨hf _, low⟩⟩

private theorem refundRequired {fs : List Frame} {rs : List FrameReceipt}
    (h : List.Forall₂ (FrameTargetRequired fork tx bal) fs rs)
    (refunds : Std.ExtTreeMap Nat Nat) :
    List.Forall₂ (FrameTargetRequired fork tx bal) fs (applyRefunds rs refunds) := by
  delta applyRefunds
  rw [List.forall₂_iff_get] at h ⊢
  refine ⟨by simp [h.1], fun j hj hr => ?_⟩
  have pair := h.2 j hj (by simpa using hr)
  simp only [List.get_eq_getElem, List.getElem_mapIdx]
  exact pair.adjust (fun r =>
    { r with gasUsed := { r.gasUsed with state := r.gasUsed.state - refunds.getD j 0 } })
    (by delta skippedReceipt; simp) (by delta failedReceipt; simp)

private theorem rollbackRequired {p : FrameCheckpoint}
    -- The receipts before rollback satisfy the requirement.
    (h : List.Forall₂ (FrameTargetRequired fork tx bal)
      (tx.frames.take i) run.receipts)
    -- The checkpoint prefix satisfies the requirement.
    (hp : List.Forall₂ (FrameTargetRequired fork tx bal)
      (tx.frames.take p.first) p.run.receipts)
    -- The checkpoint lies at or before the current frame index.
    (le : p.first ≤ i) :
    -- The receipts after rollback still satisfy the requirement.
    List.Forall₂ (FrameTargetRequired fork tx bal)
      (tx.frames.take i) (run.rollback p).receipts := by
  have split := List.take_append_drop p.first (tx.frames.take i)
  rw [List.take_take, Nat.min_eq_left le] at split
  rw [← split]
  exact List.rel_append hp (List.forall₂_map_right_iff.mpr
    ((List.forall₂_drop p.first h).imp fun _ _ hr => hr.adjust FrameReceipt.unrolled rfl
      (fun _ => rfl)))

private def CanSkip (tx : FrameTransaction) (i : Nat) : Prop :=
  ∀ f, tx.frames[i]? = some f → f.mode = .default ∨ f.mode = .sender

private theorem canSkipNext {v : FrameValidation} (valid : validateFrameTransaction fork tx = .ok v)
    (get : tx.frames[i]? = some f) (batch : f.flags.atomicBatch = true) : CanSkip tx (i + 1) := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp get
  obtain ⟨hj, -, hv⟩ := (validateFrameTransaction_batchesAndApprovals valid i hi).1 batch
  intro next hn
  obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hn
  refine ordinaryMode (fun hp => ?_) hv
  obtain ⟨earlier, flags⟩ := validateFrameTransaction_proofFrames valid
  have prev := earlier (i + 1) i hj (Nat.lt_succ_self _) hp
  rw [(flags _ (List.getElem_mem hi) prev).2.2.1] at batch
  cases batch

private def Aligned (fork : Fork) (tx : FrameTransaction) (bal : BlockAccessList)
    (i : Nat) (loop : FrameLoop) : Prop :=
  List.Forall₂ (FrameTargetRequired fork tx bal) (tx.frames.take i) loop.run.receipts ∧
    (∀ p, loop.batch = some p → p.first ≤ i ∧
      List.Forall₂ (FrameTargetRequired fork tx bal)
        (tx.frames.take p.first) p.run.receipts) ∧
    (loop.skip = true → CanSkip tx i)

private theorem runRequired {v : FrameValidation} {fs : List Frame} {loop : FrameLoop}
    (valid : validateFrameTransaction fork env.tx = .ok v)
    (reads : ∀ a ∈ run.state.accountReads, bal.NamesAccount a)
    (h : runFrames fork blockEnv env price pre fs i loop = .ok run)
    (hd : env.tx.frames.drop i = fs) (inv : Aligned fork env.tx bal i loop) :
    List.Forall₂ (FrameTargetRequired fork env.tx bal) env.tx.frames run.receipts := by
  induction fs generalizing i loop with
  | nil =>
    cases h
    rw [← List.take_of_length_le (List.drop_eq_nil_iff.mp hd)]
    exact inv.1
  | cons f rest ih =>
    have get : env.tx.frames[i]? = some f := by rw [← List.head?_drop, hd]; rfl
    have tail : env.tx.frames.drop (i + 1) = rest := by rw [← List.tail_drop, hd]; rfl
    have take : env.tx.frames.take (i + 1) = env.tx.frames.take i ++ [f] := by
      rw [List.take_add_one, get]; rfl
    have next := canSkipNext valid get
    rw [runFrames] at h
    generalize opening : (if f.flags.atomicBatch = true ∧ loop.batch.isNone = true then
      { loop with batch := some ⟨i, loop.run⟩ } else loop) = active at h
    obtain ⟨aligned, points, skip⟩ : Aligned fork env.tx bal i active := by
      rw [← opening]
      split
      · refine ⟨inv.1, fun p hp => ?_, inv.2.2⟩
        cases hp
        exact ⟨Nat.le_refl _, inv.1⟩
      · exact inv
    have keep : ∀ p, active.batch = some p → p.first ≤ i + 1 ∧
        List.Forall₂ (FrameTargetRequired fork env.tx bal)
          (env.tx.frames.take p.first) p.run.receipts :=
      fun p hp => ⟨Nat.le_succ_of_le (points p hp).1, (points p hp).2⟩
    by_cases hs : active.skip = true
    · rw [ite_eq_left hs] at h
      have pair : FrameTargetRequired fork env.tx bal f skippedReceipt :=
        .inr (.inr ⟨skip hs _ get, .inl rfl⟩)
      have added := List.rel_append aligned (List.Forall₂.cons pair .nil)
      simp only [← take] at added
      refine ih h tail ?_
      split
      · rename_i hb
        exact ⟨added, keep, fun _ => next hb⟩
      · exact ⟨added, (fun _ hp => nomatch hp), fun hs => nomatch hs⟩
    rw [ite_eq_right hs] at h
    extract_lets r0 src run0 ends jp at h
    split at h
    · cases h
    obtain ⟨out, hout, h⟩ := bind_ok_iff.mp h
    have step := mapError_ok_iff.mp hout
    extract_lets receipt r1 st1 journal1 r2 l1 l2 jp2 jp3 at h
    split at h
    · cases h
    rename_i hp
    change (if _ then _ else _) = _ at h
    split at h
    · cases h
    rename_i hv
    -- Even a rollback retains the reads made by the frame that failed.
    have pair := frameRequired step hp hv (bal := bal) (by
      intro a ha
      refine reads a ((runFrames_readsLe rest (i + 1) l2 run h).accountReads a ?_)
      dsimp only [l2, l1]
      rcases Option.eq_none_or_eq_some active.batch with he | ⟨p, he⟩
      · simp only [he]; exact ha
      · simp only [he]; repeat' split
        all_goals exact ha)
    have prior : List.Forall₂ (FrameTargetRequired fork env.tx bal)
        (env.tx.frames.take i) out.run.receipts := by
      rw [executeFrame_run_receipts step]; exact aligned
    have done : List.Forall₂ (FrameTargetRequired fork env.tx bal) (env.tx.frames.take (i + 1))
        r2.receipts := by
      rw [take]
      exact List.rel_append (refundRequired prior _) (.cons pair .nil)
    refine ih (loop := l2) h tail ?_
    dsimp only [l2, l1]
    have noSkip : active.skip = true → CanSkip env.tx (i + 1) := fun he => (hs he).elim
    rcases Option.eq_none_or_eq_some active.batch with he | ⟨p, he⟩
    · simp only [he]
      exact ⟨done, (fun _ h => nomatch h), noSkip⟩
    · have back := rollbackRequired (run := r2) done (keep p he).2 (keep p he).1
      simp only [he]
      split
      · split
        · exact ⟨back, (fun _ h => nomatch h), noSkip⟩
        · rename_i more
          refine ⟨back, fun q hq => ?_, fun _ => next (by simpa [ends, he] using more)⟩
          cases hq
          exact keep p he
      · split
        · exact ⟨done, (fun _ h => nomatch h), noSkip⟩
        · refine ⟨done, fun q hq => ?_, noSkip⟩
          cases hq
          exact keep p he

private theorem transactionRequired {res : FrameTxOutput} {base blob : Nat}
    (hc : checkFrameInclusion blockEnv.chainId blockEnv used state tx = .ok inc)
    (h : processFrameTransaction fork blockEnv inc.validation (inc.env tx) inc.fees
      base blob inc.state pre = .ok res)
    (reads : ∀ a ∈ res.state.accountReads, bal.NamesAccount a) :
    (∀ a ∈ [tx.sender, res.payer, blockEnv.coinbase], bal.NamesAccount a) ∧
      List.Forall₂ (FrameTargetRequired fork tx bal) tx.frames res.receipts := by
  have valid := validateFrameTransaction_of_check (checkFrameInclusion_ok hc).1
  have sender := (readsLe_processFrameTransaction h).accountReads _ (reads_checkFrameInclusion hc)
  unfold processFrameTransaction at h
  obtain ⟨run, hr, h⟩ := bind_ok_iff.mp h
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
    simp only [(TransactionState.reads_createEther (mapError_ok_iff.mp ht)).1,
      (TransactionState.reads_createEther (mapError_ok_iff.mp hp)).1,
      Std.ExtTreeSet.mem_insert, Std.compare_eq_iff_eq] at reads
    refine ⟨?_, runRequired (env := inc.env tx) valid (fun a ha => reads a (.inr (.inr ha)))
      hr rfl ⟨.nil, (fun _ h => nomatch h), fun h => nomatch h⟩⟩
    simp only [List.forall_mem_cons]
    exact ⟨named, reads _ (.inr (.inl rfl)), reads _ (.inl rfl), fun _ h => nomatch h⟩

/-- A frame transaction receipt determines accounts that its block access list names. -/
theorem applyBody_frameReceipt_namesAccounts {fork : Fork} {config : ChainConfig}
    {env : BlockEnvironment fork} {block : Block fork Transaction} {start : BlockState}
    {out : BlockOutput fork}
    -- The full body executes successfully.
    (h : applyBody config env block start = .ok out)
    -- The transaction at index `i` is a frame transaction.
    {i : Nat} {tx : FrameTransaction} (htx : block.transactions[i]? = some (.frame tx)) :
    -- Its receipt identifies the payer and the settled frames, even after atomic rollback.
    let bal := out.body.accessListBuilder.build
    ∃ (since : Fork.hegota ≤ fork) (gas : Nat) (payer : Address) (rs : List FrameReceipt),
      -- The receipt at index `i` is a frame receipt for the Hegota fork or later.
      out.receipts[i]? = some (.frame, .frame since gas payer rs) ∧
      -- The sender, payer and coinbase are named in the block access list.
      (∀ a ∈ [tx.sender, payer, env.coinbase], bal.NamesAccount a) ∧
      -- Each frame target is named unless it is a native proof, skipped, or unaffordable.
      List.Forall₂ (FrameTargetRequired fork tx bal) tx.frames rs := by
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
