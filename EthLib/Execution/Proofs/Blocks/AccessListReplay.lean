module

public import EthLib.Execution.Proofs.Blocks.TransactionsFromAccessList
import EthLib.Execution.Proofs.Blocks.CodeRules

/-!
# Proofs: replay of the transactions of a block from its access list

From Paris, transactions give the same output on two states before the block, up to those states.

The block states of the body on the two must agree on what the final list names.

The transactions may include frame transactions, which EIP-8141 brings in at Hegotá.

Sources: [EIP-7928, Scope and Inclusion][bal], and [EIP-8141, Behavior][frames].

[bal]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-7928.md#scope-and-inclusion
[frames]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#behavior
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base EthLib.Execution EthLib.Execution.State
open EthLib.Execution.Evm EthLib.Execution.Transactions EthLib.Execution.FrameTransactions
open AccessListBuilder

variable {fork : Fork} {bal : BlockAccessList} {pre : State}

/-- A frame transaction keeps the origin of the code hashes of its block. -/
private theorem keepsCodeOrigin_frame {env : BlockEnvironment fork} {gas : BlockGas}
    {block : BlockState} {tx : FrameTransaction} {included : FrameIncluded fork}
    {out : FrameTxOutput}
    (hincluded : checkFrameInclusion env.chainId env gas (.ofBlock block) tx = .ok included)
    (hout : processFrameTransaction fork env included.validation (included.env tx) included.fees
      (baseFeeOf env) (blobGasPriceOf env) included.state = .ok out) :
    KeepsCodeOrigin fork (.ofBlock block) out.state := by
  have keeps : FrameKeeps fork block included.state := by
    rw [checkFrameInclusion_state hincluded]
    exact ⟨.of_readsMore (.recordAccountRead _ _),
      (WritesRead.ofBlock _).of_readsMore (.recordAccountRead _ _), fun _ _ h => by
        simp [TransactionState.recordAccountRead, TransactionState.ofBlock] at h⟩
  refine ((frameSteps_frameKeeps block).processFrameTransaction ?_ hout keeps).1
  -- Neither the refund nor the fee credit changes the code hash.
  intro a a' x n v hc
  unfold TransactionState.createEther at hc
  exact ⟨v.1.trans (.modifyState_of_keeps (fun _ _ e => codeHash_credit e) hc),
    v.2.1.modifyState hc, fun hf => PendingRead.of_readsLe (readsLe_modifyState hc)
      (TransactionState.pendingCode_modifyState hc) (v.2.2 hf)⟩

/-- Two transaction states with the same tracker differ only in their block state. -/
private theorem eq_of_sameTracker {tx other : TransactionState}
    (h : TransactionState.SameTracker tx other) :
    other = { tx with blockState := other.blockState } := by
  cases tx
  cases other
  cases h
  simp_all only

/-- The output with both references to the state before the block set to `pre`. -/
private def withPreState (pre : State) (output : BodyOutput fork) : BodyOutput fork :=
  { output with
    body.blockState.preState := pre, body.accessListBuilder.positionStartState.preState := pre }

/-- A call joins a body and the same body on another base state alike, if both agree on the list.

The two block states after the call agree on the list again. -/
private theorem joinCall_withPreState {index : Nat}
    {before after : BodyOutput fork} {last : AccessListBuilder} {tx other : TransactionState}
    -- The call joins the body before, at its position, and gives the body after.
    (hjoin : (before.body.beginBlockAccessIndex (UInt32.ofNat (index + 1))).joinCall tx =
      .ok after.body)
    -- The builder `last`, whose list is used, extends the builder after the call.
    (hext : after.body.accessListBuilder.Extends last)
    -- The block state before and the one on `pre` agree on the list.
    (hagree : BlockState.AgreesOnList last.build before.block (withPreState pre before).block)
    -- The call on the other base state agrees with the first one on the list.
    (hcall : TransactionState.AgreesOnList last.build before.block tx other)
    -- Both calls keep the origin of the code hashes of their blocks.
    (horigin : KeepsCodeOrigin fork (.ofBlock before.block) tx)
    (horigin' : KeepsCodeOrigin fork (.ofBlock (withPreState pre before).block) other) :
    -- The second call joins the body on `pre`, and gives the body after on `pre`.
    ((withPreState pre before).body.beginBlockAccessIndex (UInt32.ofNat (index + 1))).joinCall
        other = .ok (withPreState pre after).body ∧
      -- The block states after the two calls agree on the list again.
      BlockState.AgreesOnList last.build after.block (withPreState pre after).block := by
  have covers := ((BodyState.joinCall_covers hjoin).2.mono hext).build
  -- The block states after the two calls agree on the list.
  have post : BlockState.AgreesOnList last.build tx.incorporateTxIntoBlock.blockState
      other.incorporateTxIntoBlock.blockState := by
    refine hcall.incorporateTxIntoBlock.blockState.mono (fun _ h => .inr h)
      (fun _ _ h => .inr (.inr h)) ?_
    rintro _ ⟨address, named, rfl⟩
    rw [TransactionState.getAccount_ofBlock_incorporateTxIntoBlock]
    exact ((horigin.codeHash address).ofBlock).imp_right
      (.imp_right fun kept => ⟨address, named, kept.symm⟩)
  -- The two calls differ only in the state before the block.
  have rebased : other = { tx with blockState.preState := pre } := by
    rw [eq_of_sameTracker hcall.tracker, horigin.blockState, horigin'.blockState]
    rfl
  obtain ⟨builder, hrecord, hafter⟩ := BodyState.joinCall_eq_ok hjoin
  have fresh := TransactionState.AgreesOn.ofBlock hagree
  -- The builder records the same call from the other start state.
  have hrecord' := AccessListBuilder.recordCall_restart (tx' := other)
    (b := (before.body.beginBlockAccessIndex (UInt32.ofNat (index + 1))).accessListBuilder)
    (start := (withPreState pre before).block)
    (fun address written => fresh.getAccount_eq (.inr (covers.accountWritten address written)))
    (fun address keys key written member =>
      fresh.getStorage_eq (.inr (.inr (covers.keyWritten address keys key written member))))
    hcall.tracker (fun address written wrote => by
      -- A written account needs its code under its final code hash, not its initial one.
      have code := post.code _ ⟨address, covers.accountWritten address
        (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by simp [wrote])), rfl⟩
      rw [TransactionState.getAccount_ofBlock_incorporateTxIntoBlock] at code
      change other.incorporateTxIntoBlock.getCode _ = tx.incorporateTxIntoBlock.getCode _ at code
      rw [TransactionState.getCode_incorporateTxIntoBlock,
        TransactionState.getCode_incorporateTxIntoBlock] at code
      simpa [TransactionState.getAccount, TransactionState.getAccountOptional, wrote] using code)
    hrecord
  have start := (recordCall_position hrecord).2
  refine ⟨?_, ?_⟩
  · unfold BodyState.joinCall
    rw [show ((withPreState pre before).body.beginBlockAccessIndex
        (UInt32.ofNat (index + 1))).accessListBuilder =
      { (before.body.beginBlockAccessIndex (UInt32.ofNat (index + 1))).accessListBuilder with
        positionStartState := (withPreState pre before).block } from rfl, hrecord', rebased]
    simp only [withPreState, hafter, start]
    rfl
  · rw [rebased] at post
    simp only [BodyOutput.block, withPreState, hafter]
    exact post

/-- From Paris, a transaction with one call runs alike on another base state that agrees. -/
private theorem applyTransaction_withPreState {env : BlockEnvironment fork} {index : Nat}
    {before after : BodyOutput fork} {tx : Transaction} {last : AccessListBuilder}
    -- The fork is Paris or later.
    (hfork : .paris ≤ fork)
    -- The transaction enters the body before, and gives the output after.
    (h : applyTransaction env index before tx = .ok after)
    -- The builder `last`, whose list is used, extends the builder after it.
    (hext : after.body.accessListBuilder.Extends last)
    -- The block state before and the one on `pre` agree on that list.
    (hagree : BlockState.AgreesOnList last.build before.block (withPreState pre before).block) :
    -- It enters the body on `pre`, and gives the output after on `pre`.
    applyTransaction env index (withPreState pre before) tx = .ok (withPreState pre after) ∧
      -- The block states after agree on the list again.
      BlockState.AgreesOnList last.build after.block (withPreState pre after).block := by
  obtain ⟨run, rfl⟩ := applyTransaction_steps h
  have covers := ((BodyState.joinCall_covers run.bodyOk).2.mono hext).build
  obtain ⟨out, hout, same, hcall⟩ := processTransaction_agrees hfork
    (covers := ⟨fun address named => ⟨address, named, rfl⟩⟩) hagree run.outOk covers.readsIn
  obtain ⟨joined, post⟩ := joinCall_withPreState run.bodyOk hext hagree hcall
    (keepsCodeOrigin_processTransaction run.outOk) (keepsCodeOrigin_processTransaction hout)
  -- The sender is named, so the inclusion check passes alike on the other base state.
  have sender := covers.accountRead _ (sender_mem_processTransaction run.outOk)
  have fresh := TransactionState.AgreesOn.ofBlock hagree
  obtain ⟨state, rfl⟩ : ∃ state, out = { run.out with state } := ⟨_, same⟩
  let run' : ApplyTransactionRun env index (withPreState pre before) tx {} :=
    { included := run.included
      includedOk := checkInclusion_of_sender run.includedOk (fresh.getAccount_eq (.inr sender))
        (fresh.getCode_eq (.inr (.inr ⟨_, sender, rfl⟩)))
      out := { run.out with state }
      outOk := hout
      body := (withPreState pre run.result).body
      bodyOk := joined
      outcome := run.outcome
      outcomeOk := run.outcomeOk
      outcomeBefore := fun pre => absurd (Nat.le_trans (by decide) hfork) pre }
  exact ⟨applyTransaction_eq_result run', post⟩

/-- A frame transaction runs alike on another base state that agrees on the list. -/
private theorem applyFrameTransaction_withPreState {env : BlockEnvironment fork} {index : Nat}
    {before after : BodyOutput fork} {tx : FrameTransaction} {last : AccessListBuilder}
    -- The frame transaction enters the body before, and gives the output after.
    (h : applyFrameTransaction (N := Except BlockError) env index before tx = .ok after)
    -- The builder `last`, whose list is used, extends the builder after it.
    (hext : after.body.accessListBuilder.Extends last)
    -- The block state before and the one on `pre` agree on that list.
    (hagree : BlockState.AgreesOnList last.build before.block (withPreState pre before).block) :
    -- It enters the body on `pre`, and gives the output after on `pre`.
    applyFrameTransaction (N := Except BlockError) env index (withPreState pre before) tx =
        .ok (withPreState pre after) ∧
      -- The block states after agree on the list again.
      BlockState.AgreesOnList last.build after.block (withPreState pre after).block := by
  obtain ⟨included, out, hincluded, hout, hjoin, hgas, hcumulative, hreceipts, hlogs, hresults⟩ :=
    applyFrameTransaction_eq_ok h
  have covers := ((BodyState.joinCall_covers hjoin).2.mono hext).build
  obtain ⟨state, hincluded', -, out', hout', same, hcall⟩ := frameTransaction_agrees
    (covers := ⟨fun address named => ⟨address, named, rfl⟩⟩) hagree hincluded hout covers.readsIn
  obtain ⟨joined, post⟩ := joinCall_withPreState hjoin hext hagree hcall
    (keepsCodeOrigin_frame hincluded hout) (keepsCodeOrigin_frame hincluded' hout')
  refine ⟨?_, post⟩
  obtain ⟨state', rfl⟩ : ∃ state', out' = { out with state := state' } := ⟨_, same⟩
  rw [applyFrameTransaction_unfold, show (withPreState pre before).gas = before.gas from rfl,
    hincluded']
  simp only [Except.mapError, bind, Except.bind, pure, Except.pure]
  dsimp only [FrameIncluded.env] at hout' ⊢
  rw [hout']
  dsimp only
  rw [joined]
  simp only [withPreState, hresults, hlogs, hreceipts, hcumulative, hgas]

/-- From Paris, a transaction of either kind runs alike on another base state that agrees. -/
private theorem applyBodyTransaction_withPreState {env : BlockEnvironment fork} {index : Nat}
    {before after : BodyOutput fork} {tx : Transaction} {last : AccessListBuilder}
    -- The fork is Paris or later.
    (hfork : .paris ≤ fork)
    -- The transaction enters the body before, and gives the output after.
    (h : applyBodyTransaction env index before tx = .ok after)
    -- The builder `last`, whose list is used, extends the builder after it.
    (hext : after.body.accessListBuilder.Extends last)
    -- The block state before and the one on `pre` agree on that list.
    (hagree : BlockState.AgreesOnList last.build before.block (withPreState pre before).block) :
    -- It enters the body on `pre`, and gives the output after on `pre`.
    applyBodyTransaction env index (withPreState pre before) tx = .ok (withPreState pre after) ∧
      -- The block states after agree on the list again.
      BlockState.AgreesOnList last.build after.block (withPreState pre after).block := by
  rw [applyBodyTransaction_unfold] at h ⊢
  cases tx with
  | frame tx => exact applyFrameTransaction_withPreState h hext hagree
  | _ => exact applyTransaction_withPreState hfork h hext hagree

/-- From Paris, a run of transactions runs alike on another base state that agrees on its list. -/
private theorem foldlM_withPreState {env : BlockEnvironment fork}
    -- The fork is Paris or later.
    (hfork : .paris ≤ fork)
    -- The transactions with their indices.
    (txs : List (Transaction × Nat)) {before after : BodyOutput fork}
    -- They run from the output before, and give the output after.
    (h : txs.foldlM (fun output tx => applyBodyTransaction env tx.2 output tx.1) before =
      .ok after)
    -- The block state before and the one on `pre` agree on the list at the end.
    (hagree : BlockState.AgreesOnList after.body.accessListBuilder.build before.block
      (withPreState pre before).block) :
    -- They run from the output before on `pre`, and give the output after on `pre`.
    txs.foldlM (fun output tx => applyBodyTransaction env tx.2 output tx.1)
      (withPreState pre before) = .ok (withPreState pre after) := by
  induction txs generalizing before with
  | nil => cases h; rfl
  | cons tx txs ih =>
    rw [List.foldlM_cons] at h ⊢
    obtain ⟨next, hnext, h⟩ := bind_ok_iff.mp h
    -- Each later transaction extends the builder, so the final list covers this one.
    have hext := foldlM_ok_rel (fun a d : BodyOutput fork =>
        a.body.accessListBuilder.Extends d.body.accessListBuilder)
      (fun _ => Extends.refl _) (fun h g => h.trans g)
      (fun _ (tx : Transaction × Nat) _ htx => applyBodyTransaction_extends
        (env := env) (index := tx.2) (tx := tx.1) htx) h
    obtain ⟨hstep, hagree'⟩ := applyBodyTransaction_withPreState hfork hnext hext hagree
    rw [hstep]
    exact ih h hagree'

/-- From Paris, transactions give one output on two states before the block, up to those states.

The block states of the body on the two must agree on what the final list names. -/
theorem applyTransactions_iff_of_agreesOnList (env : BlockEnvironment fork)
    -- The fork is Paris or later.
    (hfork : .paris ≤ fork)
    -- The transactions, of either kind.
    (txs : List Transaction)
    -- The body before them, the output after them and the two states before the block.
    (body : BodyState) (output : BodyOutput fork) (pre other : State)
    -- On those two states, the body agrees on what the list of the output names.
    (hagree : BlockState.AgreesOnList output.body.accessListBuilder.build
      { body.blockState with preState := pre } { body.blockState with preState := other }) :
    -- The transactions give the output on `pre`, with `pre` as its two references.
    applyTransactions env { body with
        blockState.preState := pre, accessListBuilder.positionStartState.preState := pre } txs =
      .ok { output with
        body.blockState.preState := pre,
        body.accessListBuilder.positionStartState.preState := pre } ↔
    -- They give the same output on `other`, with `other` as its two references.
    applyTransactions env { body with
        blockState.preState := other, accessListBuilder.positionStartState.preState := other } txs =
      .ok { output with
        body.blockState.preState := other,
        body.accessListBuilder.positionStartState.preState := other } := by
  simp only [applyTransactions_unfold]
  exact ⟨fun h => foldlM_withPreState (env := env) (pre := other) hfork txs.zipIdx h hagree,
    fun h => foldlM_withPreState (env := env) (pre := pre) hfork txs.zipIdx h hagree.symm⟩

end EthLib.Execution.Blocks
