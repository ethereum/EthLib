module

public import EthLib.Base.Proofs.Forall2
public import EthLib.Execution.Proofs.Transactions.FrameSteps
import EthLib.Execution.Proofs.Transactions.FrameNoninterference

/-!
# Proofs: a relation between each frame and its receipt survives settlement

A frame leaves the receipts of the earlier frames as they were.

A relation between a receipt and its frame then holds for each settled receipt, in frame order.

It must hold for each skipped frame, and for each executed frame that leaves the transaction valid.

The refills of state gas and the rollback of an atomic batch must keep it.

Sources: [receipts][receipts], [atomic batches][batch] and [refills][refills] in EIP-8141.

[receipts]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#receipt-encoding
[batch]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#behavior
[refills]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#state-gas-attribution-and-refills
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base EthLib.Execution.Evm EthLib.Execution.FrameTransactions
open EthLib.Execution.State

variable {P : FrameReceipt → Frame → Prop}

/-- The receipts of the loop, and of the point it can roll back to, relate to their frames.

The loop runs the frame at `index` of `frames` next. -/
private def ReceiptsRelate (P : FrameReceipt → Frame → Prop) (frames : List Frame)
    (index : Nat) (loop : FrameLoop) : Prop :=
  List.Forall₂ P loop.run.receipts (frames.take index) ∧
    ∀ point, loop.batch = some point → point.first ≤ index ∧
      List.Forall₂ P point.run.receipts (frames.take point.first)

/-- A rollback to a related point, from related receipts, keeps the receipts related. -/
private theorem rollback_forall₂ {frames : List Frame} {index : Nat} {run : FrameRun}
    {point : FrameCheckpoint}
    (unrolled : ∀ receipt frame, P receipt frame → P (FrameReceipt.unrolled receipt) frame)
    (current : List.Forall₂ P run.receipts (frames.take index))
    (saved : List.Forall₂ P point.run.receipts (frames.take point.first))
    (le : point.first ≤ index) :
    List.Forall₂ P (run.rollback point).receipts (frames.take index) := by
  have split := List.take_append_drop point.first (frames.take index)
  rw [List.take_take, Nat.min_eq_left le] at split
  rw [← split]
  refine List.rel_append saved ?_
  have tail := List.forall₂_drop point.first current
  generalize run.receipts.drop point.first = rs, (frames.take index).drop point.first = gs
    at tail ⊢
  induction tail with
  | nil => exact .nil
  | cons h _ ih => exact .cons (unrolled _ _ h) ih

/-- The loop after a frame, whose receipts relate, keeps the receipts of the loop related. -/
private theorem ReceiptsRelate.after {frames : List Frame} {index : Nat} {loop : FrameLoop}
    {run : FrameRun}
    -- The rollback of an atomic batch keeps the relation.
    (unrolled : ∀ receipt frame, P receipt frame → P (FrameReceipt.unrolled receipt) frame)
    -- The loop before the frame relates.
    (valid : ReceiptsRelate P frames index loop)
    -- The run after the frame relates to the frames up to it.
    (related : List.Forall₂ P run.receipts (frames.take (index + 1)))
    -- Whether the frame failed, and whether its atomic batch ends here.
    (failed ends : Prop) [Decidable failed] [Decidable ends] :
    -- The loop with the run after the frame.
    let l1 : FrameLoop := { loop with run }
    -- The loop rolls back or closes its batch as the frame loop does.
    ReceiptsRelate P frames (index + 1) (match l1.batch with
      | some point =>
        if failed then
          if ends then { l1 with run := run.rollback point, batch := none }
          else { l1 with run := run.rollback point, skip := true }
        else if ends then { l1 with batch := none } else l1
      | none => l1) := by
  have carry : ∀ point, loop.batch = some point → point.first ≤ index + 1 ∧
      List.Forall₂ P point.run.receipts (frames.take point.first) :=
    fun point h => ⟨Nat.le_succ_of_le (valid.2 point h).1, (valid.2 point h).2⟩
  dsimp only
  split
  · rename_i point hpoint
    have back := rollback_forall₂ (run := run) unrolled related (carry point hpoint).2
      (carry point hpoint).1
    split
    · split
      · exact ⟨back, fun _ h => nomatch h⟩
      · exact ⟨back, carry⟩
    · split
      · exact ⟨related, fun _ h => nomatch h⟩
      · exact ⟨related, carry⟩
  · exact ⟨related, carry⟩

/-- Taking the refills off the receipts keeps them related. -/
private theorem applyRefunds_forall₂ {receipts : List FrameReceipt} {frames : List Frame}
    (refunded : ∀ receipt frame n, P receipt frame →
      P { receipt with gasUsed := { receipt.gasUsed with state := receipt.gasUsed.state - n } }
        frame)
    (h : List.Forall₂ P receipts frames) (refunds : Std.ExtTreeMap Nat Nat) :
    List.Forall₂ P (applyRefunds receipts refunds) frames := by
  rw [List.forall₂_iff_get] at h ⊢
  refine ⟨by simp [applyRefunds, h.1], fun i hi hj => ?_⟩
  have atIndex := h.2 i (by simpa [applyRefunds] using hi) hj
  simp only [List.get_eq_getElem, applyRefunds, List.getElem_mapIdx] at atIndex ⊢
  exact refunded _ _ _ atIndex

variable {fork : Fork} {blockEnv : BlockEnvironment fork} {env : FrameTxEnv}
  {precompiles : Address → Option Address}

/-- A frame leaves the receipts of the earlier frames as they were. -/
theorem executeFrame_run_receipts {gasPrice index : Nat} {frame : Frame} {run : FrameRun}
    {outcome : FrameOutcome}
    (h : executeFrame fork blockEnv env gasPrice precompiles index frame run = .ok outcome) :
    outcome.run.receipts = run.receipts := by
  unfold executeFrame at h
  dsimp only at h
  generalize env.tx.resolveTarget frame = target at h
  generalize frameOrigin env frame = origin at h
  generalize (if frame.value ≠ 0 then (run.state.recordAccountRead target).recordAccountRead
    origin else run.state.recordAccountRead target) = s2 at h
  -- Every branch, a proof frame first, returns the run with its receipts unchanged.
  by_cases proof : frame.mode = .proof
  · rw [ite_eq_left proof] at h
    obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
    cases h
    rfl
  rw [ite_eq_right proof] at h
  by_cases haccess : frame.limits.execution.toNat <
      accountAccessCost fork (AccessKind.of target (frameWarm fork blockEnv run))
  · rw [ite_eq_left haccess] at h
    cases h
    rfl
  rw [ite_eq_right haccess] at h
  -- The default code of a `VERIFY` frame.
  rcases frameResult_cases h with ⟨-, h⟩ | ⟨-, h⟩
  · split at h <;> cases h <;> rfl
  -- A frame whose caller cannot pay its value.
  split at h
  · cases h; rfl
  -- The vouch, set-delegate and set-key operations.
  split at h
  · unfold Transactions.executeVouch at h
    dsimp only at h
    split at h
    · split at h <;> cases h <;> rfl
    · cases h; rfl
  split at h
  · split at h <;> cases h <;> rfl
  split at h
  · cases h
    unfold executeSetKey applySetKey
    dsimp only
    split
    · rfl
    · split <;> rfl
  -- The call of the frame.
  split at h
  · split at h
    · cases h
    · cases h; rfl
  · obtain ⟨⟨evm, used⟩, -, h⟩ := bind_ok_iff.mp h
    split at h
    · split at h
      · split at h <;> cases h <;> rfl
      · cases h; rfl
    · cases h; rfl

/-- The frames from any index on leave receipts related to all the frames. -/
private theorem runFrames_forall₂ {gasPrice : Nat}
    -- All the frames of the transaction, and the run they end with.
    (all : List Frame) (final : FrameRun)
    -- A skipped frame relates to its receipt.
    (skipped : ∀ frame ∈ all, P skippedReceipt frame)
    -- The rollback of an atomic batch keeps the relation.
    (unrolled : ∀ receipt frame, P receipt frame → P (FrameReceipt.unrolled receipt) frame)
    -- A refill of state gas keeps the relation.
    (refunded : ∀ receipt frame n, P receipt frame →
      P { receipt with gasUsed := { receipt.gasUsed with state := receipt.gasUsed.state - n } }
        frame)
    -- Each executed frame relates to its receipt.
    (executed : ∀ index frame run outcome, all[index]? = some frame →
      executeFrame fork blockEnv env gasPrice precompiles index frame run = .ok outcome →
        -- A proof or `VERIFY` frame that fails would make the transaction invalid.
        ¬(frame.mode = .proof ∧ outcome.receipt.status = .failure) →
        ¬(frame.mode = .verify ∧ outcome.receipt.status = .failure) →
        -- The final run keeps the reads of the frame.
        outcome.run.state.ReadsLe final.state →
        P outcome.receipt frame) :
    -- For any frames left, index and loop.
    ∀ (frames : List Frame) (index : Nat) (loop : FrameLoop),
      -- The frames from `index` on run to the final run.
      runFrames fork blockEnv env gasPrice precompiles frames index loop = .ok final →
      -- They are the frames of `all` from `index` on.
      all.drop index = frames →
      -- The loop before them relates.
      ReceiptsRelate P all index loop →
      -- The receipts of the final run relate to all the frames.
      List.Forall₂ P final.receipts all
  | [], index, loop, h, hd, valid => by
    cases h
    rw [← List.take_of_length_le (List.drop_eq_nil_iff.mp hd)]
    exact valid.1
  | frame :: rest, index, loop, h, hd, valid => by
    have hget : all[index]? = some frame := by rw [← List.head?_drop, hd]; rfl
    have hrest : all.drop (index + 1) = rest := by rw [← List.tail_drop, hd]; rfl
    have htake : all.take (index + 1) = all.take index ++ [frame] := by
      rw [List.take_add_one, hget]; rfl
    rw [runFrames] at h
    have opened : ReceiptsRelate P all index
        (if frame.flags.atomicBatch = true ∧ loop.batch.isNone = true then
          { loop with batch := some ⟨index, loop.run⟩ } else loop) := by
      split
      · refine ⟨valid.1, fun point hp => ?_⟩
        cases hp
        exact ⟨Nat.le_refl _, valid.1⟩
      · exact valid
    generalize (if frame.flags.atomicBatch = true ∧ loop.batch.isNone = true then
      { loop with batch := some ⟨index, loop.run⟩ } else loop) = loop at h opened
    clear valid
    -- A frame of a failed batch never runs, and leaves the skipped receipt.
    by_cases hskip : loop.skip = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hskip)] at h
      refine runFrames_forall₂ all final skipped unrolled refunded executed rest (index + 1) _ h
        hrest ?_
      have related : List.Forall₂ P (loop.run.receipts ++ [skippedReceipt])
          (all.take index ++ [frame]) :=
        List.rel_append opened.1 (.cons (skipped frame (List.mem_of_getElem? hget)) .nil)
      rw [← htake] at related
      split
      · exact ⟨related, fun p hp => ⟨Nat.le_succ_of_le (opened.2 p hp).1, (opened.2 p hp).2⟩⟩
      · exact ⟨related, fun _ hp => nomatch hp⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false hskip)] at h
    extract_lets r0 src run0 ends jp at h
    split at h
    · cases h
    obtain ⟨outcome, hout, h⟩ := bind_ok_iff.mp h
    have hframeOk := mapError_ok_iff.mp hout
    have hkeep := executeFrame_run_receipts hframeOk
    extract_lets receipt r1 st1 journal1 r2 l1 l2 jp2 jp3 at h
    split at h
    · cases h
    rename_i hproof
    change (if _ then _ else _) = _ at h
    split at h
    · cases h
    rename_i hverify
    -- A rollback keeps the state of the frame, so the final run keeps its reads.
    have hreads : outcome.run.state.ReadsLe final.state := by
      refine TransactionState.ReadsLe.trans ?_ (runFrames_readsLe rest (index + 1) l2 final h)
      dsimp only [l2, l1]
      repeat' split
      all_goals exact ⟨fun _ h => h, fun _ _ h => h⟩
    have hframe := executed _ _ _ _ hget hframeOk hproof hverify hreads
    -- The refills keep the receipts so far, and the receipt of the frame relates to it.
    have hr2 : List.Forall₂ P r2.receipts (all.take (index + 1)) := by
      rw [htake]
      refine List.rel_append ?_ (.cons hframe .nil)
      rw [show r1.receipts = loop.run.receipts from hkeep]
      exact applyRefunds_forall₂ refunded opened.1 _
    exact runFrames_forall₂ all final skipped unrolled refunded executed rest (index + 1) _ h
      hrest (opened.after unrolled hr2 _ _)

/-- A relation between each frame and its receipt holds for the settled receipts, in order. -/
theorem processFrameTransaction_receipts_forall₂ {validation : FrameValidation}
    {fees : FrameFees} {baseFee blobBaseFee : Nat} {state : TransactionState}
    {out : FrameTxOutput}
    -- A skipped frame of the transaction relates to its receipt.
    (skipped : ∀ frame ∈ env.tx.frames, P skippedReceipt frame)
    -- The rollback of an atomic batch keeps the relation.
    (unrolled : ∀ receipt frame, P receipt frame → P (FrameReceipt.unrolled receipt) frame)
    -- A refill of state gas keeps the relation.
    (refunded : ∀ receipt frame n, P receipt frame →
      P { receipt with gasUsed := { receipt.gasUsed with state := receipt.gasUsed.state - n } }
        frame)
    -- Each executed frame of the transaction relates to its receipt.
    (executed : ∀ index frame run outcome, env.tx.frames[index]? = some frame →
      executeFrame fork blockEnv env fees.gasPrice precompiles index frame run = .ok outcome →
        -- A proof or `VERIFY` frame that fails would make the transaction invalid.
        ¬(frame.mode = .proof ∧ outcome.receipt.status = .failure) →
        ¬(frame.mode = .verify ∧ outcome.receipt.status = .failure) →
        -- The output state keeps the reads of the frame.
        outcome.run.state.ReadsLe out.state →
        P outcome.receipt frame)
    -- The frame transaction runs.
    (h : processFrameTransaction fork blockEnv validation env fees baseFee blobBaseFee state
      precompiles = .ok out) :
    -- Each settled receipt relates to the frame at its index.
    List.Forall₂ P out.receipts env.tx.frames := by
  unfold processFrameTransaction at h
  obtain ⟨run, hrun, h⟩ := bind_ok_iff.mp h
  -- The transaction returns the receipts of its frame loop.
  cases hp : run.st.payer with
  | none => rw [hp] at h; cases h
  | some payer =>
    rw [hp] at h
    dsimp only at h
    obtain ⟨paid, hpaid, h⟩ := bind_ok_iff.mp h
    obtain ⟨tipped, htipped, h⟩ := bind_ok_iff.mp h
    cases h
    -- The two credits of ether at the end keep every read.
    have credits := (readsLe_modifyState (mapError_ok_iff.mp hpaid)).trans
      (readsLe_modifyState (mapError_ok_iff.mp htipped))
    exact runFrames_forall₂ env.tx.frames run skipped unrolled refunded
      (fun _ _ _ _ hget hframe hproof hverify hreads =>
        executed _ _ _ _ hget hframe hproof hverify (hreads.trans credits))
      _ 0 _ hrun rfl ⟨.nil, fun _ hp => nomatch hp⟩

end EthLib.Execution.Transactions
