module

public import EthLib.Base.Proofs.Forall2
public import EthLib.Execution.Proofs.Transactions.FrameSteps
import EthLib.Execution.Proofs.Transactions.FrameNoninterference

/-!
# Proofs: a relation between each frame and its receipt survives settlement

A frame leaves the receipts of the earlier frames as they were.

A relation between a receipt and its frame then holds for each settled receipt, in frame order.

It must hold for each skipped frame, and for each executed frame that is no failed proof frame.

The refills of state gas and the rollback of an atomic batch must keep the relation.

Sources: [receipts][receipts], [atomic batches][batch] and [refills][refills] in EIP-8141.

[receipts]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#receipt-encoding
[batch]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#behavior
[refills]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#state-gas-attribution-and-refills
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base EthLib.Execution.Evm EthLib.Execution.FrameTransactions
open EthLib.Execution.State

variable {α : Type} {P : FrameReceipt → α → Prop}

/-- The receipts of the loop, and of the point it can roll back to, relate to their references.

The loop runs the frame at `index` next. -/
private def ReceiptsRelate (P : FrameReceipt → α → Prop) (refs : List α)
    (index : Nat) (loop : FrameLoop) : Prop :=
  List.Forall₂ P loop.run.receipts (refs.take index) ∧
    ∀ point, loop.batch = some point → point.first ≤ index ∧
      List.Forall₂ P point.run.receipts (refs.take point.first)

/-- A rollback to a related point, from related receipts, keeps the receipts related. -/
private theorem rollback_forall₂ {refs : List α} {index : Nat} {run : FrameRun}
    {point : FrameCheckpoint}
    (unrolled : ∀ receipt ref, P receipt ref → P (FrameReceipt.unrolled receipt) ref)
    (current : List.Forall₂ P run.receipts (refs.take index))
    (saved : List.Forall₂ P point.run.receipts (refs.take point.first))
    (le : point.first ≤ index) :
    List.Forall₂ P (run.rollback point).receipts (refs.take index) := by
  have split := List.take_append_drop point.first (refs.take index)
  rw [List.take_take, Nat.min_eq_left le] at split
  rw [← split]
  refine List.rel_append saved ?_
  have tail := List.forall₂_drop point.first current
  generalize run.receipts.drop point.first = rs, (refs.take index).drop point.first = gs
    at tail ⊢
  induction tail with
  | nil => exact .nil
  | cons h _ ih => exact .cons (unrolled _ _ h) ih

/-- The loop after a frame, whose receipts relate, keeps the receipts of the loop related. -/
private theorem ReceiptsRelate.after {refs : List α} {index : Nat} {loop : FrameLoop}
    {run : FrameRun}
    -- The rollback of an atomic batch keeps the relation.
    (unrolled : ∀ receipt ref, P receipt ref → P (FrameReceipt.unrolled receipt) ref)
    -- The loop before the frame relates.
    (valid : ReceiptsRelate P refs index loop)
    -- The run after the frame relates to the references up to it.
    (related : List.Forall₂ P run.receipts (refs.take (index + 1)))
    -- Whether the frame failed, and whether its atomic batch ends here.
    (failed ends : Prop) [Decidable failed] [Decidable ends] :
    -- The loop with the run after the frame.
    let l1 : FrameLoop := { loop with run }
    -- The loop rolls back or closes its batch as the frame loop does.
    ReceiptsRelate P refs (index + 1) (match l1.batch with
      | some point =>
        if failed then
          if ends then { l1 with run := run.rollback point, batch := none }
          else { l1 with run := run.rollback point, skip := true }
        else if ends then { l1 with batch := none } else l1
      | none => l1) := by
  have carry : ∀ point, loop.batch = some point → point.first ≤ index + 1 ∧
      List.Forall₂ P point.run.receipts (refs.take point.first) :=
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
private theorem applyRefunds_forall₂ {receipts : List FrameReceipt} {refs : List α}
    (refunded : ∀ receipt ref n, P receipt ref →
      P { receipt with gasUsed := { receipt.gasUsed with state := receipt.gasUsed.state - n } }
        ref)
    (h : List.Forall₂ P receipts refs) (refunds : Std.ExtTreeMap Nat Nat) :
    List.Forall₂ P (applyRefunds receipts refunds) refs := by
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

/-- The frames from an index on leave receipts related to the references of all the frames. -/
private theorem runFrames_forall₂ {gasPrice : Nat}
    -- All the frames of the transaction, one reference per frame, and the final run.
    (all : List Frame) (refs : List α) (sameLength : refs.length = all.length) (final : FrameRun)
    -- The index of the first frame that runs.
    (start : Nat)
    -- A skipped frame from that index on relates to its receipt.
    (skipped : ∀ index ref, start ≤ index → refs[index]? = some ref → P skippedReceipt ref)
    -- The rollback of an atomic batch keeps the relation.
    (unrolled : ∀ receipt ref, P receipt ref → P (FrameReceipt.unrolled receipt) ref)
    -- A refill of state gas keeps the relation.
    (refunded : ∀ receipt ref n, P receipt ref →
      P { receipt with gasUsed := { receipt.gasUsed with state := receipt.gasUsed.state - n } }
        ref)
    -- Each executed frame from that index on relates to its receipt.
    (executed : ∀ index frame ref run outcome, start ≤ index → all[index]? = some frame →
      refs[index]? = some ref →
      executeFrame fork blockEnv env gasPrice precompiles index frame run = .ok outcome →
        -- A proof frame that fails would make the transaction invalid.
        ¬(frame.mode = .proof ∧ outcome.receipt.status = .failure) →
        -- The final run keeps the reads of the frame.
        outcome.run.state.ReadsLe final.state →
        P outcome.receipt ref) :
    -- For any frames left, index and loop.
    ∀ (frames : List Frame) (index : Nat) (loop : FrameLoop),
      -- The index is at least the first one.
      start ≤ index →
      -- The frames from `index` on run to the final run.
      runFrames fork blockEnv env gasPrice precompiles frames index loop = .ok final →
      -- They are the frames of `all` from `index` on.
      all.drop index = frames →
      -- The loop before them relates.
      ReceiptsRelate P refs index loop →
      -- The receipts of the final run relate to all the references.
      List.Forall₂ P final.receipts refs
  | [], index, loop, _, h, hd, valid => by
    cases h
    have covered : refs.length ≤ index := sameLength ▸ List.drop_eq_nil_iff.mp hd
    rw [← List.take_of_length_le covered]
    exact valid.1
  | frame :: rest, index, loop, hstart, h, hd, valid => by
    have hget : all[index]? = some frame := by rw [← List.head?_drop, hd]; rfl
    have hrest : all.drop (index + 1) = rest := by rw [← List.tail_drop, hd]; rfl
    have hlt : index < refs.length := sameLength ▸ (List.getElem?_eq_some_iff.mp hget).1
    have href : refs[index]? = some refs[index] := List.getElem?_eq_getElem hlt
    have htake : refs.take (index + 1) = refs.take index ++ [refs[index]] := by
      rw [List.take_add_one, href]; rfl
    rw [runFrames] at h
    have opened : ReceiptsRelate P refs index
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
      refine runFrames_forall₂ all refs sameLength final start skipped unrolled refunded executed
        rest (index + 1) _ (Nat.le_succ_of_le hstart) h hrest ?_
      have related : List.Forall₂ P (loop.run.receipts ++ [skippedReceipt])
          (refs.take index ++ [refs[index]]) :=
        List.rel_append opened.1 (.cons (skipped index _ hstart href) .nil)
      rw [← htake] at related
      split
      · exact ⟨related, fun p hp =>
          ⟨Nat.le_succ_of_le (opened.2 p hp).1, (opened.2 p hp).2⟩⟩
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
    -- A rollback keeps the state of the frame, so the final run keeps its reads.
    have hreads : outcome.run.state.ReadsLe final.state := by
      refine TransactionState.ReadsLe.trans ?_ (runFrames_readsLe rest (index + 1) l2 final h)
      dsimp only [l2, l1]
      repeat' split
      all_goals exact ⟨fun _ h => h, fun _ _ h => h⟩
    have hframe := executed _ _ _ _ _ hstart hget href hframeOk hproof hreads
    -- The refills keep the receipts so far, and the receipt of the frame relates to it.
    have hr2 : List.Forall₂ P r2.receipts (refs.take (index + 1)) := by
      rw [htake]
      refine List.rel_append ?_ (.cons hframe .nil)
      rw [show r1.receipts = loop.run.receipts from hkeep]
      exact applyRefunds_forall₂ refunded opened.1 _
    exact runFrames_forall₂ all refs sameLength final start skipped unrolled refunded executed
      rest (index + 1) _ (Nat.le_succ_of_le hstart) h hrest (opened.after unrolled hr2 _ _)

/-- Frames run from an index leave one receipt per frame, and keep the earlier receipts related. -/
private theorem runFrames_receipts_length_take_forall₂ {R : FrameReceipt → α → Prop}
    {gasPrice : Nat}
    -- The rollback of an atomic batch keeps the relation.
    (unrolled : ∀ receipt ref, R receipt ref → R (FrameReceipt.unrolled receipt) ref)
    -- A refill of state gas keeps the relation.
    (refunded : ∀ receipt ref n, R receipt ref →
      R { receipt with gasUsed := { receipt.gasUsed with state := receipt.gasUsed.state - n } }
        ref)
    -- The frames of the transaction, and the index of the first frame that runs.
    {all : List Frame} {index : Nat}
    -- The index is at most the number of frames.
    (within : index ≤ all.length)
    {run final : FrameRun} {refs : List α}
    -- Each earlier receipt relates to its reference.
    (related : List.Forall₂ R run.receipts refs)
    -- There is one reference per earlier frame.
    (counted : refs.length = index)
    -- The frames from that index on run to the final run.
    (h : runFrames fork blockEnv env gasPrice precompiles (all.drop index) index
      { run, batch := none, skip := false } = .ok final) :
    -- One receipt per frame, and the first ones still relate to the references.
    final.receipts.length = all.length ∧ List.Forall₂ R (final.receipts.take index) refs := by
  -- The frames from the index on have no reference, so any receipt relates to them.
  let P : FrameReceipt → Option α → Prop :=
    fun receipt ref => ∀ y, ref = some y → R receipt y
  let padded := refs.map some ++ List.replicate (all.length - index) none
  have unreferenced : ∀ i ref, index ≤ i → padded[i]? = some ref → ref = none := by
    intro i ref le found
    rw [List.getElem?_append_right (by simp [counted, le]), List.getElem?_replicate] at found
    split at found <;> simp_all
  have front : padded.take index = refs.map some := List.take_left' (by simp [counted])
  have ends := runFrames_forall₂ (P := P) all padded (by simp [padded, counted]; omega) final
    index (fun i ref le found y hy => by cases unreferenced i ref le found; cases hy)
    (fun _ _ hr y hy => unrolled _ _ (hr y hy)) (fun _ _ _ hr y hy => refunded _ _ _ (hr y hy))
    (fun i _ ref _ _ le _ found _ _ _ y hy => by cases unreferenced i ref le found; cases hy)
    _ index _ (Nat.le_refl _) h rfl
    ⟨front ▸ List.forall₂_map_right_iff.mpr
        (related.imp fun {_ _} hr y hy => by cases hy; exact hr),
      fun _ hp => nomatch hp⟩
  have kept := List.forall₂_take index ends
  rw [front, List.forall₂_map_right_iff] at kept
  refine ⟨?_, kept.imp fun {_ _} hr => hr _ rfl⟩
  rw [ends.length_eq]
  simp only [padded, List.length_append, List.length_map, List.length_replicate]
  omega

/-- Frames run from an index, outside any atomic batch, leave one receipt per frame. -/
theorem runFrames_receipts_length {gasPrice : Nat} {all : List Frame} {index : Nat}
    -- The index is at most the number of frames.
    (within : index ≤ all.length) {run final : FrameRun}
    -- There is one receipt per earlier frame.
    (counted : run.receipts.length = index)
    -- The frames from that index on run to the final run.
    (h : runFrames fork blockEnv env gasPrice precompiles (all.drop index) index
      { run, batch := none, skip := false } = .ok final) :
    -- There is one receipt per frame.
    final.receipts.length = all.length :=
  (runFrames_receipts_length_take_forall₂ (R := fun _ (_ : FrameReceipt) => True)
    (fun _ _ _ => trivial) (fun _ _ _ _ => trivial) within
    (List.forall₂_same.mpr fun _ _ => trivial) counted h).1

/-- Frames run from an index, outside any atomic batch, keep each earlier receipt related.

The relation is to one reference per receipt, and refills and rollbacks must keep it. -/
theorem runFrames_receipts_take_forall₂ {R : FrameReceipt → α → Prop} {gasPrice : Nat}
    -- The rollback of an atomic batch keeps the relation.
    (unrolled : ∀ receipt ref, R receipt ref → R (FrameReceipt.unrolled receipt) ref)
    -- A refill of state gas keeps the relation.
    (refunded : ∀ receipt ref n, R receipt ref →
      R { receipt with gasUsed := { receipt.gasUsed with state := receipt.gasUsed.state - n } }
        ref)
    -- The frames of the transaction, and the index of the first frame that runs.
    {all : List Frame} {index : Nat}
    -- The index is at most the number of frames.
    (within : index ≤ all.length)
    {run final : FrameRun} {refs : List α}
    -- Each earlier receipt relates to its reference.
    (related : List.Forall₂ R run.receipts refs)
    -- There is one reference per earlier frame.
    (counted : refs.length = index)
    -- The frames from that index on run to the final run.
    (h : runFrames fork blockEnv env gasPrice precompiles (all.drop index) index
      { run, batch := none, skip := false } = .ok final) :
    -- The first receipts of the final run still relate to the references.
    List.Forall₂ R (final.receipts.take index) refs :=
  (runFrames_receipts_length_take_forall₂ unrolled refunded within related counted h).2

/-- A relation between each frame and its receipt holds for the settled receipts, in order. -/
theorem processFrameTransaction_receipts_forall₂ {P : FrameReceipt → Frame → Prop}
    {validation : FrameValidation}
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
        -- A proof frame that fails would make the transaction invalid.
        ¬(frame.mode = .proof ∧ outcome.receipt.status = .failure) →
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
    exact runFrames_forall₂ env.tx.frames env.tx.frames rfl run 0
      (fun _ _ _ found => skipped _ (List.mem_of_getElem? found)) unrolled refunded
      (fun _ _ _ _ _ _ hget found hframe hproof hreads => by
        cases hget.symm.trans found
        exact executed _ _ _ _ hget hframe hproof (hreads.trans credits))
      _ 0 _ (Nat.le_refl _) hrun rfl ⟨.nil, fun _ hp => nomatch hp⟩

end EthLib.Execution.Transactions
