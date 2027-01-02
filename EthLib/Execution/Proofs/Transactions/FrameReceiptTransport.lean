module

public import EthLib.Base.Proofs.Forall2
public import EthLib.Execution.Proofs.Transactions.FrameBatch
public import EthLib.Execution.Proofs.Transactions.FramePaid
public import EthLib.Execution.Proofs.Transactions.FrameSteps
import EthLib.Execution.Proofs.Transactions.FrameNonceLe
import EthLib.Execution.Proofs.Transactions.FrameNoninterference
import EthLib.Execution.Proofs.Transactions.SetKey

/-!
# Proofs: what settled receipts tell us about frame executions

A frame leaves earlier receipts unchanged until the loop applies refills or rolls back.

Suppose a relation holds for skips and for executions other than failed proof frames.

If refills and rollback preserve it, it relates every frame to its settled receipt.

A failed receipt in a final batch identifies the checkpoint and the executions up to failure.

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

/-- A failed non-proof frame keeps the earlier writes, approvals and receipts. -/
private theorem executeFrame_facts {gasPrice index : Nat} {frame : Frame} {run : FrameRun}
    {outcome : FrameOutcome}
    -- The frame ran.
    (h : executeFrame fork blockEnv env gasPrice precompiles index frame run = .ok outcome) :
    -- The loop applies refills only after the frame returns.
    outcome.run.receipts = run.receipts ∧
    -- A skip never calls the executor.
    outcome.receipt.status ≠ .skipped ∧
    -- A failed proof frame would invalidate the transaction.
    (frame.mode ≠ .proof → outcome.receipt.status = .failure →
      -- A failure records only execution gas.
      outcome.receipt = failedReceipt outcome.receipt.gasUsed.execution ∧
      -- The writes revert, but the reads can grow.
      SameWrites outcome.run.state run.state ∧
      -- No change to the approvals or pending refills survives.
      outcome.run.st = run.st) := by
  unfold executeFrame at h
  dsimp only at h
  generalize env.tx.resolveTarget frame = target at h
  generalize frameOrigin env frame = origin at h
  generalize hs : (if frame.value ≠ 0 then (run.state.recordAccountRead target).recordAccountRead
    origin else run.state.recordAccountRead target) = s2 at h
  have writes : SameWrites s2 run.state := by
    subst s2
    split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  by_cases proof : frame.mode = .proof
  · rw [ite_eq_left proof] at h
    obtain ⟨⟨holds, _⟩, -, h⟩ := bind_ok_iff.mp h
    cases h
    exact ⟨rfl, (by cases holds <;> simp), fun ne => (ne proof).elim⟩
  rw [ite_eq_right proof] at h
  by_cases haccess : frame.limits.execution.toNat <
      accountAccessCost fork (AccessKind.of target (frameWarm fork blockEnv run))
  · rw [ite_eq_left haccess] at h
    cases h
    exact ⟨rfl, (fun h => nomatch h), fun _ _ => ⟨rfl, .refl _, rfl⟩⟩
  rw [ite_eq_right haccess] at h
  -- The default code of a verification frame records the key reads even on failure.
  rcases frameResult_cases h with ⟨-, h⟩ | ⟨-, h⟩
  · split at h <;> cases h
    · exact ⟨rfl, (fun h => nomatch h), fun _ hf => nomatch hf⟩
    all_goals exact ⟨rfl, (fun h => nomatch h), fun _ _ =>
      ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩⟩
  -- Reading a key after the access and balance checks adds no writes.
  have keyed (check : KeyCheck) (who : Address) :
      SameWrites (check.record s2 who) run.state :=
    (check.sameWrites _ _).trans writes
  -- Insufficient balance and the native sender operations.
  split at h
  · cases h
    exact ⟨rfl, (fun h => nomatch h), fun _ _ => ⟨rfl, writes, rfl⟩⟩
  split at h
  · unfold Transactions.executeVouch at h
    dsimp only at h
    split at h
    · split at h <;> cases h
      · exact ⟨rfl, (fun h => nomatch h), fun _ hf => nomatch hf⟩
      · exact ⟨rfl, (fun h => nomatch h), fun _ _ => ⟨rfl, keyed _ _, rfl⟩⟩
    · cases h
      exact ⟨rfl, (fun h => nomatch h), fun _ _ => ⟨rfl, writes, rfl⟩⟩
  split at h
  · split at h <;> cases h
    all_goals first
      | exact ⟨rfl, (fun h => nomatch h), fun _ _ => ⟨rfl, keyed _ _, rfl⟩⟩
      | exact ⟨rfl, (fun h => nomatch h), fun _ hf => nomatch hf⟩
  split at h
  · cases h
    unfold executeSetKey applySetKey
    dsimp only
    split
    · exact ⟨rfl, (fun h => nomatch h), fun _ _ => ⟨rfl, keyed _ _, rfl⟩⟩
    · split
      · exact ⟨rfl, (fun h => nomatch h), fun _ _ => ⟨rfl, keyed _ _, rfl⟩⟩
      · exact ⟨rfl, (fun h => nomatch h), fun _ hf => nomatch hf⟩
  -- A failed entry and a reverted delegation both keep the writes before entry.
  split at h
  · split at h <;> cases h
    exact ⟨rfl, (fun h => nomatch h), fun _ _ =>
      ⟨rfl, (SameWrites.withReadsOf _ _).trans writes, rfl⟩⟩
  · rename_i first prepare
    obtain ⟨⟨evm, used⟩, call, h⟩ := bind_ok_iff.mp h
    split at h
    · split at h
      · split at h <;> cases h
        all_goals first
          | exact ⟨rfl, (fun h => nomatch h), fun _ _ =>
              ⟨rfl, (sameWrites_restoreTxState _ _).trans writes, rfl⟩⟩
          | exact ⟨rfl, (fun h => nomatch h), fun _ hf => nomatch hf⟩
      · cases h
        exact ⟨rfl, (fun h => nomatch h), fun _ hf => nomatch hf⟩
    · rename_i error
      cases h
      -- The failed call rolls back to its prepared state, which added only reads.
      have entry : SameWrites first.state s2 :=
        framePrepare_rel (R := fun a b => SameWrites b a) SameWrites.refl
          (fun ab bc => bc.trans ab) SameWrites.recordAccountRead prepare
      have failed : evm.error.isSome := Option.isSome_iff_ne_none.mpr (by simpa using error)
      exact ⟨rfl, (fun h => nomatch h), fun _ _ =>
        ⟨rfl, (processMessage_sameWrites_of_error call failed).trans (entry.trans writes),
          rfl⟩⟩

/-- A frame leaves the receipts of the earlier frames as they were. -/
theorem executeFrame_run_receipts {gasPrice index : Nat} {frame : Frame} {run : FrameRun}
    {outcome : FrameOutcome}
    (h : executeFrame fork blockEnv env gasPrice precompiles index frame run = .ok outcome) :
    outcome.run.receipts = run.receipts :=
  (executeFrame_facts h).1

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

/-! ## Executions in the last batch

A refill changes only state gas, which [rollback][batch] erases.

The [access records][bal] of the executions still reach the settled state.

[batch]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#behavior
[bal]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-7928.md#scope-and-inclusion
-/

variable {gasPrice index : Nat} {point : FrameCheckpoint} {loop : FrameLoop}
  {final : FrameRun} {frame : Frame} {rest : List Frame}

/-- The outcomes come from the actual runs up to their positions, with all reads retained. -/
def FrameExecutions (fork : Fork) (blockEnv : BlockEnvironment fork) (env : FrameTxEnv)
    (gasPrice : Nat) (precompiles : Address → Option Address) (frames : List Frame)
    (index : Nat) (loop : FrameLoop) (state : TransactionState) (outcomes : List FrameOutcome) :
    Prop :=
  ∀ i outcome, outcomes[i]? = some outcome →
    ∃ frame run, frames[i]? = some frame ∧
      runFrames fork blockEnv env gasPrice precompiles (frames.take i) index loop = .ok run ∧
      executeFrame fork blockEnv env gasPrice precompiles (index + i) frame
        { run with state := { run.state with transientStorage := ∅ } } = .ok outcome ∧
      outcome.run.state.ReadsLe state

/-- The loop applies refills, clears them and adds the frame's refund to the counter. -/
private def recorded (o : FrameOutcome) : FrameRun :=
  { o.run with
    receipts := applyRefunds o.run.receipts o.run.st.refunds ++ [o.receipt]
    st := { o.run.st with refunds := ∅ }
    journal := { o.run.journal with refund := o.run.journal.refund + o.refund } }

/-- A refill cannot affect the status or execution gas that a rollback keeps. -/
private theorem recorded_unrolled {run : FrameRun} {o : FrameOutcome}
    (eq : o.run.receipts = run.receipts) :
    (recorded o).receipts.map FrameReceipt.unrolled =
      run.receipts.map FrameReceipt.unrolled ++ [FrameReceipt.unrolled o.receipt] := by
  simp only [recorded, eq, List.map_append, List.map_cons, List.map_nil]
  congr 1
  apply List.ext_getElem
  · simp [applyRefunds]
  · intro i hi hj
    simp only [applyRefunds, List.getElem_map, List.getElem_mapIdx]
    rfl

/-- Either all remaining frames succeed or the first failure restores the checkpoint. -/
private def BatchEnd (fork : Fork) (blockEnv : BlockEnvironment fork) (env : FrameTxEnv)
    (gasPrice : Nat) (precompiles : Address → Option Address) (frames : List Frame)
    (index : Nat) (loop : FrameLoop) (point : FrameCheckpoint) (final : FrameRun) : Prop :=
  (∃ extra, final.receipts.map FrameReceipt.unrolled =
    loop.run.receipts.map FrameReceipt.unrolled ++ extra ∧
    ∀ r ∈ extra, r.status = .success) ∨
  ∃ (prior : List FrameOutcome) (failed : FrameOutcome),
    prior.length < frames.length ∧
    (∀ o ∈ prior, o.receipt.status = .success) ∧ failed.receipt.status = .failure ∧
    FrameExecutions fork blockEnv env gasPrice precompiles frames index loop final.state
      (prior ++ [failed]) ∧
    final.state = failed.run.state.restoreTxState point.run.state ∧
    final.st = point.run.st ∧ final.journal = point.run.journal ∧
    final.receipts = point.run.receipts ++
      (loop.run.receipts.map FrameReceipt.unrolled).drop point.first ++
      (prior ++ [failed]).map (fun o => FrameReceipt.unrolled o.receipt) ++
      List.replicate (frames.length - (prior.length + 1)) skippedReceipt

/-- The first execution determines how the loop continues, even on the closing frame. -/
private theorem runFrames_in_batch
    -- The loop is running.
    (running : loop.skip = false)
    -- The frame opens this batch or continues it.
    (opened : (if frame.flags.atomicBatch ∧ loop.batch.isNone then
      some { first := index, run := loop.run } else loop.batch) = some point)
    -- The loop finishes.
    (ok : runFrames fork blockEnv env gasPrice precompiles (frame :: rest) index loop =
      .ok final) :
    -- The frame actually ran with transient storage cleared.
    ∃ o, executeFrame fork blockEnv env gasPrice precompiles index frame
        { loop.run with state := { loop.run.state with transientStorage := ∅ } } = .ok o ∧
      -- A failure rolls back and skips until the boundary.
      ∀ more, runFrames fork blockEnv env gasPrice precompiles (frame :: more) index loop =
        runFrames fork blockEnv env gasPrice precompiles more (index + 1)
          (if o.receipt.status = .failure then
            { run := (recorded o).rollback point
              batch := if frame.flags.atomicBatch then some point else none
              skip := frame.flags.atomicBatch }
          else
            { run := recorded o
              batch := if frame.flags.atomicBatch then some point else none
              skip := false }) := by
  have step := fun more =>
    runFrames.eq_2 fork blockEnv env gasPrice precompiles index loop frame more
  have entry : (if frame.flags.atomicBatch ∧ loop.batch.isNone then
      { loop with batch := some { first := index, run := loop.run } } else loop) =
      { loop with batch := some point } := by
    split <;> rename_i h
    · rw [ite_eq_left h] at opened
      cases opened
      rfl
    · rw [ite_eq_right h] at opened
      rw [← opened]
  generalize ho : (if frame.flags.atomicBatch ∧ loop.batch.isNone then
    { loop with batch := some { first := index, run := loop.run } } else loop) = start at step
  rw [entry] at ho
  subst start
  simp only [running, Bool.false_eq_true, ↓reduceIte] at step
  have ran := (step rest).symm.trans ok
  split at ran
  · cases ran
  rename_i allowed
  obtain ⟨o, exec, ran⟩ := bind_ok_iff.mp ran
  split at ran
  · cases ran
  rename_i claim
  split at ran
  · cases ran
  rename_i verify
  refine ⟨o, mapError_ok_iff.mp exec, fun more => ?_⟩
  replace step := fun more => (step more).trans (ite_eq_right allowed)
  replace step := fun more => (step more).trans (by rw [exec])
  replace step := fun more => (step more).trans (ite_eq_right claim)
  replace step := fun more => (step more).trans (ite_eq_right verify)
  rw [step]
  cases frame.flags.atomicBatch <;> by_cases fail : o.receipt.status = .failure <;>
    simp [fail, recorded]

/-- After a failure, skipping through the last frame appends only zero receipts. -/
private theorem batchEnd_of_failure {o : FrameOutcome}
    -- The checkpoint precedes this execution.
    (le : point.first ≤ loop.run.receipts.length)
    -- The frame runs from this loop state.
    (exec : executeFrame fork blockEnv env gasPrice precompiles index frame
      { loop.run with state := { loop.run.state with transientStorage := ∅ } } = .ok o)
    -- The execution fails.
    (fail : o.receipt.status = .failure)
    -- The run ends after the skips.
    (ended : final = { (recorded o).rollback point with
      receipts := ((recorded o).rollback point).receipts ++
        List.replicate rest.length skippedReceipt }) :
    -- The failing frame alone ran from this point on.
    BatchEnd fork blockEnv env gasPrice precompiles (frame :: rest) index loop point final := by
  subst final
  refine .inr ⟨[], o, Nat.zero_lt_succ _, by simp, fail, ?_, rfl, rfl, rfl, ?_⟩
  · intro i x get
    cases i with
    | zero =>
      cases get
      exact ⟨frame, loop.run, rfl, rfl, exec, ⟨fun _ h => h, fun _ _ h => h⟩⟩
    | succ i => simp at get
  · have old := executeFrame_run_receipts exec
    have enough : point.first ≤ (loop.run.receipts.map FrameReceipt.unrolled).length := by
      simpa using le
    simp only [FrameRun.rollback, List.map_drop, recorded_unrolled (run := loop.run) old,
      List.drop_append_of_le_length enough, List.nil_append, List.map_cons, List.map_nil,
      List.length_cons, List.length_nil, Nat.zero_add, Nat.add_sub_cancel, List.append_assoc]

/-- A successful frame adds its own outcome before the executions of the suffix. -/
private theorem batchEnd_of_success {o : FrameOutcome}
    -- The checkpoint precedes this frame.
    (le : point.first ≤ loop.run.receipts.length)
    -- The frame runs from this loop state.
    (exec : executeFrame fork blockEnv env gasPrice precompiles index frame
      { loop.run with state := { loop.run.state with transientStorage := ∅ } } = .ok o)
    -- The execution succeeds.
    (success : o.receipt.status = .success)
    -- The next frame runs with the same open checkpoint.
    (step : ∀ more, runFrames fork blockEnv env gasPrice precompiles (frame :: more) index loop =
      runFrames fork blockEnv env gasPrice precompiles more (index + 1)
        { run := recorded o, batch := some point, skip := false })
    -- The remaining frames ran to completion.
    (ok : runFrames fork blockEnv env gasPrice precompiles rest (index + 1)
      { run := recorded o, batch := some point, skip := false } = .ok final)
    -- The suffix either succeeded or rolled back.
    (tail : BatchEnd fork blockEnv env gasPrice precompiles rest (index + 1)
      { run := recorded o, batch := some point, skip := false } point final) :
    -- The same alternative holds for the whole batch.
    BatchEnd fork blockEnv env gasPrice precompiles (frame :: rest) index loop point final := by
  have old := executeFrame_run_receipts exec
  have receipts := recorded_unrolled (run := loop.run) old
  rcases tail with ⟨extra, eq, good⟩ | ⟨prior, failed, lt, good, fail, ran, state, st, jr, eq⟩
  · refine .inl ⟨FrameReceipt.unrolled o.receipt :: extra, ?_, ?_⟩
    · simp only [eq, receipts, List.append_assoc, List.cons_append, List.nil_append]
    · exact List.forall_mem_cons.mpr ⟨success, good⟩
  · refine .inr ⟨o :: prior, failed, Nat.succ_lt_succ lt,
      List.forall_mem_cons.mpr ⟨success, good⟩, fail, ?_, state, st, jr, ?_⟩
    · -- Running the first i + 1 frames means taking this step and the next i frames.
      intro i x get
      cases i with
      | zero =>
        cases get
        exact ⟨frame, loop.run, rfl, rfl, exec, runFrames_readsLe _ _ _ _ ok⟩
      | succ i =>
        obtain ⟨f, r, atFrame, before, executed, reads⟩ := ran i x get
        refine ⟨f, r, atFrame, ?_, ?_, reads⟩
        · rw [List.take_succ_cons, step]
          exact before
        · rw [show index + i.succ = index + 1 + i by omega]
          exact executed
    · -- Refills can change old state charges, which rollback discards.
      have enough : point.first ≤ (loop.run.receipts.map FrameReceipt.unrolled).length := by
        simpa using le
      simp only [eq, receipts, List.drop_append_of_le_length enough, List.length_cons,
        Nat.succ_sub_succ_eq_sub, List.cons_append, List.map_cons, List.append_assoc,
        List.nil_append]

/-- Walk the batch until the first failure or the successful closing frame. -/
private theorem runFrames_batchEnd {inner : List Frame} {closing : Frame}
    -- Every interior frame carries the flag.
    (flags : ∀ f ∈ inner, f.flags.atomicBatch = true)
    -- The last frame closes the batch.
    (last : closing.flags.atomicBatch = false)
    -- The loop has reached the batch and has yet to skip a frame.
    (running : loop.skip = false)
    -- The first flagged frame saves the checkpoint if the batch is new.
    (opened : loop.batch = some point ∨
      (inner ≠ [] ∧ loop.batch = none ∧ point = { first := index, run := loop.run }))
    -- The checkpoint is at or before the next receipt.
    (le : point.first ≤ loop.run.receipts.length)
    -- The batch finishes the transaction.
    (ok : runFrames fork blockEnv env gasPrice precompiles (inner ++ [closing]) index loop =
      .ok final) :
    -- The receipts distinguish success from rollback.
    BatchEnd fork blockEnv env gasPrice precompiles (inner ++ [closing]) index loop point
      final := by
  induction inner generalizing index loop with
  | nil =>
    have batch := opened.resolve_right (fun h => h.1 rfl)
    rw [List.nil_append] at ok ⊢
    obtain ⟨o, exec, step⟩ := runFrames_in_batch (point := point) running
      (by simp [batch]) ok
    rw [step] at ok
    by_cases fail : o.receipt.status = .failure
    · rw [ite_eq_left fail] at ok
      cases ok
      exact batchEnd_of_failure le exec fail (by simp)
    · rw [ite_eq_right fail] at ok
      cases ok
      obtain ⟨old, ran, -⟩ := executeFrame_facts exec
      refine .inl ⟨[FrameReceipt.unrolled o.receipt], recorded_unrolled (run := loop.run) old, ?_⟩
      simp only [List.mem_singleton, forall_eq, FrameReceipt.unrolled]
      cases hs : o.receipt.status <;> first | rfl | contradiction
  | cons frame inner ih =>
    have flag := flags frame (by simp)
    rw [List.cons_append] at ok ⊢
    obtain ⟨o, exec, step⟩ := runFrames_in_batch (point := point) running (by
      rcases opened with h | ⟨-, h, rfl⟩ <;> simp [flag, h]) ok
    rw [step] at ok
    by_cases fail : o.receipt.status = .failure
    · -- Only the tail through the closing frame gets skipped receipts.
      simp only [fail, flag, ↓reduceIte] at ok
      rw [runFrames_resume_after_failed_batch (suffix := []) rfl
        (fun f h => flags f (List.mem_cons_of_mem _ h)) last] at ok
      cases ok
      exact batchEnd_of_failure le exec fail (by simp)
    · simp only [fail, flag, ↓reduceIte] at step ok
      obtain ⟨old, ran, -⟩ := executeFrame_facts exec
      have success : o.receipt.status = .success := by
        cases hs : o.receipt.status <;> first | rfl | contradiction
      refine batchEnd_of_success le exec success step ok
        (ih (fun f h => flags f (List.mem_cons_of_mem _ h)) rfl (.inl rfl) ?_ ok)
      simp only [recorded, applyRefunds, List.length_append, List.length_mapIdx, old]
      exact Nat.le_trans le (Nat.le_succ _)

/-! ## Settlement after a failure -/

variable {validation : FrameValidation} {fees : FrameFees} {baseFee blobBaseFee : Nat}
  {state : TransactionState} {out : FrameTxOutput} {pre : List Frame}

/-- Settlement uses the receipts of the actual run and preserves its reads. -/
private theorem settled_frames
    -- The transaction settles.
    (h : processFrameTransaction fork blockEnv validation env fees baseFee blobBaseFee state
      precompiles = .ok out) :
    -- The whole frame loop runs from the transaction's initial state.
    ∃ run : FrameRun, runFrames fork blockEnv env fees.gasPrice precompiles env.tx.frames 0
        (.start env.tx state) = .ok run ∧
      -- The approved payer receives the refund before the coinbase receives its tip.
      run.st.payer = some out.payer ∧
      FramePaid fork blockEnv env baseFee blobBaseFee out out.payer run.state out.state ∧
      -- Neither credit drops any reads.
      run.state.ReadsLe out.state ∧
      -- Settlement takes the receipts, logs and state gas from that same run.
      out.receipts = run.receipts ∧
      out.logs = (run.receipts.map (·.logs)).flatten ∧
      out.settlement.stateGas = (run.receipts.map (·.gasUsed.state)).sum := by
  obtain ⟨run, ran, payer, paid⟩ := processFrameTransaction_eq_ok h
  refine ⟨run, ran, payer, paid, ?_, ?_⟩
  · obtain ⟨mid, refund, tip⟩ := paid
    exact (readsLe_modifyState refund).trans (readsLe_modifyState tip)
  · unfold processFrameTransaction at h
    obtain ⟨actual, hrun, h⟩ := bind_ok_iff.mp h
    cases ran.symm.trans hrun
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
      obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
      cases h
      exact ⟨rfl, rfl, rfl⟩
    · cases h

/-- Comparing writes suffices for account balances because both runs use the same block. -/
private theorem blockState_runFrames_start {frames : List Frame}
    (ok : runFrames fork blockEnv env gasPrice precompiles frames 0 (.start env.tx state) =
      .ok final) :
    final.state.blockState = state.blockState :=
  ((frameSteps_nonceLe state).runFrames _ _ _ _ ok
    (FrameSteps.loopHas_start ⟨NonceLe.refl _, rfl⟩)).2

/-- Each unrolled or skipped receipt contributes no logs or state gas. -/
private theorem rollback_totals (rs : List FrameReceipt) (executed : List FrameOutcome) (n : Nat) :
    let receipts := rs ++ executed.map (fun o => FrameReceipt.unrolled o.receipt) ++
      List.replicate n skippedReceipt
    (receipts.map (·.logs)).flatten = (rs.map (·.logs)).flatten ∧
    (receipts.map (·.gasUsed.state)).sum = (rs.map (·.gasUsed.state)).sum := by
  dsimp only
  induction n with
  | zero =>
    simp only [List.replicate_zero, List.append_nil]
    induction executed with
    | nil => simp
    | cons o os ih =>
      simpa [List.map_append, List.flatten_append, List.sum_append, FrameReceipt.unrolled]
        using ih
  | succ n ih =>
    simpa [List.replicate_succ, List.flatten_append, List.sum_append, skippedReceipt] using ih

/-- A failed receipt in the final atomic batch identifies the rollback and both fee credits. -/
theorem processFrameTransaction_of_failed_final_batch {inner : List Frame} {closing : Frame}
    -- The transaction settles.
    (h : processFrameTransaction fork blockEnv validation env fees baseFee blobBaseFee state
      precompiles = .ok out)
    -- The batch is a suffix.
    (frames : env.tx.frames = pre ++ (inner ++ [closing]))
    -- The preceding frame, if any, has its batch flag clear.
    (boundary : ∀ front f, pre = front ++ [f] → f.flags.atomicBatch = false)
    -- At least one flagged frame precedes the unflagged closing frame.
    (nonempty : inner ≠ [])
    -- Every frame before the last in this suffix carries the flag.
    (flags : ∀ f ∈ inner, f.flags.atomicBatch = true)
    -- The last frame closes the batch.
    (last : closing.flags.atomicBatch = false)
    -- Some settled receipt in that suffix reports failure.
    (failure : FrameStatus.failure ∈ (out.receipts.drop pre.length).map (·.status)) :
    -- The actual prefix determines the checkpoint.
    ∃ (entry final : FrameRun) (prior : List FrameOutcome) (failed : FrameOutcome),
      runFrames fork blockEnv env fees.gasPrice precompiles pre 0 (.start env.tx state) =
        .ok entry ∧
      -- The full loop ends at the state before settlement.
      runFrames fork blockEnv env fees.gasPrice precompiles env.tx.frames 0
        (.start env.tx state) = .ok final ∧
      -- The prefix accounts for every earlier receipt.
      entry.receipts.length = pre.length ∧
      -- Exactly the frames through the failure ran, and settlement keeps their reads.
      prior.length ≤ inner.length ∧
      FrameExecutions fork blockEnv env fees.gasPrice precompiles (inner ++ [closing])
        pre.length { run := entry, batch := none, skip := false } out.state (prior ++ [failed]) ∧
      -- Every earlier execution in the batch succeeded.
      (∀ o ∈ prior, o.receipt.status = .success) ∧
      -- The next frame failed.
      failed.receipt.status = .failure ∧
      -- Rollback restores the checkpoint's writes, including the vouches.
      final.state = failed.run.state.restoreTxState entry.state ∧
      -- All accounts, code and storage read as at batch entry.
      final.state.ReadsAs entry.state ∧
      -- Approval and ownership of state charges revert.
      final.st = entry.st ∧
      -- The checkpoint also determines the warm accesses and refund.
      final.journal = entry.journal ∧
      -- The prefix regains its receipts and the batch keeps only statuses and execution gas.
      out.receipts = entry.receipts ++
        (prior ++ [failed]).map (fun o => FrameReceipt.unrolled o.receipt) ++
        List.replicate (inner.length - prior.length) skippedReceipt ∧
      -- Only the prefix contributes logs and state gas.
      out.logs = (entry.receipts.map (·.logs)).flatten ∧
      out.settlement.stateGas = (entry.receipts.map (·.gasUsed.state)).sum ∧
      -- The checkpoint already named the payer.
      entry.st.payer = some out.payer ∧
      -- The payer receives the refund, then the coinbase receives the tip.
      FramePaid fork blockEnv env baseFee blobBaseFee out out.payer final.state out.state ∧
      -- Every other account reads as it did before the batch.
      TransactionState.SameOutside [out.payer, blockEnv.coinbase] entry.state out.state := by
  obtain ⟨final, ran, payer, paid, reads, receipts, logs, gas⟩ := settled_frames h
  have whole := ran
  rw [frames] at ran
  obtain ⟨entry, -, start, finish⟩ := runFrames_split_of_boundary boundary ran
  have count : entry.receipts.length = pre.length :=
    runFrames_receipts_length (all := pre) (index := 0) (run := (FrameLoop.start env.tx state).run)
      (Nat.zero_le _) rfl start
  have ended := runFrames_batchEnd (point := { first := pre.length, run := entry })
    flags last rfl (.inr ⟨nonempty, rfl, rfl⟩) (Nat.le_of_eq count.symm) finish
  rcases ended with ⟨extra, eq, good⟩ | ⟨prior, failed, lt, good, fail, trace, back, st, jr, eq⟩
  · -- A completed batch of successes cannot contain the observed failure.
    have drop := congrArg (List.drop pre.length) eq
    simp only [List.length_map, count, List.drop_left'] at drop
    rw [receipts] at failure
    obtain ⟨r, mem, status⟩ := List.mem_map.mp failure
    have bad := good (FrameReceipt.unrolled r) (by
      rw [← drop, ← List.map_drop]
      exact List.mem_map_of_mem mem)
    exact absurd status (by rw [show r.status = .success from bad]; simp)
  · have bound : prior.length ≤ inner.length := by simpa [Nat.lt_succ_iff] using lt
    have shape : final.receipts = entry.receipts ++
        (prior ++ [failed]).map (fun o => FrameReceipt.unrolled o.receipt) ++
        List.replicate (inner.length - prior.length) skippedReceipt := by
      simpa [List.drop_eq_nil_of_le (by simp [count] :
        (entry.receipts.map FrameReceipt.unrolled).length ≤ pre.length)] using eq
    rw [shape] at logs gas
    have totals := rollback_totals entry.receipts (prior ++ [failed]) (inner.length - prior.length)
    have restored : final.state.ReadsAs entry.state := by
      have same := (blockState_runFrames_start whole).trans (blockState_runFrames_start start).symm
      rw [back] at same ⊢
      exact TransactionState.readsAs_restoreTxState same
    refine ⟨entry, final, prior, failed, start, whole, count, bound, ?_, good, fail, back,
      restored, st, jr, receipts.trans shape, logs.trans totals.1, gas.trans totals.2, ?_, paid,
      restored.1.trans paid.facts.1⟩
    · intro i o get
      obtain ⟨f, r, found, before, exec, kept⟩ := trace i o get
      exact ⟨f, r, found, before, exec, kept.trans reads⟩
    · rw [st] at payer
      exact payer

/-- No refill changes a receipt when the loop has already applied them all. -/
private theorem applyRefunds_empty (rs : List FrameReceipt) : applyRefunds rs ∅ = rs := by
  apply List.mapIdx_eq_iff.mpr
  intro i
  cases rs[i]? <;> simp

/-- A failed unbatched last frame leaves the prefix intact after clearing transient storage. -/
theorem processFrameTransaction_of_failed_unbatched_last
    -- The transaction settles.
    (h : processFrameTransaction fork blockEnv validation env fees baseFee blobBaseFee state
      precompiles = .ok out)
    -- The frame ends the transaction.
    (frames : env.tx.frames = pre ++ [frame])
    -- The preceding frame, if any, has its batch flag clear.
    (boundary : ∀ front f, pre = front ++ [f] → f.flags.atomicBatch = false)
    -- The last frame also has its batch flag clear.
    (last : frame.flags.atomicBatch = false)
    -- The final receipt reports failure.
    (failure : (out.receipts[pre.length]?).map (·.status) = some .failure) :
    -- Running the prefix gives the state before the last frame.
    ∃ (entry : FrameRun) (o : FrameOutcome),
      runFrames fork blockEnv env fees.gasPrice precompiles pre 0 (.start env.tx state) =
        .ok entry ∧
      -- The last frame ran and failed.
      executeFrame fork blockEnv env fees.gasPrice precompiles pre.length frame
        { entry with state := { entry.state with transientStorage := ∅ } } = .ok o ∧
      o.receipt.status = .failure ∧
      -- Its reads survive, and its writes revert to the state at frame entry.
      o.run.state.ReadsLe out.state ∧
      o.run.state.ReadsAs { entry.state with transientStorage := ∅ } ∧
      -- The earlier receipts, logs and charges survive unchanged.
      out.receipts = entry.receipts ++ [failedReceipt o.receipt.gasUsed.execution] ∧
      out.logs = (entry.receipts.map (·.logs)).flatten ∧
      out.settlement.stateGas = (entry.receipts.map (·.gasUsed.state)).sum ∧
      -- The only subsequent writes are the fee credits.
      FramePaid fork blockEnv env baseFee blobBaseFee out out.payer o.run.state out.state := by
  obtain ⟨final, ran, _, paid, reads, receipts, logs, gas⟩ := settled_frames h
  have whole := ran
  rw [frames] at ran
  obtain ⟨entry, clear, start, finish⟩ := runFrames_split_of_boundary boundary ran
  have count : entry.receipts.length = pre.length :=
    runFrames_receipts_length (all := pre) (index := 0) (run := (FrameLoop.start env.tx state).run)
      (Nat.zero_le _) rfl start
  -- With no open batch the loop records the outcome and finishes directly.
  rw [runFrames.eq_2] at finish
  simp only [last, Bool.false_eq_true, false_and, ↓reduceIte] at finish
  split at finish
  · cases finish
  obtain ⟨o, exec, finish⟩ := bind_ok_iff.mp finish
  split at finish
  · cases finish
  rename_i proof
  split at finish
  · cases finish
  have endRun : final = recorded o := by cases finish; rfl
  rw [endRun] at receipts logs gas reads paid
  have executed := mapError_ok_iff.mp exec
  obtain ⟨old, _, onFail⟩ := executeFrame_facts executed
  have earlier : o.run.receipts = entry.receipts := old
  have size : (applyRefunds o.run.receipts o.run.st.refunds).length = pre.length := by
    simp [applyRefunds, earlier, count]
  -- The appended receipt is exactly the one at the observed position.
  rw [receipts, recorded] at failure
  simp only [List.getElem?_append_right (Nat.le_of_eq size), size, Nat.sub_self,
    List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at failure
  obtain ⟨failed, writes, kept⟩ := onFail (fun eq => proof ⟨eq, failure⟩) failure
  have shape : (recorded o).receipts =
      entry.receipts ++ [failedReceipt o.receipt.gasUsed.execution] := by
    simp only [recorded, earlier, kept, clear, applyRefunds_empty]
    exact congrArg (fun r => entry.receipts ++ [r]) failed
  refine ⟨entry, o, start, executed, failure, reads, ?_, receipts.trans shape, ?_, ?_, paid⟩
  · have same := (blockState_runFrames_start whole).trans (blockState_runFrames_start start).symm
    rw [endRun] at same
    exact ⟨fun a _ => ⟨writes.getAccountOptional same a, writes.getStorage same a,
      fun _ => by simp only [TransactionState.getTransientStorage, writes.transientStorage]⟩,
      writes.getCode same⟩
  · simpa [shape, failedReceipt] using logs
  · simpa [shape, failedReceipt] using gas

end EthLib.Execution.Transactions
