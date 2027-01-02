module

public import EthLib.Execution.Transactions.FrameProcess

/-!
# Proofs: batch failures in the frame loop

A skipped frame can be swapped for any frame with the same batch flag.

A failing frame of an open batch rolls the batch back, and the rest of the batch is skipped.

The frames then resume after the batch, with no batch open.

Running a prefix through such a boundary gives the starting state for the remaining frames.

Source: [EIP-8141][eip-8141].

[eip-8141]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#behavior
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.FrameTransactions

variable {fork : Fork} {blockEnv : BlockEnvironment fork} {env : FrameTxEnv} {gasPrice : Nat}
  {precompiles : Address → Option Address}

/-- While the loop skips, the next frame can be swapped for one with the same batch flag. -/
theorem runFrames_skip_replacement {first second : Frame} {rest : List Frame} {index : Nat}
    {loop : FrameLoop}
    (skipping : loop.skip = true)
    (sameBoundary : first.flags.atomicBatch = second.flags.atomicBatch) :
    runFrames fork blockEnv env gasPrice precompiles (first :: rest) index loop =
      runFrames fork blockEnv env gasPrice precompiles (second :: rest) index loop := by
  rw [runFrames.eq_2, runFrames.eq_2, sameBoundary]
  by_cases opens : second.flags.atomicBatch = true ∧ loop.batch = none <;>
    simp [opens, skipping]

/-- While the loop skips, each frame through the first one without the batch flag is skipped.

The suffix resumes after that frame, with no batch, no skip, and one skipped receipt per frame. -/
theorem runFrames_resume_after_failed_batch {skipped : List Frame} {closing : Frame}
    {suffix : List Frame} {index : Nat} {loop : FrameLoop}
    (skipping : loop.skip = true)
    (interior : ∀ frame ∈ skipped, frame.flags.atomicBatch = true)
    (boundary : closing.flags.atomicBatch = false) :
    runFrames fork blockEnv env gasPrice precompiles (skipped ++ closing :: suffix) index loop =
      runFrames fork blockEnv env gasPrice precompiles suffix (index + (skipped.length + 1))
        { loop with
          run := { loop.run with
            receipts := loop.run.receipts ++ List.replicate (skipped.length + 1) skippedReceipt }
          batch := none
          skip := false } := by
  induction skipped generalizing index loop with
  | nil =>
    simp [runFrames.eq_2, boundary, skipping]
  | cons frame skipped ih =>
    have inner := interior frame (by simp)
    have tailInterior : ∀ f ∈ skipped, f.flags.atomicBatch = true :=
      fun f member => interior f (List.mem_cons_of_mem _ member)
    simp only [List.cons_append, List.length_cons]
    conv =>
      lhs
      rw [runFrames.eq_2]
    -- Opening a batch changes only the open batch, which the closing frame clears later.
    by_cases hopen : loop.batch.isNone = true
    · simp only [inner, hopen, and_self, ↓reduceIte, skipping]
      rw [ih (index := index + 1) (loop := { loop with
        run := { loop.run with receipts := loop.run.receipts ++ [skippedReceipt] }
        batch := some ⟨index, loop.run⟩
        skip := true }) rfl tailInterior]
      rw [show index + 1 + (skipped.length + 1) = index + (skipped.length + 1 + 1) by omega]
      simp [List.replicate_succ, List.append_assoc]
    · simp only [inner, hopen, and_false, Bool.false_eq_true, ↓reduceIte, skipping]
      rw [ih (index := index + 1) (loop := { loop with
        run := { loop.run with receipts := loop.run.receipts ++ [skippedReceipt] }
        skip := true }) rfl tailInterior]
      rw [show index + 1 + (skipped.length + 1) = index + (skipped.length + 1 + 1) by omega]
      simp [List.replicate_succ, List.append_assoc]

/-- A failing batch frame rolls the batch back and resumes the suffix.

The frames that ran in the batch keep unrolled receipts.

Each later frame through the closing frame gets a skipped receipt, and the batch and the skip clear.

Proof and `VERIFY` frames are left out, since their failure ends the loop. -/
theorem runFrames_resume_after_execution_failure {failed closing : Frame}
    {skipped suffix : List Frame} {index : Nat} {loop : FrameLoop} {batchPoint : FrameCheckpoint}
    {outcome : FrameOutcome}
    (running : loop.skip = false) (opened : loop.batch = some batchPoint)
    (insideBatch : failed.flags.atomicBatch = true)
    (senderAllowed : failed.mode = .sender → loop.run.st.senderApproved = true)
    (notProof : failed.mode ≠ .proof) (notVerify : failed.mode ≠ .verify)
    (executes : executeFrame fork blockEnv env gasPrice precompiles index failed
      { loop.run with state := { loop.run.state with transientStorage := ∅ } } = .ok outcome)
    (failure : outcome.receipt.status = .failure)
    (interior : ∀ frame ∈ skipped, frame.flags.atomicBatch = true)
    (boundary : closing.flags.atomicBatch = false) :
    runFrames fork blockEnv env gasPrice precompiles (failed :: (skipped ++ closing :: suffix))
        index loop =
      runFrames fork blockEnv env gasPrice precompiles suffix (index + 1 + (skipped.length + 1))
        { loop with
          -- The rollback restores the checkpoint, except for the state and the receipts.
          run := { batchPoint.run with
            state := outcome.run.state.restoreTxState batchPoint.run.state
            receipts := batchPoint.run.receipts ++
              ((applyRefunds outcome.run.receipts outcome.run.st.refunds ++
                [outcome.receipt]).drop batchPoint.first).map FrameReceipt.unrolled ++
              List.replicate (skipped.length + 1) skippedReceipt }
          batch := none
          skip := false } := by
  dsimp only
  have allowed : ¬(failed.mode = .sender ∧ loop.run.st.senderApproved = false) := by
    rintro ⟨sender, unapproved⟩
    rw [senderAllowed sender] at unapproved
    contradiction
  conv =>
    lhs
    rw [runFrames.eq_2]
  simp only [insideBatch, opened, Option.isNone_some, Bool.false_eq_true, and_false, ↓reduceIte,
    running, Bool.not_eq_eq_eq_not, Bool.not_true, allowed, bind, Except.bind, Except.mapError,
    executes, notProof, failure, and_true, notVerify, Option.isSome_some,
    List.map_drop, List.map_append, List.map_cons, List.map_nil, List.append_assoc]
  -- The rest of the batch is skipped from the rolled back run.
  have resumes :=
    runFrames_resume_after_failed_batch (fork := fork) (blockEnv := blockEnv) (env := env)
      (gasPrice := gasPrice) (precompiles := precompiles) (skipped := skipped)
      (closing := closing) (suffix := suffix) (index := index + 1) (loop :=
      { loop with
        run := { outcome.run with
          receipts := applyRefunds outcome.run.receipts outcome.run.st.refunds ++
            [outcome.receipt] }.rollback batchPoint
        skip := true })
      rfl interior boundary
  dsimp only [FrameRun.rollback] at resumes ⊢
  simpa only [List.map_drop, List.map_append, List.map_cons, List.map_nil, opened,
    List.append_assoc] using resumes

/-! ## The run at a batch boundary -/

/-- Every refill so far has already reached its receipt, also at the saved checkpoint. -/
private def RefillsApplied (loop : FrameLoop) : Prop :=
  loop.run.st.refunds = ∅ ∧ ∀ point, loop.batch = some point → point.run.st.refunds = ∅

/-- A step fixes the continuation and an unflagged frame closes the batch, even on a skip. -/
private theorem runFrames_continuation {frame : Frame} {rest : List Frame} {index : Nat}
    {loop : FrameLoop} {final : FrameRun}
    -- The loop has no pending refills.
    (ready : RefillsApplied loop)
    -- The loop finishes.
    (ok : runFrames fork blockEnv env gasPrice precompiles (frame :: rest) index loop =
      .ok final) :
    -- The next loop state has no pending refills.
    ∃ next, RefillsApplied next ∧
      -- The next state does not depend on the remaining frames.
      (∀ more, runFrames fork blockEnv env gasPrice precompiles (frame :: more) index loop =
        runFrames fork blockEnv env gasPrice precompiles more (index + 1) next) ∧
      -- An unflagged frame ends any open batch and any skip.
      (frame.flags.atomicBatch = false → next.batch = none ∧ next.skip = false) := by
  have step := fun more =>
    runFrames.eq_2 fork blockEnv env gasPrice precompiles index loop frame more
  -- Opening a batch saves a run whose refills have already reached its receipts.
  have saved : RefillsApplied (if frame.flags.atomicBatch ∧ loop.batch.isNone then
      { loop with batch := some { first := index, run := loop.run } } else loop) := by
    split
    · exact ⟨ready.1, fun _ eq => by cases eq; exact ready.1⟩
    · exact ready
  generalize (if frame.flags.atomicBatch ∧ loop.batch.isNone then
    { loop with batch := some { first := index, run := loop.run } } else loop) = opened
    at step saved
  cases skip : opened.skip with
  | true =>
    simp only [skip, ↓reduceIte] at step
    refine ⟨_, ?_, step, fun last => by simp [last]⟩
    split
    · exact saved
    · exact ⟨saved.1, fun _ h => nomatch h⟩
  | false =>
    simp only [skip, Bool.false_eq_true, ↓reduceIte] at step
    -- A denial, abort or failed proof or verification would have stopped the loop.
    have ran := (step rest).symm.trans ok
    split at ran
    · cases ran
    rename_i allowed
    obtain ⟨outcome, exec, ran⟩ := bind_ok_iff.mp ran
    split at ran
    · cases ran
    rename_i claim
    split at ran
    · cases ran
    rename_i verify
    replace step := fun more => (step more).trans (ite_eq_right allowed)
    replace step := fun more => (step more).trans (by rw [exec])
    replace step := fun more => (step more).trans (ite_eq_right claim)
    replace step := fun more => (step more).trans (ite_eq_right verify)
    refine ⟨_, ?_, step, ?_⟩
    · -- A step restores the saved run or clears the pending refills.
      cases h : opened.batch with
      | none => exact ⟨rfl, fun _ hp => nomatch hp⟩
      | some point =>
        have back := saved.2 point h
        dsimp only
        split <;> split <;> simp [RefillsApplied, FrameRun.rollback, back]
    · intro last
      cases opened.batch <;> simp [last]
      split <;> simp

/-- A prefix ending at a batch boundary leaves neither an open batch nor a skip. -/
private theorem runFrames_boundary {pre rest : List Frame} {index : Nat}
    {loop : FrameLoop} {final : FrameRun}
    -- The initial loop has no pending refills.
    (ready : RefillsApplied loop)
    -- An empty prefix starts outside a batch.
    (start : pre = [] → loop.batch = none ∧ loop.skip = false)
    -- The last frame of a nonempty prefix has no batch flag.
    (last : ∀ front f, pre = front ++ [f] → f.flags.atomicBatch = false)
    -- The complete run succeeds.
    (ok : runFrames fork blockEnv env gasPrice precompiles (pre ++ rest) index loop =
      .ok final) :
    -- The prefix determines the next run with no pending refills.
    ∃ run : FrameRun, run.st.refunds = ∅ ∧
      -- The loop resumes from this run for every continuation.
      ∀ more, runFrames fork blockEnv env gasPrice precompiles (pre ++ more) index loop =
        runFrames fork blockEnv env gasPrice precompiles more (index + pre.length)
          { run, batch := none, skip := false } := by
  induction pre generalizing index loop with
  | nil =>
    obtain ⟨closed, running⟩ := start rfl
    refine ⟨loop.run, ready.1, fun more => ?_⟩
    rw [← closed, ← running]
    rfl
  | cons frame pre ih =>
    rw [List.cons_append] at ok
    obtain ⟨next, fresh, step, boundary⟩ := runFrames_continuation ready ok
    rw [step] at ok
    obtain ⟨run, clear, resume⟩ := ih fresh
      (fun empty => boundary (last [] frame (by rw [empty]; rfl)))
      (fun front f eq => last (frame :: front) f (by rw [eq]; rfl)) ok
    refine ⟨run, clear, fun more => ?_⟩
    rw [List.cons_append, step, resume, List.length_cons, Nat.add_comm pre.length,
      ← Nat.add_assoc]

/-- An unflagged last frame lets the transaction resume from the run of its whole prefix. -/
theorem runFrames_split_of_boundary {pre rest : List Frame} {state : State.TransactionState}
    {final : FrameRun}
    -- The last frame before the split, if any, has no batch flag.
    (last : ∀ front f, pre = front ++ [f] → f.flags.atomicBatch = false)
    -- The transaction runs to completion.
    (ok : runFrames fork blockEnv env gasPrice precompiles (pre ++ rest) 0
      (.start env.tx state) = .ok final) :
    -- No pending refill crosses the boundary.
    ∃ run : FrameRun, run.st.refunds = ∅ ∧
      -- Running the prefix alone gives the checkpoint.
      runFrames fork blockEnv env gasPrice precompiles pre 0 (.start env.tx state) = .ok run ∧
      -- The suffix starts at that checkpoint, outside any batch.
      runFrames fork blockEnv env gasPrice precompiles rest pre.length
        { run, batch := none, skip := false } = .ok final := by
  obtain ⟨run, clear, resume⟩ := runFrames_boundary (loop := .start env.tx state)
    ⟨rfl, fun _ h => nomatch h⟩ (fun _ => ⟨rfl, rfl⟩) last ok
  refine ⟨run, clear, ?_, ?_⟩
  · simpa only [List.append_nil, runFrames.eq_1] using resume []
  · rw [resume, Nat.zero_add] at ok
    exact ok

end EthLib.Execution.Transactions
