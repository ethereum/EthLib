module

public import EthLib.Execution.Transactions.FrameProcess

/-!
# Proofs: batch and `ASSERT` failures in the frame loop

A skipped frame can be swapped for any frame with the same batch flag.

A failing frame of an open batch rolls the batch back, and the rest of the batch is skipped.

The frames then resume after the batch, with no batch open.

A failed `ASSERT` frame rolls back to the end of the validation prefix, and the rest is skipped.

Sources: [EIP-8141][eip-8141] and [EIP-7906][eip-7906].

[eip-8141]: https://github.com/ethereum/EIPs/blob/4ac9c0fd0002975c199cfdecc49f9c025d036bd6/EIPS/eip-8141.md#behavior
[eip-7906]: https://github.com/ethereum/EIPs/blob/bdec619add117cc7d79d21a0d6551216016b4104/EIPS/eip-7906.md#the-assert-frame-mode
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

/-- After the validation prefix, a failing batch frame rolls the batch back and resumes the suffix.

The frames that ran in the batch keep unrolled receipts.

Each later frame through the closing frame gets a skipped receipt, and the batch and the skip clear.

Proof, `VERIFY` and `ASSERT` frames are left out, since their failure ends the loop. -/
theorem runFrames_resume_after_execution_failure {failed closing : Frame}
    {skipped suffix : List Frame} {index : Nat} {loop : FrameLoop} {batchPoint : FrameCheckpoint}
    {outcome : FrameOutcome}
    (running : loop.skip = false) (opened : loop.batch = some batchPoint)
    (afterPrefix : loop.prefixEnd.isSome = true)
    (insideBatch : failed.flags.atomicBatch = true)
    (senderAllowed : failed.mode = .sender → loop.run.st.senderApproved = true)
    (notProof : failed.mode ≠ .proof) (notVerify : failed.mode ≠ .verify)
    (notAssert : failed.mode ≠ .assert)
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
  obtain ⟨prefixPoint, hprefix⟩ := Option.isSome_iff_exists.mp afterPrefix
  simp only [insideBatch, opened, Option.isNone_some, Bool.false_eq_true, and_false, ↓reduceIte,
    running, Bool.not_eq_eq_eq_not, Bool.not_true, allowed, bind, Except.bind, Except.mapError,
    executes, notProof, failure, and_true, notVerify, notAssert, Option.isSome_some, hprefix,
    false_and, List.map_drop, List.map_append, List.map_cons, List.map_nil, List.append_assoc]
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
  simpa only [List.map_drop, List.map_append, List.map_cons, List.map_nil, opened, hprefix,
    List.append_assoc] using resumes

/-- The refills that a frame gives back do not show in unrolled receipts, which drop state gas. -/
theorem map_unrolled_applyRefunds (receipts : List FrameReceipt)
    (refunds : Std.ExtTreeMap Nat Nat) :
    (applyRefunds receipts refunds).map FrameReceipt.unrolled =
      receipts.map FrameReceipt.unrolled := by
  apply List.ext_getElem (by simp [applyRefunds])
  intro i _ _
  simp [applyRefunds, FrameReceipt.unrolled]

/-- A failed `ASSERT` frame rolls the run back to the end of the validation prefix.

This holds when no failed batch is skipping, the prefix has ended, and the frame does not abort.

The frames since that point keep unrolled receipts, and each remaining frame gets a skipped one.

Without a payer there is no prefix end, and the transaction is invalid. -/
theorem runFrames_rollback_after_assert_failure {frame : Frame} {rest : List Frame} {index : Nat}
    {loop : FrameLoop} {outcome : FrameOutcome} {point : FrameCheckpoint}
    (running : loop.skip = false) (assertion : frame.mode = .assert)
    (saved : loop.prefixEnd = some point)
    (executes : executeFrame fork blockEnv env gasPrice precompiles index frame
      { loop.run with state := { loop.run.state with transientStorage := ∅ } } = .ok outcome)
    (failure : outcome.receipt.status = .failure) :
    runFrames fork blockEnv env gasPrice precompiles (frame :: rest) index loop =
      -- The rollback restores the checkpoint, except for the state and the receipts.
      .ok { point.run with
        -- The state keeps the reads and created accounts of the frames since the checkpoint.
        state := outcome.run.state.restoreTxState point.run.state
        -- The receipts since the checkpoint unroll, which hides the refills of the frame.
        receipts := point.run.receipts ++
          ((outcome.run.receipts ++ [outcome.receipt]).drop point.first).map
            FrameReceipt.unrolled ++
          rest.map fun _ => skippedReceipt } := by
  rw [runFrames.eq_2]
  -- Opening a batch changes neither the skip flag, the run nor the end of the prefix.
  by_cases opens : frame.flags.atomicBatch = true ∧ loop.batch.isNone = true <;>
    simp only [opens, running, assertion, failure, saved, executes, Bool.false_eq_true,
      false_and, and_self, reduceCtorEq, ↓reduceIte, Except.mapError, bind, Except.bind] <;>
    -- An unrolled receipt drops the state gas, from which the refills come off.
    simp only [FrameRun.rollback, List.map_drop, List.map_append, map_unrolled_applyRefunds] <;>
    rfl

end EthLib.Execution.Transactions
