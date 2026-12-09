module

public import EthLib.Execution.Transactions.FrameProcess

/-!
# Proofs: atomic batch failure and resumption in EIP-8141

Replacing a skipped frame keeps execution unchanged when it preserves the batch-boundary flag.

A failed frame in an open batch rolls back and skips through the closing frame.

Execution then resumes on the suffix with the batch cleared.

Source: [EIP-8141][eip-8141].

[eip-8141]: https://github.com/ethereum/EIPs/blob/d44d2fd4d748a6b5620529e377349d865e9fc7f0/EIPS/eip-8141.md#behavior
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.FrameTransactions

/-- Replacing a skipped frame keeps execution unchanged if it keeps the batch-boundary flag.

Requires `loop.skip = true`. -/
theorem runFrames_skip_replacement
    (fork : Fork) (blockEnv : BlockEnvironment fork) (env : FrameTxEnv)
    (gasPrice : Nat) (precompiles : Address → Option Address)
    (first second : Frame) (rest : List Frame) (index : Nat) (loop : FrameLoop)
    (skipping : loop.skip = true)
    (sameBoundary : first.flags.atomicBatch = second.flags.atomicBatch) :
    runFrames fork blockEnv env gasPrice precompiles (first :: rest) index loop =
      runFrames fork blockEnv env gasPrice precompiles (second :: rest) index loop := by
  rw [runFrames.eq_2, runFrames.eq_2, sameBoundary]
  by_cases opens : second.flags.atomicBatch = true ∧ loop.batch = none <;>
    simp [opens, skipping]

/-- A failed open batch skips every frame through the closing frame and resumes the suffix.

The suffix resumes at the next index with one skipped receipt for each discarded frame. -/
theorem runFrames_resume_after_failed_batch
    (fork : Fork) (blockEnv : BlockEnvironment fork) (env : FrameTxEnv)
    (gasPrice : Nat) (precompiles : Address → Option Address)
    (skipped : List Frame) (closing : Frame) (suffix : List Frame)
    (index : Nat) (loop : FrameLoop)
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
    -- Opening a batch keeps `run`, `skip`, and `prefixEnd`, and `closing` clears `batch`.
    by_cases hopen : loop.batch.isNone = true
    · simp only [inner, hopen, and_self, ↓reduceIte, skipping]
      rw [ih (index + 1) { loop with
        run := { loop.run with receipts := loop.run.receipts ++ [skippedReceipt] }
        batch := some ⟨index, loop.run⟩
        skip := true } rfl tailInterior]
      rw [show index + 1 + (skipped.length + 1) = index + (skipped.length + 1 + 1) by omega]
      simp [List.replicate_succ, List.append_assoc]
    · simp only [inner, hopen, and_false, Bool.false_eq_true, ↓reduceIte, skipping]
      rw [ih (index + 1) { loop with
        run := { loop.run with receipts := loop.run.receipts ++ [skippedReceipt] }
        skip := true } rfl tailInterior]
      rw [show index + 1 + (skipped.length + 1) = index + (skipped.length + 1 + 1) by omega]
      simp [List.replicate_succ, List.append_assoc]

/-- After the validation prefix, a failed frame in an open batch rolls back and resumes the suffix.

Every frame through the closing frame gets a skipped receipt, and the batch clears. -/
theorem runFrames_resume_after_execution_failure
    (fork : Fork) (blockEnv : BlockEnvironment fork) (env : FrameTxEnv)
    (gasPrice : Nat) (precompiles : Address → Option Address)
    (failed closing : Frame) (skipped suffix : List Frame)
    (index : Nat) (loop : FrameLoop) (batchPoint : FrameCheckpoint)
    (outcome : FrameOutcome)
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
    let refundedReceipts := applyRefunds outcome.run.receipts outcome.run.st.refunds
    let rolled :=
      { outcome.run with receipts := refundedReceipts ++ [outcome.receipt] }.rollback batchPoint
    runFrames fork blockEnv env gasPrice precompiles (failed :: (skipped ++ closing :: suffix))
        index loop =
      runFrames fork blockEnv env gasPrice precompiles suffix (index + 1 + (skipped.length + 1))
        { loop with
          run := { rolled with
            receipts := rolled.receipts ++ List.replicate (skipped.length + 1) skippedReceipt }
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
  simp [insideBatch, opened, running, allowed, executes, failure, notProof, notVerify,
    notAssert, hprefix, bind, Except.bind, Except.mapError]
  have resumes :=
    runFrames_resume_after_failed_batch fork blockEnv env gasPrice precompiles skipped closing
      suffix (index + 1)
      { loop with
        run := { outcome.run with
          receipts := applyRefunds outcome.run.receipts outcome.run.st.refunds ++
            [outcome.receipt] }.rollback batchPoint
        skip := true }
      rfl interior boundary
  dsimp [FrameRun.rollback] at resumes ⊢
  simpa [opened, hprefix, List.append_assoc] using resumes

end EthLib.Execution.Transactions
