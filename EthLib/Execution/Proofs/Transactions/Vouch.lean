-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
module

public import EthLib.Execution.Proofs.Transactions.FrameBatch
public import EthLib.Execution.Proofs.Transactions.FrameSteps

/-!
# Proofs: a failed frame or an unrolled batch restores the vouches

[EIP-8565][eip8565] restores the vouch storage when a frame fails or an atomic batch is unrolled.

[eip8565]: https://github.com/ethereum/EIPs/blob/70b153fe0fa9a472de8debaaa8e1b0cf83fc1c12/EIPS/eip-8565.md#vouch-storage
-/

@[expose] public section

namespace EthLib.Execution

open EthLib.Base
open State

variable {fork : Fork}

namespace Transactions

open Evm FrameTransactions

/-- A failed frame ends with the vouches it started with, including those of earlier frames. -/
theorem vouchStorage_executeFrame_of_failure {blockEnv : BlockEnvironment fork}
    {env : FrameTxEnv} {gasPrice : Nat} {precompiles : Address → Option Address}
    {index : Nat} {frame : Frame} {run : FrameRun} {outcome : FrameOutcome}
    (ran : executeFrame fork blockEnv env gasPrice precompiles index frame run = .ok outcome)
    (failed : outcome.receipt.status = .failure) :
    outcome.run.state.vouchStorage = run.state.vouchStorage := by
  unfold executeFrame at ran
  dsimp only at ran
  generalize env.tx.resolveTarget frame = target at ran
  generalize frameOrigin env frame = origin at ran
  generalize hs : (if frame.value ≠ 0 then (run.state.recordAccountRead target).recordAccountRead
    origin else run.state.recordAccountRead target) = state at ran
  have unchanged : state.vouchStorage = run.state.vouchStorage := by
    subst state
    split <;> rfl
  by_cases proof : frame.mode = .proof
  · rw [ite_eq_left proof] at ran
    obtain ⟨⟨_, _⟩, claim, ran⟩ := bind_ok_iff.mp ran
    cases ran
    exact (congrArg TransactionState.vouchStorage (proveClaim_readsMore claim).rest).trans rfl
  rw [ite_eq_right proof] at ran
  split at ran
  · cases ran
    rfl
  split at ran
  · split at ran <;> cases ran <;> first | rfl | cases failed
  split at ran
  · cases ran
    exact unchanged
  -- A failed replacement keeps the paid reads and leaves the vouches unchanged.
  split at ran
  · split at ran <;> cases ran <;> first | exact unchanged | cases failed
  split at ran
  · split at ran <;> cases ran
    exact unchanged
  · rename_i first prepare
    obtain ⟨⟨evm, used⟩, call, ran⟩ := bind_ok_iff.mp ran
    split at ran
    · split at ran
      · split at ran <;> cases ran <;> first | exact unchanged | cases failed
      · cases ran
        cases failed
    · rename_i error
      cases ran
      have ready : first.state.vouchStorage = state.vouchStorage :=
        framePrepare_rel (R := fun a b => b.vouchStorage = a.vouchStorage)
          (fun _ => rfl) (fun ab bc => bc.trans ab) (fun _ _ => rfl) prepare
      have failedCall : evm.error.isSome := Option.isSome_iff_ne_none.mpr (by simpa using error)
      exact (processMessage_sameWrites_of_error call failedCall).vouchStorage.trans
        (ready.trans unchanged)

/-- A batch failure restores the vouches at the checkpoint of the batch.

The run ends at the closing frame, which can itself be the frame that failed. -/
theorem vouchStorage_runFrames_of_batch_failure {blockEnv : BlockEnvironment fork}
    {env : FrameTxEnv} {gasPrice : Nat} {precompiles : Address → Option Address}
    {index : Nat} {frame : Frame} {rest : List Frame} {loop : FrameLoop}
    {point : FrameCheckpoint} {outcome : FrameOutcome} {after : FrameRun}
    -- The loop is executing frames.
    (running : loop.skip = false)
    -- The frame starts a batch or belongs to one with checkpoint `point`.
    (opened : (if frame.flags.atomicBatch ∧ loop.batch.isNone then
      some { first := index, run := loop.run } else loop.batch) = some point)
    -- Execution starts after the loop clears transient storage.
    (executes : executeFrame fork blockEnv env gasPrice precompiles index frame
      { loop.run with state := { loop.run.state with transientStorage := ∅ } } = .ok outcome)
    -- The receipt records a failure.
    (failed : outcome.receipt.status = .failure)
    -- The remaining frames end at the batch boundary.
    (toEnd : if frame.flags.atomicBatch then
        ∃ skipped closing, rest = skipped ++ [closing] ∧
          (∀ f ∈ skipped, f.flags.atomicBatch = true) ∧ closing.flags.atomicBatch = false
      else rest = [])
    -- The loop returns the state just after that boundary.
    (ran : runFrames fork blockEnv env gasPrice precompiles (frame :: rest) index loop =
      .ok after) :
    -- The vouch storage is the one at the checkpoint.
    after.state.vouchStorage = point.run.state.vouchStorage := by
  rw [runFrames.eq_2] at ran
  have openedRun : (if frame.flags.atomicBatch ∧ loop.batch.isNone then
      { loop with batch := some { first := index, run := loop.run } } else loop) =
      { loop with batch := some point } := by
    split
    · rename_i opens
      rw [ite_eq_left opens] at opened
      cases opened
      rfl
    · rename_i closed
      rw [ite_eq_right closed] at opened
      rw [← opened]
  dsimp only at ran
  rw [openedRun] at ran
  simp only [running, Bool.false_eq_true, ↓reduceIte, bind, Except.bind,
    Except.mapError, executes, failed, and_true] at ran
  split at ran
  · cases ran
  split at ran
  · cases ran
  split at ran
  · cases ran
  cases batched : frame.flags.atomicBatch
  · simp only [batched, Bool.false_eq_true, ↓reduceIte] at toEnd
    subst rest
    simp only [batched, Bool.not_false] at ran
    cases ran
    rfl
  · simp only [batched, ↓reduceIte] at toEnd
    obtain ⟨skipped, closing, rfl, interior, boundary⟩ := toEnd
    simp only [batched, Bool.not_true, Bool.false_eq_true] at ran
    rw [runFrames_resume_after_failed_batch (suffix := []) rfl interior boundary] at ran
    cases ran
    rfl

end Transactions

end EthLib.Execution
