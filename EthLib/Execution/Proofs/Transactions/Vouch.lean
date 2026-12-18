-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
module

public import EthLib.Execution.Proofs.Transactions.FrameBatch
public import EthLib.Execution.Proofs.Transactions.FrameSteps

/-!
# Proofs of rollback for VOUCH

[EIP-8565][eip8565] restores all vouches on a failed call, creation or frame.

The result covers a revert and an exceptional halt, including a failure to deposit code.

[eip8565]: https://github.com/ethereum/EIPs/blob/b178fd67360d5bb959d84e14b53813dd93d3db71/EIPS/eip-8565.md#vouch-storage
-/

@[expose] public section

namespace EthLib.Execution

open EthLib.Base
open State

variable {fork : Fork}

/-- Equal vouch maps give the same value at every address and key. -/
private theorem getVouchStorage_of_eq {after before : TransactionState}
    (same : after.vouchStorage = before.vouchStorage) :
    ∀ address key, after.getVouchStorage address key = before.getVouchStorage address key := by
  intro address key
  simp only [TransactionState.getVouchStorage, same]

namespace Evm

variable {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
  {message : Message fork} {state : TransactionState} {substate : Substate}
  {meter : Meter} {held : GasMeter.gasHeld meter ≤ message.gas}
  {ended : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas }}

/-- A failed call restores the map used by both call and frame rollback. -/
private theorem vouchMap_processMessage_of_error
    (ran : processMessage fork message state substate meter held = .ok ended)
    (failed : ended.val.error.isSome) : ended.val.state.vouchStorage = state.vouchStorage := by
  rw [processMessage_unfold] at ran
  obtain ⟨evm, -, rfl⟩ := map_ok_iff.mp ran
  rcases rollbackOnError_cases state evm.val with ⟨-, hr⟩ | ⟨hn, hr⟩
  · change (rollbackOnError state evm.val).state.vouchStorage = _
    rw [hr]
    rfl
  · change (rollbackOnError state evm.val).error.isSome = true at failed
    simp [hr, hn] at failed

/-- A failed call restores each vouch for any valid starting meter, including a frame meter. -/
theorem vouchStorage_processMessage_of_error
    (ran : processMessage fork message state substate meter held = .ok ended)
    (failed : ended.val.error.isSome) :
    ∀ address key, ended.val.state.getVouchStorage address key =
      state.getVouchStorage address key :=
  getVouchStorage_of_eq (vouchMap_processMessage_of_error ran failed)

omit [LawfulGasMeter Meter] in
/-- A failed deposit restores every vouch from before creation, even for a pending indicator. -/
private theorem vouchStorage_depositCode_of_error {init after : Evm fork Meter}
    (deposit : depositCode fork state init = .ok after) (failed : after.error.isSome) :
    after.state.vouchStorage = state.vouchStorage := by
  unfold depositCode at deposit
  dsimp only at deposit
  split at deposit
  · cases deposit
    rfl
  rename_i ok
  split at deposit
  · cases deposit
    unfold depositIndicator at failed ⊢
    dsimp only at failed ⊢
    split
    · rfl
    · rename_i empty
      split
      · rfl
      · rename_i charge
        simp only [ite_eq_right empty, charge] at failed
        exact absurd failed ok
  split at deposit
  · cases deposit
    rfl
  split at deposit
  · cases deposit
    rfl
  split at deposit
  · cases deposit
    split
    · rfl
    · rename_i early
      simp [early, ok] at failed
  split at deposit
  · cases deposit
    rfl
  obtain ⟨_, -, deposit⟩ := bind_ok_iff.mp deposit
  cases deposit
  exact absurd failed ok

/-- A creation that reverts or halts exceptionally restores all vouches. -/
theorem vouchStorage_processCreateMessage_of_error
    (ran : processCreateMessage fork message state substate meter held = .ok ended)
    (failed : ended.val.error.isSome) :
    ∀ address key, ended.val.state.getVouchStorage address key =
      state.getVouchStorage address key := by
  apply getVouchStorage_of_eq
  rw [processCreateMessage_unfold] at ran
  obtain ⟨_, -, ran⟩ := bind_ok_iff.mp ran
  obtain ⟨⟨init, _⟩, -, ran⟩ := bind_ok_iff.mp ran
  dsimp only at ran
  split at ran
  · cases ran
  · rename_i deposit
    cases ran
    exact vouchStorage_depositCode_of_error deposit failed

end Evm

namespace Transactions

open Evm FrameTransactions

/-- A failed frame restores the vouches at entry, including those from earlier frames. -/
theorem vouchStorage_executeFrame_of_failure {blockEnv : BlockEnvironment fork}
    {env : FrameTxEnv} {gasPrice : Nat} {precompiles : Address → Option Address}
    {index : Nat} {frame : Frame} {run : FrameRun} {outcome : FrameOutcome}
    (ran : executeFrame fork blockEnv env gasPrice precompiles index frame run = .ok outcome)
    (failed : outcome.receipt.status = .failure) :
    ∀ address key, outcome.run.state.getVouchStorage address key =
      run.state.getVouchStorage address key := by
  apply getVouchStorage_of_eq
  unfold executeFrame at ran
  dsimp only at ran
  generalize env.tx.resolveTarget frame = target at ran
  generalize frameOrigin env frame = origin at ran
  generalize hs : (if frame.value ≠ 0 then (run.state.recordAccountRead target).recordAccountRead
    origin else run.state.recordAccountRead target) = state at ran
  have unchanged : state.vouchStorage = run.state.vouchStorage := by
    subst state
    split <;> rfl
  split at ran
  · obtain ⟨⟨_, _⟩, claim, ran⟩ := bind_ok_iff.mp ran
    cases ran
    exact (congrArg TransactionState.vouchStorage (proveClaim_readsMore claim).rest).trans rfl
  split at ran
  · cases ran
    rfl
  split at ran
  · split at ran <;> cases ran <;> first | rfl | cases failed
  split at ran
  · cases ran
    exact unchanged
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
      exact (vouchMap_processMessage_of_error call failedCall).trans (ready.trans unchanged)

/-- A batch failure restores the value of each vouch at batch entry.

The run ends at the closing frame, which can itself be the frame that failed.

A failed ASSERT instead restores the end of the validation prefix. -/
theorem vouchStorage_runFrames_of_batch_failure {blockEnv : BlockEnvironment fork}
    {env : FrameTxEnv} {gasPrice : Nat} {precompiles : Address → Option Address}
    {index : Nat} {frame : Frame} {rest : List Frame} {loop : FrameLoop}
    {point : FrameCheckpoint} {outcome : FrameOutcome} {after : FrameRun}
    (running : loop.skip = false)
    (opened : (if frame.flags.atomicBatch ∧ loop.batch.isNone then
      some ⟨index, loop.run⟩ else loop.batch) = some point)
    (notAssert : frame.mode ≠ .assert)
    (executes : executeFrame fork blockEnv env gasPrice precompiles index frame
      { loop.run with state := { loop.run.state with transientStorage := ∅ } } = .ok outcome)
    (failed : outcome.receipt.status = .failure)
    (toEnd : if frame.flags.atomicBatch then
        ∃ skipped closing, rest = skipped ++ [closing] ∧
          (∀ f ∈ skipped, f.flags.atomicBatch = true) ∧ closing.flags.atomicBatch = false
      else rest = [])
    (ran : runFrames fork blockEnv env gasPrice precompiles (frame :: rest) index loop =
      .ok after) :
    ∀ address key, after.state.getVouchStorage address key =
      point.run.state.getVouchStorage address key := by
  apply getVouchStorage_of_eq
  rw [runFrames.eq_2] at ran
  have openedRun : (if frame.flags.atomicBatch ∧ loop.batch.isNone then
      { loop with batch := some ⟨index, loop.run⟩ } else loop) =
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
    Except.mapError, executes, failed, and_true, notAssert, Option.isSome_some, true_and] at ran
  split at ran
  · cases ran
  split at ran
  · cases ran
  split at ran
  · cases ran
  cases batched : frame.flags.atomicBatch
  · simp only [batched, Bool.false_eq_true, ↓reduceIte] at toEnd
    subst rest
    simp only [batched, Bool.not_false, ↓reduceIte] at ran
    split at ran <;> cases ran <;> rfl
  · simp only [batched, ↓reduceIte] at toEnd
    obtain ⟨skipped, closing, rfl, interior, boundary⟩ := toEnd
    simp only [batched, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ran
    split at ran <;>
      rw [runFrames_resume_after_failed_batch (suffix := []) rfl interior boundary] at ran <;>
      cases ran <;> rfl

/-- A failed ASSERT restores the vouches saved at the end of the validation prefix. -/
theorem vouchStorage_runFrames_of_assert_failure {blockEnv : BlockEnvironment fork}
    {env : FrameTxEnv} {gasPrice : Nat} {precompiles : Address → Option Address}
    {index : Nat} {frame : Frame} {rest : List Frame} {loop : FrameLoop}
    {point : FrameCheckpoint} {outcome : FrameOutcome} {after : FrameRun}
    (running : loop.skip = false) (assertion : frame.mode = .assert)
    (saved : loop.prefixEnd = some point)
    (executes : executeFrame fork blockEnv env gasPrice precompiles index frame
      { loop.run with state := { loop.run.state with transientStorage := ∅ } } = .ok outcome)
    (failed : outcome.receipt.status = .failure)
    (ran : runFrames fork blockEnv env gasPrice precompiles (frame :: rest) index loop =
      .ok after) :
    ∀ address key, after.state.getVouchStorage address key =
      point.run.state.getVouchStorage address key := by
  apply getVouchStorage_of_eq
  rw [runFrames_rollback_after_assert_failure running assertion saved executes failed] at ran
  cases ran
  rfl

end Transactions

end EthLib.Execution
