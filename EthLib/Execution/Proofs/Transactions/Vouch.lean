-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
module

public import EthLib.Execution.Proofs.Evm.Instructions.TransientStorage
public import EthLib.Execution.Proofs.Transactions.FrameBatch
public import EthLib.Execution.Proofs.Transactions.FrameSteps

/-!
# Proofs for native vouches and rollback

[EIP-8141][vouch] lets the sender set or clear one vouch after proving its current key.

[EIP-8565][eip8565] restores the vouch storage when a frame fails or an atomic batch is unrolled.

[vouch]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#vouch-operation
[eip8565]: https://github.com/ethereum/EIPs/blob/70b153fe0fa9a472de8debaaa8e1b0cf83fc1c12/EIPS/eip-8565.md#vouch-storage
-/

@[expose] public section

namespace EthLib.Execution

open EthLib.Base
open State

variable {fork : Fork}

namespace Transactions

open Evm FrameTransactions

open Evm.GasCosts

section Native

variable {blockEnv : BlockEnvironment fork} {env : FrameTxEnv} {gasPrice : Nat}
    {precompiles : Address → Option Address} {index : Nat} {frame : Frame}
    {run : FrameRun} {outcome : FrameOutcome}

/-- After the entry checks, a vouch frame runs the native operation at the sender. -/
theorem executeFrame_eq_of_vouch
    -- The sender selects vouch in a frame to itself.
    (selected : runsDefaultOperation fork run.state env frame (env.tx.resolveTarget frame)
      precompiles VOUCH_SELECTOR = true)
    -- There is enough gas to enter.
    (paid : accountAccessCost fork (env.tx.sender ∉ frameWarm fork blockEnv run) ≤
      frame.limits.execution.toNat)
    -- The sender can cover the transfer to itself.
    (balance : frame.value.toNat ≤ (run.state.getAccount env.tx.sender).balance.toNat) :
    -- Resolve the sender and the addresses already warm at entry.
    let sender := env.tx.sender
    let warm := frameWarm fork blockEnv run
    -- The sender has paid the account access and the frame has recorded the read.
    executeFrame fork blockEnv env gasPrice precompiles index frame run =
      .ok (executeVouch fork env frame
        { run with state := run.state.recordAccountRead sender } sender
        (accountAccessCost fork (sender ∉ warm)) (warm.insert sender)) := by
  have guards := selected
  simp only [runsDefaultOperation, Bool.and_eq_true, beq_iff_eq, and_assoc] at guards
  have ht : env.tx.resolveTarget frame = env.tx.sender := guards.2.2.1
  have mode : frame.mode = .sender := guards.2.1
  rw [ht] at selected
  have active : runsDefaultOperation fork (run.state.recordAccountRead env.tx.sender)
      env frame env.tx.sender precompiles VOUCH_SELECTOR = true := selected
  unfold executeFrame
  simp only [mode, ht, reduceCtorEq, ↓reduceIte, Nat.not_lt.mpr paid, false_and, frameOrigin,
    TransactionState.recordAccountRead_recordAccountRead, ite_self,
    TransactionState.getAccount_recordAccountRead, Nat.not_lt.mpr balance, and_false, active,
    pure, Except.pure]

/-- A successful native vouch charges the reads and the write and changes only one vouch. -/
theorem executeFrame_vouch_success
    -- The sender selects vouch in a frame to itself.
    (selected : runsDefaultOperation fork run.state env frame (env.tx.resolveTarget frame)
      precompiles VOUCH_SELECTOR = true)
    -- The frame has enough execution gas to pay for entry.
    (paid : accountAccessCost fork (env.tx.sender ∉ frameWarm fork blockEnv run) ≤
      frame.limits.execution.toNat)
    -- The sender has enough balance for the transfer to itself.
    (balance : frame.value.toNat ≤ (run.state.getAccount env.tx.sender).balance.toNat)
    -- Execution returns an outcome.
    (ran : executeFrame fork blockEnv env gasPrice precompiles index frame run = .ok outcome)
    -- The receipt records success.
    (success : outcome.receipt.status = .success) :
    -- Compute the sender's key check after the entry charge.
    let sender := env.tx.sender
    let budget := frame.limits.execution.toNat
    let warm := frameWarm fork blockEnv run
    let state := run.state.recordAccountRead sender
    let gas := budget - accountAccessCost fork (sender ∉ warm)
    let check := senderKeyCheck fork state env sender gas run.journal.warmKeys
    -- The transaction proves the current key and can pay for the write.
    check.result = some true ∧ OPCODE_VOUCH ≤ check.gasLeft ∧
    -- There are no logs, state gas charges or refunds.
    outcome.receipt = {
      status := .success,
      gasUsed := { execution := budget - (check.gasLeft - OPCODE_VOUCH), state := 0 },
      logs := [] } ∧
    outcome.refund = 0 ∧
    -- The two words after the selector supply the key and the new value.
    ∃ size : frame.data.size = VOUCH_DATA_LENGTH,
      let (key, value) := vouchWords frame.data size
      outcome.run.state.getVouchStorage sender key = value ∧
      -- Every other vouch retains its value.
      (∀ other k, other ≠ sender ∨ k ≠ key →
        outcome.run.state.getVouchStorage other k = run.state.getVouchStorage other k) ∧
      -- Only the entry, reads and vouch change the run.
      outcome.run = { run with
        state := (check.record state sender).setVouchStorage sender key value,
        journal := { run.journal with
          warmAddresses := warm.insert sender,
          warmKeys := check.warmKeys run.journal.warmKeys sender } } := by
  rw [executeFrame_eq_of_vouch selected paid balance] at ran
  unfold executeVouch at ran
  dsimp only at ran ⊢
  split at ran
  · rename_i size
    split at ran
    · rename_i ready
      cases ran
      exact ⟨ready.1, ready.2, rfl, rfl, size,
        TransactionState.getVouchStorage_setVouchStorage_self _ _ _ _,
        fun _ _ h => TransactionState.getVouchStorage_setVouchStorage_of_ne _ _ h, rfl⟩
    · cases ran
      cases success
  · cases ran
    cases success

/-- The native operation and the VOUCH instruction produce the same vouch storage.

They start with the same vouches and succeed at the same account with the same two words. -/
theorem vouchStorage_executeFrame_eq_vouchStep
    -- The sender selects a native vouch.
    (selected : runsDefaultOperation fork run.state env frame (env.tx.resolveTarget frame)
      precompiles VOUCH_SELECTOR = true)
    -- The frame has enough execution gas to pay for entry.
    (paid : accountAccessCost fork (env.tx.sender ∉ frameWarm fork blockEnv run) ≤
      frame.limits.execution.toNat)
    -- The sender has enough balance for the transfer to itself.
    (balance : frame.value.toNat ≤ (run.state.getAccount env.tx.sender).balance.toNat)
    -- Execution returns an outcome.
    (ran : executeFrame fork blockEnv env gasPrice precompiles index frame run = .ok outcome)
    -- The receipt records success.
    (success : outcome.receipt.status = .success)
    -- Compare an execution of the instruction under any gas meter.
    {Meter : Type} [GasMeter Meter] {evm after : Evm fork Meter}
    -- The account executing VOUCH is the sender.
    (account : evm.message.currentTarget = env.tx.sender)
    -- The two stores agree before the write.
    (same : evm.state.vouchStorage = run.state.vouchStorage)
    -- The frame has room for exactly two words after the selector.
    (size : frame.data.size = VOUCH_DATA_LENGTH) {rest : List U256}
    -- The key is on top of the stack, followed by the value.
    (stack : evm.stack.val = U256.fromBeBytes (vouchWords frame.data size).1 ::
      (vouchWords frame.data size).2 :: rest)
    -- The instruction succeeds.
    (stored : vouchStep evm = .ok after) :
    -- They write the same vouches and the native operation leaves transient storage alone.
    outcome.run.state.vouchStorage = after.state.vouchStorage ∧
      outcome.run.state.transientStorage = run.state.transientStorage := by
  obtain ⟨-, -, -, -, _, -, -, written⟩ :=
    executeFrame_vouch_success selected paid balance ran success
  rw [written, vouchStep_state stack stored, account, U256.toBeBytes_fromBeBytes]
  exact ⟨by simp only [TransactionState.setVouchStorage, same]; rfl, rfl⟩

/-- A failed vouch keeps the paid reads and restores the journal.

A wrong length or key reverts. A gas shortfall consumes the frame's execution budget. -/
theorem executeFrame_vouch_failure
    -- The sender selects vouch in a frame to itself.
    (selected : runsDefaultOperation fork run.state env frame (env.tx.resolveTarget frame)
      precompiles VOUCH_SELECTOR = true)
    -- The frame has enough execution gas to pay for entry.
    (paid : accountAccessCost fork (env.tx.sender ∉ frameWarm fork blockEnv run) ≤
      frame.limits.execution.toNat)
    -- The sender has enough balance for the transfer to itself.
    (balance : frame.value.toNat ≤ (run.state.getAccount env.tx.sender).balance.toNat)
    -- Execution returns an outcome.
    (ran : executeFrame fork blockEnv env gasPrice precompiles index frame run = .ok outcome)
    -- The receipt records failure.
    (failed : outcome.receipt.status = .failure) :
    -- Compute the sender's key check after the entry charge.
    let sender := env.tx.sender
    let budget := frame.limits.execution.toNat
    let access := accountAccessCost fork (sender ∉ frameWarm fork blockEnv run)
    let state := run.state.recordAccountRead sender
    let check := senderKeyCheck fork state env sender (budget - access) run.journal.warmKeys
    -- A malformed payload causes no key reads.
    (frame.data.size ≠ VOUCH_DATA_LENGTH ∧
      outcome = { receipt := failedReceipt access, refund := 0, run := { run with state } }) ∨
    -- Otherwise the paid key reads remain, even after an exceptional halt.
    (frame.data.size = VOUCH_DATA_LENGTH ∧
      outcome.run = { run with state := check.record state sender } ∧ outcome.refund = 0 ∧
      -- A wrong key reverts and keeps the gas left after the reads.
      ((check.result = some false ∧ outcome.receipt = failedReceipt (budget - check.gasLeft)) ∨
        -- A shortfall at a read or at the write consumes the full budget.
        ((check.result = none ∨ (check.result = some true ∧ check.gasLeft < OPCODE_VOUCH)) ∧
          outcome.receipt = failedReceipt budget))) := by
  rw [executeFrame_eq_of_vouch selected paid balance] at ran
  unfold executeVouch at ran
  dsimp only at ran ⊢
  split at ran
  · rename_i size
    generalize senderKeyCheck fork _ env _ _ _ = check at ran ⊢
    split at ran
    · cases ran
      cases failed
    · rename_i denied
      cases ran
      refine .inr ⟨size, rfl, rfl, ?_⟩
      cases hc : check.result with
      | none => exact .inr ⟨.inl rfl, rfl⟩
      | some ok =>
        cases ok
        · exact .inl ⟨rfl, rfl⟩
        · exact .inr ⟨.inr ⟨rfl, Nat.lt_of_not_ge fun enough => denied ⟨hc, enough⟩⟩, rfl⟩
  · rename_i size
    cases ran
    exact .inl ⟨size, rfl⟩

end Native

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
  by_cases short : frame.limits.execution.toNat <
      accountAccessCost fork (target ∉ frameWarm fork blockEnv run)
  · rw [ite_eq_left short] at ran
    cases ran
    rfl
  rw [ite_eq_right short] at ran
  split at ran
  · split at ran <;> cases ran <;> first | rfl | cases failed
  split at ran
  · cases ran
    exact unchanged
  -- Neither a malformed vouch nor a failed charge or key check changes any vouch.
  split at ran
  · unfold Transactions.executeVouch at ran
    dsimp only at ran
    split at ran
    · split at ran <;> cases ran <;> first | exact unchanged | cases failed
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
