module

public import EthLib.Execution.Proofs.Transactions.FrameTransientStorage
public import EthLib.Execution.Proofs.Transactions.FrameValidity
import EthLib.Execution.Proofs.Transactions.FramePaid

/-!
# The state at a `VERIFY` frame

The [batch rules][constraints] exclude `VERIFY` frames from atomic batches.

The [frame loop][behavior] runs each one after its earlier frames, and rejects a failure.

[constraints]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#constraints
[behavior]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#behavior
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.FrameTransactions
open EthLib.Execution.State

variable {fork : Fork} {blockEnv : BlockEnvironment fork} {env : FrameTxEnv} {gasPrice : Nat}
  {precompiles : Address → Option Address}

/-- A frame fixes the next loop state and closes any batch or skip if its flag is clear. -/
private theorem runFrames_next {frame : Frame} {rest : List Frame} {index : Nat}
    {loop : FrameLoop} {run : FrameRun}
    -- The loop finishes.
    (ok : runFrames fork blockEnv env gasPrice precompiles (frame :: rest) index loop = .ok run) :
    -- The next loop state depends only on the first step.
    ∃ next, (∀ more,
        runFrames fork blockEnv env gasPrice precompiles (frame :: more) index loop =
          runFrames fork blockEnv env gasPrice precompiles more (index + 1) next) ∧
      -- A clear batch flag ends both the batch and any skip.
      (frame.flags.atomicBatch = false → next.skip = false ∧ next.batch = none) := by
  have step := fun more =>
    runFrames.eq_2 fork blockEnv env gasPrice precompiles index loop frame more
  generalize (if frame.flags.atomicBatch = true ∧ loop.batch.isNone = true then
    { loop with batch := some ⟨index, loop.run⟩ } else loop) = opened at step
  by_cases skip : opened.skip = true
  · simp only [skip, ↓reduceIte] at step
    refine ⟨_, step, fun last => ?_⟩
    simp [last]
  simp only [skip, Bool.false_eq_true, ↓reduceIte] at step
  -- A sender frame needs approval before it can continue.
  by_cases denied : frame.mode = .sender ∧ !opened.run.st.senderApproved = true
  · have bad := ((step rest).trans (ite_eq_left denied)).symm.trans ok
    cases bad
  replace step := fun more => (step more).trans (ite_eq_right denied)
  obtain ⟨outcome, executed, -⟩ := bind_ok_iff.mp ((step rest).symm.trans ok)
  replace step := fun more => (step more).trans (by rw [executed])
  -- A proof or verification failure would stop the loop.
  by_cases claim : frame.mode = .proof ∧ outcome.receipt.status = .failure
  · have bad := ((step rest).trans (ite_eq_left claim)).symm.trans ok
    cases bad
  replace step := fun more => (step more).trans (ite_eq_right claim)
  by_cases verify : frame.mode = .verify ∧ outcome.receipt.status = .failure
  · have bad := ((step rest).trans (ite_eq_left verify)).symm.trans ok
    cases bad
  replace step := fun more => (step more).trans (ite_eq_right verify)
  refine ⟨_, step, fun last => ?_⟩
  -- A rollback at the end of a batch leaves no frames to skip.
  cases opened.batch <;> simp [last]
  split <;> simp

/-- The loop reaches the end of any prefix that ends outside a batch or closes one. -/
private theorem runFrames_split {pre rest : List Frame} {index : Nat} {loop : FrameLoop}
    {run : FrameRun}
    -- The whole list runs to completion.
    (ok : runFrames fork blockEnv env gasPrice precompiles (pre ++ rest) index loop = .ok run)
    -- An empty prefix starts with no batch or skip.
    (start : pre = [] → loop.skip = false ∧ loop.batch = none)
    -- The last frame of a nonempty prefix has no batch flag.
    (last : ∀ front f, pre = front ++ [f] → f.flags.atomicBatch = false) :
    -- The loop resumes outside a batch, with no skip.
    ∃ next : FrameLoop, (next.skip = false ∧ next.batch = none) ∧
      -- The prefix leaves exactly the run at that point.
      runFrames fork blockEnv env gasPrice precompiles pre index loop = .ok next.run ∧
      -- The suffix runs from the same point.
      runFrames fork blockEnv env gasPrice precompiles rest (index + pre.length) next =
        .ok run := by
  induction pre generalizing index loop with
  | nil => exact ⟨loop, start rfl, rfl, ok⟩
  | cons frame pre ih =>
    rw [List.cons_append] at ok
    obtain ⟨next, step, boundary⟩ := runFrames_next ok
    rw [step] at ok
    have empty : pre = [] → next.skip = false ∧ next.batch = none := by
      intro h
      exact boundary (last [] frame (by rw [h]; rfl))
    have tail : ∀ front f, pre = front ++ [f] → f.flags.atomicBatch = false :=
      fun front f eq => last (frame :: front) f (by rw [eq]; rfl)
    obtain ⟨final, skip, hpre, hrest⟩ := ih ok empty tail
    refine ⟨final, skip, (step pre).trans hpre, ?_⟩
    rw [List.length_cons, Nat.add_comm pre.length, ← Nat.add_assoc]
    exact hrest

/-- A successful final receipt outside a batch identifies the state that goes to settlement. -/
theorem runFrames_last_success {pre : List Frame} {frame : Frame} {state : TransactionState}
    {run : FrameRun}
    -- The frames run to completion.
    (ran : runFrames fork blockEnv env gasPrice precompiles (pre ++ [frame]) 0
      (.start env.tx state) = .ok run)
    -- The preceding frame, if any, closes any batch.
    (boundary : ∀ front f, pre = front ++ [f] → f.flags.atomicBatch = false)
    -- The last frame has no batch flag.
    (single : frame.flags.atomicBatch = false)
    -- Its receipt records success.
    (success : run.receipts.getLast?.map (·.status) = some .success) :
    -- Running the prefix recovers the state before the last frame.
    ∃ entry outcome, runFrames fork blockEnv env gasPrice precompiles pre 0
        (.start env.tx state) = .ok entry ∧
      -- The last frame executes with transient storage cleared.
      executeFrame fork blockEnv env gasPrice precompiles pre.length frame entry.clearTransient =
        .ok outcome ∧
      -- The execution succeeds.
      outcome.receipt.status = .success ∧
      -- The loop keeps its writes.
      run.state = outcome.run.state := by
  obtain ⟨next, ⟨ready, closed⟩, prior, last⟩ :=
    runFrames_split ran (fun _ => ⟨rfl, rfl⟩) boundary
  rw [Nat.zero_add, runFrames] at last
  simp only [single, ready, Bool.false_eq_true, false_and, ↓reduceIte] at last
  split at last
  · cases last
  obtain ⟨outcome, step, rest⟩ := bind_ok_iff.mp last
  refine ⟨next.run, outcome, prior, mapError_ok_iff.mp step, ?_⟩
  split at rest
  · cases rest
  split at rest
  · cases rest
  -- No checkpoint can replace the state of the last frame.
  rw [closed] at rest
  cases rest
  exact ⟨by simpa using success, rfl⟩

/-- A `VERIFY` frame that ran and did not fail has a successful receipt. -/
private theorem verify_success {index : Nat} {frame : Frame} {run : FrameRun}
    {outcome : FrameOutcome}
    -- The frame requests verification.
    (mode : frame.mode = .verify)
    -- The frame ran to an outcome.
    (ran : executeFrame fork blockEnv env gasPrice precompiles index frame run = .ok outcome)
    -- The outcome is not a failure.
    (ok : outcome.receipt.status ≠ .failure) :
    -- The receipt records success.
    outcome.receipt.status = .success := by
  -- The sender operations cannot run in a verification frame.
  have ne : (FrameMode.verify == FrameMode.sender) = false := rfl
  unfold executeFrame at ran
  simp only [mode, reduceCtorEq, ↓reduceIte, true_and, runsDefaultOperation,
    runsKeyedSetDelegate, runsSetDelegate, ne, Bool.and_false, Bool.false_and,
    Bool.false_eq_true] at ran
  generalize (if frame.value ≠ 0 then
    (run.state.recordAccountRead (env.tx.resolveTarget frame)).recordAccountRead
      (frameOrigin env frame)
    else run.state.recordAccountRead (env.tx.resolveTarget frame)) = state at ran
  -- Both the native path and the EVM call return either success or failure.
  split at ran
  · cases ran
    exact absurd rfl ok
  split at ran
  · split at ran <;> cases ran <;> first | rfl | exact absurd rfl ok
  split at ran
  · cases ran
    exact absurd rfl ok
  split at ran
  · split at ran <;> cases ran
    exact absurd rfl ok
  · obtain ⟨⟨evm, _⟩, -, ran⟩ := bind_ok_iff.mp ran
    split at ran <;> cases ran <;> first | rfl | exact absurd rfl ok

/-- Every `VERIFY` frame of a valid processed transaction succeeds after its earlier frames. -/
theorem exists_executeFrame_of_verify
    -- The transaction, the fees and the position of the frame.
    {fees : FrameFees} {baseFee blobBaseFee : Nat} {state : TransactionState}
    {out : FrameTxOutput} {v : FrameValidation} {pre rest : List Frame} {frame : Frame}
    -- The transaction passes the static checks.
    (valid : validateFrameTransaction fork env.tx = .ok v)
    -- The transaction runs through settlement.
    (processed : processFrameTransaction fork blockEnv v env fees baseFee blobBaseFee state
      precompiles = .ok out)
    -- This frame follows the given prefix.
    (frames : env.tx.frames = pre ++ frame :: rest)
    -- The frame requests verification.
    (mode : frame.mode = .verify) :
    -- Running the prefix recovers the state before verification.
    ∃ before outcome, runFrames fork blockEnv env fees.gasPrice precompiles pre 0
        (.start env.tx state) = .ok before ∧
      -- The frame runs at the index after its earlier frames, with transient storage cleared.
      executeFrame fork blockEnv env fees.gasPrice precompiles pre.length frame
        before.clearTransient = .ok outcome ∧
      -- The frame succeeds.
      outcome.receipt.status = .success := by
  have rules := validateFrameTransaction_batchesAndApprovals valid
  rw [frames] at rules
  -- The frame just before a verification frame cannot carry the batch flag.
  have last : ∀ front f, pre = front ++ [f] → f.flags.atomicBatch = false := by
    intro front f h
    rw [h, List.append_assoc, List.singleton_append] at rules
    have batch := (rules front.length (by simp)).1
    simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem_cons_zero, List.getElem_append_right (Nat.le_add_right _ 1),
      Nat.add_sub_cancel_left, List.getElem_cons_succ, mode] at batch
    rw [← Bool.not_eq_true]
    intro batched
    obtain ⟨_, -, bad⟩ := batch batched
    exact bad rfl
  obtain ⟨run, ok, -⟩ := processFrameTransaction_eq_ok processed
  rw [frames] at ok
  obtain ⟨next, ⟨skip, -⟩, prefixRun, suffixRun⟩ :=
    runFrames_split ok (fun _ => ⟨rfl, rfl⟩) last
  rw [Nat.zero_add, runFrames] at suffixRun
  -- The frame itself cannot open a batch.
  have unbatched := (rules pre.length (by simp)).1
  simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero,
    mode] at unbatched
  have flag : frame.flags.atomicBatch ≠ true := by
    intro batched
    obtain ⟨_, bad, -⟩ := unbatched batched
    exact bad rfl
  simp only [flag, false_and, ↓reduceIte, skip, Bool.false_eq_true, mode, reduceCtorEq,
    true_and] at suffixRun
  obtain ⟨outcome, executed, tail⟩ := bind_ok_iff.mp suffixRun
  have ran := mapError_ok_iff.mp executed
  refine ⟨next.run, outcome, prefixRun, ran, verify_success mode ran ?_⟩
  intro failed
  rw [ite_eq_left failed] at tail
  cases tail

end EthLib.Execution.Transactions
