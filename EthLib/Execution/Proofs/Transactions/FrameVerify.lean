module

public import EthLib.Execution.Proofs.Transactions.FrameTransientStorage
public import EthLib.Execution.Proofs.Transactions.FrameValidity
public import EthLib.Execution.Proofs.Transactions.ProofFrame
import EthLib.Execution.Proofs.Transactions.FramePaid

/-!
# The state at a `VERIFY` or `PROOF` frame

The [batch rules][constraints] exclude `VERIFY` and `PROOF` frames from atomic batches.

The [frame loop][behavior] runs each such frame after its prefix and rejects a failure.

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

/-- After the first frame, the loop resumes from the same point for every suffix. -/
private theorem runFrames_next {frame : Frame} {rest : List Frame} {index : Nat}
    {loop : FrameLoop} {run : FrameRun}
    -- The loop finishes.
    (ok : runFrames fork blockEnv env gasPrice precompiles (frame :: rest) index loop = .ok run) :
    -- The next loop state depends only on the first step.
    ∃ next, (∀ more, runFrames fork blockEnv env gasPrice precompiles (frame :: more) index loop =
        runFrames fork blockEnv env gasPrice precompiles more (index + 1) next) ∧
      -- Without the batch flag, even a skipped frame ends the skip.
      (frame.flags.atomicBatch = false → next.skip = false) := by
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
    -- An empty prefix starts with no skip.
    (start : pre = [] → loop.skip = false)
    -- The last frame of a nonempty prefix has no batch flag.
    (last : ∀ front f, pre = front ++ [f] → f.flags.atomicBatch = false) :
    -- The loop resumes without skipping.
    ∃ next : FrameLoop, next.skip = false ∧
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
    have empty : pre = [] → next.skip = false := by
      intro h
      exact boundary (last [] frame (by rw [h]; rfl))
    have tail : ∀ front f, pre = front ++ [f] → f.flags.atomicBatch = false :=
      fun front f eq => last (frame :: front) f (by rw [eq]; rfl)
    obtain ⟨final, skip, hpre, hrest⟩ := ih ok empty tail
    refine ⟨final, skip, (step pre).trans hpre, ?_⟩
    rw [List.length_cons, Nat.add_comm pre.length, ← Nat.add_assoc]
    exact hrest

/-- A `VERIFY` frame that ran and did not fail has a successful receipt. -/
private theorem verify_success {index : Nat} {frame : Frame} {run : FrameRun}
    {outcome : FrameOutcome} (mode : frame.mode = .verify)
    (ran : executeFrame fork blockEnv env gasPrice precompiles index frame run = .ok outcome)
    (ok : outcome.receipt.status ≠ .failure) : outcome.receipt.status = .success := by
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

/-- Every `VERIFY` frame in a processed valid transaction succeeds on the state after its prefix. -/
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
      -- The frame runs at this index after the loop clears transient storage.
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
  obtain ⟨next, skip, prefixRun, suffixRun⟩ := runFrames_split ok (fun _ => rfl) last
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

/-- A proof frame in a processed valid transaction succeeds and pays its whole execution limit. -/
theorem exists_executeFrame_of_proof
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
    -- The frame supplies a proof.
    (mode : frame.mode = .proof) :
    -- The prefix fixes the state at the proof frame.
    ∃ before outcome, runFrames fork blockEnv env fees.gasPrice precompiles pre 0
        (.start env.tx state) = .ok before ∧
      -- The loop runs the frame with transient storage cleared.
      executeFrame fork blockEnv env fees.gasPrice precompiles pre.length frame
        before.clearTransient = .ok outcome ∧
      -- The claim holds.
      outcome.receipt.status = .success ∧
      -- The frame pays its full limit even when the verifier costs less.
      outcome.receipt.gasUsed.execution = frame.limits.execution.toNat := by
  obtain ⟨leading, rules⟩ := validateFrameTransaction_proofFrames valid
  rw [frames] at leading rules
  have flag := (rules frame (by simp) mode).2.2.1
  -- Every earlier frame is itself a proof frame without the batch flag.
  have last : ∀ front f, pre = front ++ [f] → f.flags.atomicBatch = false := by
    intro front f h
    rw [h, List.append_assoc, List.singleton_append] at leading rules
    have prev := leading (front.length + 1) front.length (by simp) (by omega)
    simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem_cons_zero, List.getElem_append_right (Nat.le_add_right _ 1),
      Nat.add_sub_cancel_left, List.getElem_cons_succ] at prev
    rw [(rules f (by simp) (prev mode)).2.2.1]
    rfl
  obtain ⟨run, ok, -⟩ := processFrameTransaction_eq_ok processed
  rw [frames] at ok
  obtain ⟨next, skip, prefixRun, suffixRun⟩ := runFrames_split ok (fun _ => rfl) last
  rw [Nat.zero_add, runFrames] at suffixRun
  have unbatched : frame.flags.atomicBatch = false := by rw [flag]; rfl
  simp only [unbatched, false_and, ↓reduceIte, skip, Bool.false_eq_true, mode, reduceCtorEq,
    true_and] at suffixRun
  obtain ⟨outcome, executed, tail⟩ := bind_ok_iff.mp suffixRun
  have ran := mapError_ok_iff.mp executed
  refine ⟨next.run, outcome, prefixRun, ran, ?_⟩
  -- A failed claim would have stopped the loop.
  have success : outcome.receipt.status ≠ .failure := by
    intro failed
    rw [ite_eq_left failed] at tail
    cases tail
  rw [executeFrame_of_proof mode] at ran
  generalize proveClaim _ _ _ _ _ _ _ _ = result at ran
  cases result with
  | error _ => cases ran
  | ok pair =>
    obtain ⟨holds, state⟩ := pair
    cases holds <;> cases ran
    · exact absurd rfl success
    · exact ⟨rfl, rfl⟩

end EthLib.Execution.Transactions
