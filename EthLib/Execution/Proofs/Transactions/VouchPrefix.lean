-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
module

public import EthLib.Execution.Proofs.Transactions.FrameTransientStorage
public import EthLib.Execution.Proofs.Transactions.FrameVouches

/-!
# Surviving vouches along a prefix of the frame loop

An [atomic batch][batch] saves the writes visible at its first frame.

[batch]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#behavior
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base Evm FrameTransactions State

variable {fork : Fork} {block : BlockEnvironment fork} {env : FrameTxEnv}
  {price : Nat} {pc : Address → Option Address} {initial : TransactionState}
  {fs : List Frame} {loop : FrameLoop} {live saved : List VouchWrite}

namespace VouchPrefix

/-- The batch that covers the next frame, including its closing frame. -/
def checkpoint (loop : FrameLoop) (i : Nat) (f : Frame) : Option FrameCheckpoint :=
  if f.flags.atomicBatch ∧ loop.batch.isNone then some { first := i, run := loop.run }
  else loop.batch

/-- Skipping adds one receipt and closes the batch at its boundary. -/
def skipFrame (loop : FrameLoop) (i : Nat) (f : Frame) : FrameLoop :=
  let run := { loop.run with receipts := loop.run.receipts ++ [skippedReceipt] }
  if f.flags.atomicBatch then { loop with run, batch := checkpoint loop i f }
  else { run, batch := none, skip := false }

/-- The continuation of the frame loop after recording the outcome. -/
def continueFrame (loop : FrameLoop) (i : Nat) (f : Frame) (out : FrameOutcome) : FrameLoop :=
  let r := out.run
  let run := { r with
    receipts := applyRefunds r.receipts r.st.refunds ++ [out.receipt]
    st := { r.st with refunds := ∅ }
    journal := { r.journal with refund := r.journal.refund + out.refund } }
  let batch := checkpoint loop i f
  let next := { loop with run, batch }
  match batch with
  | none => next
  | some point =>
    if out.receipt.status = .failure then
      if !f.flags.atomicBatch then { next with run := run.rollback point, batch := none }
      else { next with run := run.rollback point, skip := true }
    else if !f.flags.atomicBatch then { next with batch := none } else next

/-- The first frame of a new batch takes its checkpoint before it executes. -/
def save (loop : FrameLoop) (live saved : List VouchWrite) : List VouchWrite :=
  if loop.batch.isNone then live else saved

/-- Only failure in a batch can undo writes of earlier frames. -/
def update (loop : FrameLoop) (i : Nat) (f : Frame) (out : FrameOutcome)
    (live saved writes : List VouchWrite) : List VouchWrite :=
  if (checkpoint loop i f).isSome ∧ out.receipt.status = .failure then save loop live saved
  else writes ++ live

end VouchPrefix

open VouchPrefix

/-- A prefix of the actual frame loop, with its live writes and those saved by the open batch. -/
inductive VouchPrefix (block : BlockEnvironment fork) (env : FrameTxEnv) (price : Nat)
    (pc : Address → Option Address) (initial : TransactionState) :
    List Frame → FrameLoop → List VouchWrite → List VouchWrite → Prop where
  | start : VouchPrefix block env price pc initial [] (.start env.tx initial) [] []
  | skip {fs : List Frame} {loop : FrameLoop} {live saved : List VouchWrite} (f : Frame)
      (prior : VouchPrefix block env price pc initial fs loop live saved)
      (skipped : loop.skip = true) :
      VouchPrefix block env price pc initial (fs ++ [f]) (skipFrame loop fs.length f)
        live (save loop live saved)
  | step {fs : List Frame} {loop : FrameLoop} {live saved : List VouchWrite}
      {f : Frame} {out : FrameOutcome} {writes : List VouchWrite}
      (prior : VouchPrefix block env price pc initial fs loop live saved)
      (active : loop.skip = false)
      (allowed : ¬(f.mode = .sender ∧ !loop.run.st.senderApproved))
      (ran : executeFrame fork block env price pc fs.length f loop.run.clearTransient = .ok out)
      (claim : ¬(f.mode = .proof ∧ out.receipt.status = .failure))
      (verify : ¬(f.mode = .verify ∧ out.receipt.status = .failure))
      (history : FrameVouches
        (vouchSource block env price pc fs.length f loop.run.clearTransient) out writes) :
      VouchPrefix block env price pc initial (fs ++ [f]) (continueFrame loop fs.length f out)
        (update loop fs.length f out live saved writes) (save loop live saved)

/-- Running any suffix after the prefix gives exactly the result of running both together. -/
theorem VouchPrefix.runFrames_append
    (path : VouchPrefix block env price pc initial fs loop live saved) (rest : List Frame) :
    runFrames fork block env price pc (fs ++ rest) 0 (.start env.tx initial) =
      runFrames fork block env price pc rest fs.length loop := by
  induction path generalizing rest with
  | start => rfl
  | @skip fs loop live saved f _ skipped ih =>
    rw [List.append_assoc, ih, List.singleton_append, runFrames.eq_2]
    cases flag : f.flags.atomicBatch <;> cases batch : loop.batch <;>
      simp [flag, batch, skipped, skipFrame, checkpoint]
  | @step fs loop live saved f out writes _ active allowed ran claim verify history ih =>
    rw [List.append_assoc, ih, List.singleton_append, runFrames.eq_2]
    -- The loop clears transient storage before execution and applies the refunds on return.
    unfold FrameRun.clearTransient at ran
    cases flag : f.flags.atomicBatch <;> cases batch : loop.batch <;>
      simp only [flag, batch, active, allowed, claim, verify, ran, bind, Except.bind,
        Except.mapError, Bool.false_eq_true, Bool.not_false, Bool.not_true, and_true,
        and_false, Option.isNone_some, Option.isNone_none, Option.isSome_some,
        ↓reduceIte, List.length_append, List.length_singleton, continueFrame, checkpoint]

private theorem extend {f : Frame} {rest : List Frame} {final : FrameRun}
    (path : VouchPrefix block env price pc initial fs loop live saved)
    (ran : runFrames fork block env price pc (f :: rest) fs.length loop = .ok final) :
    ∃ next ws checkpoint,
      VouchPrefix block env price pc initial (fs ++ [f]) next ws checkpoint := by
  cases active : loop.skip
  case true => exact ⟨_, _, _, .skip f path active⟩
  rw [runFrames.eq_2] at ran
  -- Opening a batch leaves the run and the skip bit unchanged.
  have opened : (if f.flags.atomicBatch ∧ loop.batch.isNone then
      { loop with batch := some { first := fs.length, run := loop.run } } else loop) =
      { loop with batch := checkpoint loop fs.length f } := by
    unfold checkpoint
    split <;> rfl
  dsimp only at ran
  rw [opened] at ran
  simp only [active, Bool.false_eq_true, ↓reduceIte] at ran
  rcases frameResult_cases ran with ⟨-, ran⟩ | ⟨allowed, ran⟩
  · cases ran
  obtain ⟨out, executed, ran⟩ := bind_ok_iff.mp ran
  have exec := mapError_ok_iff.mp executed
  rcases frameResult_cases ran with ⟨-, ran⟩ | ⟨claim, ran⟩
  · cases ran
  rcases frameResult_cases ran with ⟨-, ran⟩ | ⟨verify, -⟩
  · cases ran
  obtain ⟨_, history⟩ := exists_frameVouches exec
  exact ⟨_, _, _, .step path active allowed exec claim verify history⟩

/-- Every prefix of a frame loop that returns a result admits a record of its writes. -/
theorem exists_vouchPrefix {rest : List Frame} {final : FrameRun}
    (ran : runFrames fork block env price pc (fs ++ rest) 0 (.start env.tx initial) = .ok final) :
    ∃ loop live saved, VouchPrefix block env price pc initial fs loop live saved := by
  rw [← List.reverse_reverse fs] at ran ⊢
  generalize fs.reverse = rev at ran ⊢
  induction rev generalizing rest with
  | nil => exact ⟨_, _, _, .start⟩
  | cons f rev ih =>
    rw [List.reverse_cons] at ran ⊢
    rw [List.append_assoc, List.singleton_append] at ran
    obtain ⟨_, _, _, path⟩ := ih ran
    rw [path.runFrames_append] at ran
    exact extend path ran

private def Agrees (a : Address) (k : Bytes32) (entry : U256)
    (loop : FrameLoop) (live saved : List VouchWrite) : Prop :=
  loop.run.state.getVouchStorage a k = latestVouch a k entry live ∧
    ∀ point, loop.batch = some point →
      point.run.state.getVouchStorage a k = latestVouch a k entry saved

private theorem Agrees.checkpoint_eq {a : Address} {k : Bytes32} {v : U256}
    (ok : Agrees a k v loop live saved) (i : Nat) (f : Frame)
    {point : FrameCheckpoint} (atPoint : checkpoint loop i f = some point) :
    point.run.state.getVouchStorage a k = latestVouch a k v (save loop live saved) := by
  unfold checkpoint at atPoint
  cases batch : loop.batch <;> simp only [batch, Option.isNone_none, Option.isNone_some,
    and_true, Bool.false_eq_true, and_false, ↓reduceIte] at atPoint
  · split at atPoint <;> cases atPoint
    simpa [save, batch] using ok.1
  · cases atPoint
    simpa [save, batch] using ok.2 _ batch

private theorem agrees (path : VouchPrefix block env price pc initial fs loop live saved)
    (a : Address) (k : Bytes32) :
    Agrees a k (initial.getVouchStorage a k) loop live saved := by
  induction path with
  | start => exact ⟨rfl, fun _ h => nomatch h⟩
  | @skip fs loop live saved f _ _ ih =>
    unfold skipFrame
    dsimp only
    split
    · exact ⟨ih.1, fun _ h => ih.checkpoint_eq fs.length f h⟩
    · exact ⟨ih.1, fun _ h => nomatch h⟩
  | @step fs loop live saved f out writes _ _ _ ran _ _ history ih =>
    have newWord : out.run.state.getVouchStorage a k =
        latestVouch a k (initial.getVouchStorage a k) (writes ++ live) := by
      rw [latestVouch_append, ← ih.1]
      exact history.getVouchStorage ran a k
    unfold continueFrame update
    dsimp only
    cases hp : checkpoint loop fs.length f with
    | none => exact ⟨newWord, fun _ h => nomatch h⟩
    | some point =>
      have oldWord := ih.checkpoint_eq fs.length f hp
      -- On failure the state and the list of writes both return to the open checkpoint.
      by_cases failed : out.receipt.status = .failure <;>
        simp only [Option.isSome_some, true_and, failed, ↓reduceIte] <;> split
      · exact ⟨oldWord, fun _ h => nomatch h⟩
      · exact ⟨oldWord, fun _ h => Option.some.inj h ▸ oldWord⟩
      · exact ⟨newWord, fun _ h => nomatch h⟩
      · exact ⟨newWord, fun _ h => Option.some.inj h ▸ oldWord⟩

/-- The prefix leaves the most recent surviving write to each slot, or its initial value. -/
theorem VouchPrefix.getVouchStorage
    (path : VouchPrefix block env price pc initial fs loop live saved) (a : Address) (k : Bytes32) :
    loop.run.state.getVouchStorage a k = latestVouch a k (initial.getVouchStorage a k) live :=
  (agrees path a k).1

end EthLib.Execution.Transactions
