-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
module

public import EthLib.Base.Proofs.ExceptRel
public import EthLib.Execution.Proofs.State.Tracker
public import EthLib.Execution.Proofs.Transactions.DeleteMarked
public import EthLib.Execution.Transactions.FrameProcess

/-!
# Proofs: a frame transaction and the transient storage it starts with

[EIP-8141, Cross-frame interactions][eip8141] discards transient storage between frames.

Two starting loop or transaction states that differ only in it give the same error or result.

The results are compared with their transient storage cleared.

That storage holds the writes of the last frame, or of the checkpoint that a rollback restores.

On success the payer, the receipts, the gas settlement and the logs are equal.

[eip8141]: https://github.com/ethereum/EIPs/blob/4ac9c0fd0002975c199cfdecc49f9c025d036bd6/EIPS/eip-8141.md#cross-frame-interactions
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Blocks EthLib.Execution.Evm EthLib.Execution.FrameTransactions
open EthLib.Execution.State

/-- The run with the transient storage of its state cleared. -/
def FrameRun.clearTransient (run : FrameRun) : FrameRun :=
  { run with state := { run.state with transientStorage := ∅ } }

/-- The next frame keeps all earlier vouches under [EIP-8565][eip8565].

[eip8565]: https://github.com/ethereum/EIPs/blob/b178fd67360d5bb959d84e14b53813dd93d3db71/EIPS/eip-8565.md#vouch-storage
-/
theorem FrameRun.vouchStorage_clearTransient (run : FrameRun) :
    ∀ address key, run.clearTransient.state.getVouchStorage address key =
      run.state.getVouchStorage address key := fun _ _ => rfl

/-- A failed atomic batch or assertion restores exactly the vouches at the checkpoint. -/
theorem FrameRun.vouchStorage_rollback (run : FrameRun) (point : FrameCheckpoint) :
    ∀ address key, (run.rollback point).state.getVouchStorage address key =
      point.run.state.getVouchStorage address key :=
  TransactionState.getVouchStorage_restoreTxState run.state point.run.state

/-- The loop state with the transient storage of its run and of its checkpoints cleared. -/
def FrameLoop.clearTransient (loop : FrameLoop) : FrameLoop :=
  { loop with
    run := loop.run.clearTransient
    batch := loop.batch.map fun point => { point with run := point.run.clearTransient }
    prefixEnd := loop.prefixEnd.map fun point => { point with run := point.run.clearTransient } }

/-! ## Results that agree once cleared -/

section ExceptRel

variable {ε α γ : Type} {f : α → γ}

/-- A result is related to itself by equality. -/
private theorem exceptRel_eq_refl (x : Except ε α) : ExceptRel Eq x x := by
  cases x <;> rfl

/-- Two results with equal images are related by the equality of images. -/
private theorem exceptRel_of_map_eq {x y : Except ε α} (h : f <$> x = f <$> y) :
    ExceptRel (fun a b => f a = f b) x y := by
  cases x <;> cases y <;> simp_all [ExceptRel, Functor.map, Except.map]

/-- Two results related by the equality of images have equal images. -/
private theorem map_eq_of_exceptRel {x y : Except ε α}
    (h : ExceptRel (fun a b => f a = f b) x y) : x.map f = y.map f := by
  cases x <;> cases y <;> simp_all [ExceptRel, Except.map]

/-- Two runs that start by failing with the same error are related. -/
private theorem exceptRel_throw_bind {β δ : Type} {r : β → δ → Prop} (e : ε)
    (k : α → Except ε β) (k' : α → Except ε δ) :
    ExceptRel r (throw e >>= k) (throw e >>= k') :=
  (rfl : e = e)

/-- Two runs that fail with the same error are related. -/
private theorem exceptRel_throw {β δ : Type} {r : β → δ → Prop} (e : ε) :
    ExceptRel r (throw e : Except ε β) (throw e) :=
  (rfl : e = e)

end ExceptRel

/-! ## The loop -/

/-- A frame with the atomic batch flag may open a batch, alike in two loops equal once cleared. -/
private theorem clearTransient_openBatch {loop loop' : FrameLoop}
    (same : loop.clearTransient = loop'.clearTransient) (index : Nat) (frame : Frame) :
    (if frame.flags.atomicBatch = true ∧ loop.batch.isNone = true then
        { loop with batch := some ⟨index, loop.run⟩ } else loop).clearTransient =
      (if frame.flags.atomicBatch = true ∧ loop'.batch.isNone = true then
        { loop' with batch := some ⟨index, loop'.run⟩ } else loop').clearTransient := by
  obtain ⟨run, batch, skip, prefixEnd⟩ := loop
  obtain ⟨run', batch', skip', prefixEnd'⟩ := loop'
  simp only [FrameLoop.clearTransient, FrameLoop.mk.injEq] at same
  obtain ⟨hrun, hbatch, rfl, hprefix⟩ := same
  have hnone : batch.isNone = batch'.isNone := by
    rw [← Option.isNone_map, hbatch, Option.isNone_map]
  dsimp only
  rw [hnone]
  split
  · simp [FrameLoop.clearTransient, hrun, hprefix]
  · simp [FrameLoop.clearTransient, hrun, hbatch, hprefix]

/-- A skipped frame keeps two loops equal once cleared. -/
private theorem clearTransient_skip {loop loop' : FrameLoop}
    (same : loop.clearTransient = loop'.clearTransient) (batched : Bool) :
    (if batched = true then
        { loop with run := { loop.run with receipts := loop.run.receipts ++ [skippedReceipt] } }
      else { loop with
        run := { loop.run with receipts := loop.run.receipts ++ [skippedReceipt] }
        batch := none
        skip := false }).clearTransient =
      (if batched = true then
        { loop' with run := { loop'.run with receipts := loop'.run.receipts ++ [skippedReceipt] } }
      else { loop' with
        run := { loop'.run with receipts := loop'.run.receipts ++ [skippedReceipt] }
        batch := none
        skip := false }).clearTransient := by
  obtain ⟨⟨state, st, receipts, journal⟩, batch, skip, prefixEnd⟩ := loop
  obtain ⟨⟨state', st', receipts', journal'⟩, batch', skip', prefixEnd'⟩ := loop'
  simp only [FrameLoop.clearTransient, FrameRun.clearTransient, FrameLoop.mk.injEq,
    FrameRun.mk.injEq] at same
  obtain ⟨⟨hstate, rfl, rfl, rfl⟩, hbatch, rfl, hprefix⟩ := same
  cases batched <;> simp [FrameLoop.clearTransient, FrameRun.clearTransient, hstate, hbatch,
    hprefix]

/-- A rollback to two checkpoints equal once cleared gives runs equal once cleared. -/
private theorem clearTransient_rollback (run : FrameRun) {point point' : FrameCheckpoint}
    (same : ({ point with run := point.run.clearTransient } : FrameCheckpoint) =
      { point' with run := point'.run.clearTransient }) :
    (run.rollback point).clearTransient = (run.rollback point').clearTransient := by
  obtain ⟨first, ⟨state, st, receipts, journal⟩⟩ := point
  obtain ⟨first', ⟨state', st', receipts', journal'⟩⟩ := point'
  simp only [FrameRun.clearTransient, FrameCheckpoint.mk.injEq, FrameRun.mk.injEq] at same
  obtain ⟨rfl, hstate, rfl, rfl, rfl⟩ := same
  simp only [FrameRun.rollback, FrameRun.clearTransient, FrameRun.mk.injEq, and_true]
  -- A rollback takes the transient storage of the checkpoint, which the clearing drops.
  exact congrArg run.state.restoreTxState hstate

/-- A failed `ASSERT` frame gives runs equal once cleared, from two loops equal once cleared. -/
private theorem clearTransient_assert {loop loop' : FrameLoop}
    (same : loop.clearTransient = loop'.clearTransient) (run : FrameRun) (rest : List Frame) :
    (let run := match loop.prefixEnd with
        | some point => run.rollback point
        | none => run
      { run with
        receipts := run.receipts ++ rest.map fun _ => skippedReceipt }).clearTransient =
    (let run := match loop'.prefixEnd with
        | some point => run.rollback point
        | none => run
      { run with
        receipts := run.receipts ++ rest.map fun _ => skippedReceipt }).clearTransient := by
  have hprefix := congrArg FrameLoop.prefixEnd same
  -- Both runs roll back to the end of the validation prefix, or neither does.
  have hrun : (match loop.prefixEnd with
      | some point => run.rollback point
      | none => run).clearTransient = (match loop'.prefixEnd with
      | some point => run.rollback point
      | none => run).clearTransient := by
    cases hl : loop.prefixEnd <;> cases hr : loop'.prefixEnd <;>
      simp only [FrameLoop.clearTransient, hl, hr, Option.map_none, Option.map_some,
        reduceCtorEq, Option.some.injEq] at hprefix
    · rfl
    · exact clearTransient_rollback run hprefix
  generalize (match loop.prefixEnd with
      | some point => run.rollback point
      | none => run) = left at hrun ⊢
  generalize (match loop'.prefixEnd with
      | some point => run.rollback point
      | none => run) = right at hrun ⊢
  obtain ⟨state, st, receipts, journal⟩ := left
  obtain ⟨state', st', receipts', journal'⟩ := right
  simp only [FrameRun.clearTransient, FrameRun.mk.injEq] at hrun ⊢
  obtain ⟨hstate, rfl, rfl, rfl⟩ := hrun
  exact ⟨hstate, rfl, rfl, rfl⟩

/-- The end of the validation prefix keeps two loops equal once cleared. -/
private theorem clearTransient_finishPrefix {loop loop' : FrameLoop}
    (same : loop.clearTransient = loop'.clearTransient) (index : Nat) :
    (if loop.prefixEnd.isNone ∧ loop.run.st.payer.isSome then
        { loop with prefixEnd := some ⟨index + 1, loop.run⟩ } else loop).clearTransient =
      (if loop'.prefixEnd.isNone ∧ loop'.run.st.payer.isSome then
        { loop' with prefixEnd := some ⟨index + 1, loop'.run⟩ } else loop').clearTransient := by
  obtain ⟨⟨state, st, receipts, journal⟩, batch, skip, prefixEnd⟩ := loop
  obtain ⟨⟨state', st', receipts', journal'⟩, batch', skip', prefixEnd'⟩ := loop'
  simp only [FrameLoop.clearTransient, FrameRun.clearTransient, FrameLoop.mk.injEq,
    FrameRun.mk.injEq] at same
  obtain ⟨⟨hstate, rfl, rfl, rfl⟩, hbatch, rfl, hprefix⟩ := same
  have hnone : prefixEnd.isNone = prefixEnd'.isNone := by
    rw [← Option.isNone_map, hprefix, Option.isNone_map]
  dsimp only
  rw [hnone]
  split <;> simp [FrameLoop.clearTransient, FrameRun.clearTransient, hstate, hbatch, hprefix]

/-- The loop after a frame keeps two loops equal once cleared. -/
private theorem clearTransient_after {loop loop' : FrameLoop}
    (same : loop.clearTransient = loop'.clearTransient) (run : FrameRun) (index : Nat)
    (failed ends ends' : Prop) [Decidable failed] [Decidable ends] [Decidable ends']
    (hends : ends' ↔ ends) :
    let l1 : FrameLoop := { loop with run }
    let l2 : FrameLoop := match l1.batch with
      | some point =>
        if failed then
          if ends then { l1 with run := run.rollback point, batch := none }
          else { l1 with run := run.rollback point, skip := true }
        else if ends then { l1 with batch := none } else l1
      | none => l1
    let l1' : FrameLoop := { loop' with run }
    let l2' : FrameLoop := match l1'.batch with
      | some point =>
        if failed then
          if ends' then { l1' with run := run.rollback point, batch := none }
          else { l1' with run := run.rollback point, skip := true }
        else if ends' then { l1' with batch := none } else l1'
      | none => l1'
    (if l2.prefixEnd.isNone ∧ l2.run.st.payer.isSome then
        { l2 with prefixEnd := some ⟨index + 1, l2.run⟩ } else l2).clearTransient =
      (if l2'.prefixEnd.isNone ∧ l2'.run.st.payer.isSome then
        { l2' with prefixEnd := some ⟨index + 1, l2'.run⟩ } else l2').clearTransient := by
  intro l1 l2 l1' l2'
  apply clearTransient_finishPrefix
  -- The rollback of a batch, to two checkpoints equal once cleared.
  obtain ⟨run0, batch, skip, prefixEnd⟩ := loop
  obtain ⟨run0', batch', skip', prefixEnd'⟩ := loop'
  simp only [FrameLoop.clearTransient, FrameLoop.mk.injEq] at same
  obtain ⟨-, hbatch, rfl, hprefix⟩ := same
  dsimp only [l2, l1, l2', l1']
  cases hl : batch <;> cases hr : batch' <;>
    simp only [hl, hr, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hbatch
  · simp [FrameLoop.clearTransient, hprefix]
  · rename_i point point'
    have hback := clearTransient_rollback run hbatch
    dsimp only
    by_cases hf : failed
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hf), ite_eq_left_of_eq_true _ _ (eq_true hf)]
      by_cases he : ends
      · rw [ite_eq_left_of_eq_true _ _ (eq_true he),
          ite_eq_left_of_eq_true _ _ (eq_true (hends.mpr he))]
        simp [FrameLoop.clearTransient, hback, hprefix]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false he),
          ite_eq_right_of_eq_false _ _ (eq_false (mt hends.mp he))]
        simp [FrameLoop.clearTransient, hback, hbatch, hprefix]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hf), ite_eq_right_of_eq_false _ _ (eq_false hf)]
      by_cases he : ends
      · rw [ite_eq_left_of_eq_true _ _ (eq_true he),
          ite_eq_left_of_eq_true _ _ (eq_true (hends.mpr he))]
        simp [FrameLoop.clearTransient, hprefix]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false he),
          ite_eq_right_of_eq_false _ _ (eq_false (mt hends.mp he))]
        simp [FrameLoop.clearTransient, hbatch, hprefix]

/-- The frames from any index on run alike on two loops equal once cleared. -/
private theorem runFrames_rel (fork : Fork) (blockEnv : BlockEnvironment fork)
    (env : FrameTxEnv) (gasPrice : Nat) (precompiles : Address → Option Address) :
    ∀ (frames : List Frame) (index : Nat) (loop loop' : FrameLoop),
      loop.clearTransient = loop'.clearTransient →
      ExceptRel (fun run run' : FrameRun => run.clearTransient = run'.clearTransient)
        (runFrames fork blockEnv env gasPrice precompiles frames index loop)
        (runFrames fork blockEnv env gasPrice precompiles frames index loop')
  | [], _, _, _, same => congrArg FrameLoop.run same
  | frame :: rest, index, loop, loop', same => by
    rw [runFrames, runFrames]
    have r1 := clearTransient_openBatch same index frame
    generalize (if frame.flags.atomicBatch = true ∧ loop.batch.isNone = true then
      { loop with batch := some ⟨index, loop.run⟩ } else loop) = loop at r1 ⊢
    generalize (if frame.flags.atomicBatch = true ∧ loop'.batch.isNone = true then
      { loop' with batch := some ⟨index, loop'.run⟩ } else loop') = loop' at r1 ⊢
    clear same
    -- A frame of a failed batch never runs.
    have hskip := congrArg FrameLoop.skip r1
    change loop.skip = loop'.skip at hskip
    by_cases hs : loop.skip = true
    · have hs' : loop'.skip = true := hskip ▸ hs
      rw [ite_eq_left_of_eq_true _ _ (eq_true hs), ite_eq_left_of_eq_true _ _ (eq_true hs')]
      exact runFrames_rel fork blockEnv env gasPrice precompiles rest (index + 1) _ _
        (clearTransient_skip r1 frame.flags.atomicBatch)
    have hs' : ¬loop'.skip = true := hskip ▸ hs
    rw [ite_eq_right_of_eq_false _ _ (eq_false hs), ite_eq_right_of_eq_false _ _ (eq_false hs')]
    -- The frame runs after the transient storage goes, on the same run in both loops.
    have hrun := congrArg FrameLoop.run r1
    change ({ loop.run with state := { loop.run.state with transientStorage := ∅ } } :
        FrameRun) = { loop'.run with state := { loop'.run.state with transientStorage := ∅ } }
      at hrun
    have hsender := congrArg (fun loop : FrameLoop => loop.run.st.senderApproved) r1
    change loop.run.st.senderApproved = loop'.run.st.senderApproved at hsender
    rw [hsender, hrun]
    -- A `SENDER` frame needs the approval of execution, alike in both loops.
    by_cases hsa : frame.mode = FrameMode.sender ∧ (!loop'.run.st.senderApproved) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hsa), ite_eq_left_of_eq_true _ _ (eq_true hsa)]
      exact exceptRel_throw_bind _ _ _
    rw [ite_eq_right_of_eq_false _ _ (eq_false hsa), ite_eq_right_of_eq_false _ _ (eq_false hsa)]
    refine ExceptRel.bind (exceptRel_eq_refl _) fun {outcome outcome'} h _ _ => ?_
    subst h
    dsimp only
    -- A failed proof frame makes both runs invalid.
    by_cases hcf : frame.mode = FrameMode.proof ∧ outcome.receipt.status = FrameStatus.failure
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcf), ite_eq_left_of_eq_true _ _ (eq_true hcf)]
      exact exceptRel_throw_bind _ _ _
    rw [ite_eq_right_of_eq_false _ _ (eq_false hcf), ite_eq_right_of_eq_false _ _ (eq_false hcf)]
    -- A failed `VERIFY` frame makes both runs invalid.
    by_cases hvf : frame.mode = FrameMode.verify ∧ outcome.receipt.status = FrameStatus.failure
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hvf), ite_eq_left_of_eq_true _ _ (eq_true hvf)]
      exact exceptRel_throw_bind _ _ _
    rw [ite_eq_right_of_eq_false _ _ (eq_false hvf), ite_eq_right_of_eq_false _ _ (eq_false hvf)]
    -- A failed `ASSERT` frame rolls both runs back to the end of the validation prefix.
    by_cases haf : frame.mode = FrameMode.assert ∧ outcome.receipt.status = FrameStatus.failure
    · rw [ite_eq_left_of_eq_true _ _ (eq_true haf), ite_eq_left_of_eq_true _ _ (eq_true haf)]
      exact clearTransient_assert r1 _ rest
    rw [ite_eq_right_of_eq_false _ _ (eq_false haf), ite_eq_right_of_eq_false _ _ (eq_false haf)]
    -- Otherwise the batch and the validation prefix go on alike.
    have hsome := congrArg (fun loop : FrameLoop => loop.batch.isSome) r1
    simp only [FrameLoop.clearTransient, Option.isSome_map] at hsome
    exact runFrames_rel fork blockEnv env gasPrice precompiles rest (index + 1) _ _
      (clearTransient_after r1 (run := { outcome.run with
        receipts := applyRefunds outcome.run.receipts outcome.run.st.refunds ++ [outcome.receipt]
        st := { outcome.run.st with refunds := ∅ }
        journal := { outcome.run.journal with
          refund := outcome.run.journal.refund + outcome.refund } }) index
        (outcome.receipt.status = FrameStatus.failure)
        (loop.batch.isSome = true ∧ (!frame.flags.atomicBatch) = true)
        (loop'.batch.isSome = true ∧ (!frame.flags.atomicBatch) = true) (by rw [hsome]))

/-- Two loop states equal once cleared give the same error, or runs equal once cleared. -/
theorem runFrames_clearTransient {fork : Fork} (blockEnv : BlockEnvironment fork)
    (env : FrameTxEnv) (gasPrice : Nat) (precompiles : Address → Option Address)
    (frames : List Frame) (index : Nat) {loop loop' : FrameLoop}
    (same : loop.clearTransient = loop'.clearTransient) :
    (runFrames fork blockEnv env gasPrice precompiles frames index loop).map
        FrameRun.clearTransient =
      (runFrames fork blockEnv env gasPrice precompiles frames index loop').map
        FrameRun.clearTransient :=
  map_eq_of_exceptRel (runFrames_rel fork blockEnv env gasPrice precompiles frames index _ _ same)

/-! ## The transaction -/

/-- States that differ only in transient storage give one error, or results equal once cleared. -/
theorem processFrameTransaction_transient_noninterference {fork : Fork}
    (blockEnv : BlockEnvironment fork) (validation : FrameValidation) (env : FrameTxEnv)
    (fees : FrameFees) (baseFee blobBaseFee : Nat) (precompiles : Address → Option Address)
    (left right : TransactionState)
    (same : { left with transientStorage := ∅ } = { right with transientStorage := ∅ }) :
    (processFrameTransaction fork blockEnv validation env fees baseFee blobBaseFee left
      precompiles).map (fun output =>
        { output with state := { output.state with transientStorage := ∅ } }) =
    (processFrameTransaction fork blockEnv validation env fees baseFee blobBaseFee right
      precompiles).map (fun output =>
        { output with state := { output.state with transientStorage := ∅ } }) := by
  apply map_eq_of_exceptRel
  unfold processFrameTransaction
  -- The frames start from loops equal once cleared.
  refine ExceptRel.bind (runFrames_rel fork blockEnv env fees.gasPrice precompiles _ 0 _ _
    (by
      have h := congrArg (fun state => (FrameLoop.start env.tx state).clearTransient) same
      exact h))
    fun {run run'} hrun _ _ => ?_
  obtain ⟨state, st, receipts, journal⟩ := run
  obtain ⟨state', st', receipts', journal'⟩ := run'
  simp only [FrameRun.clearTransient, FrameRun.mk.injEq] at hrun
  obtain ⟨hstate, rfl, rfl, rfl⟩ := hrun
  -- No payer at the end makes both transactions invalid.
  cases st.payer with
  | none => exact exceptRel_throw _
  | some payer =>
    dsimp only
    let clear := fun tx : TransactionState => { tx with transientStorage := ∅ }
    -- The two fee credits keep the states equal once cleared.
    refine ExceptRel.bind (ExceptRel.mapError _ (exceptRel_of_map_eq (f := clear) ?_))
      fun {paid paid'} hpaid _ _ => ?_
    · unfold TransactionState.createEther
      rw [TransactionState.modifyState_clearTransient,
        TransactionState.modifyState_clearTransient]
      exact congrArg (fun tx => TransactionState.modifyState fork tx payer _) hstate
    refine ExceptRel.bind (ExceptRel.mapError _ (exceptRel_of_map_eq (f := clear) ?_))
      fun {tipped tipped'} htipped _ _ => ?_
    · unfold TransactionState.createEther
      rw [TransactionState.modifyState_clearTransient,
        TransactionState.modifyState_clearTransient]
      exact congrArg (fun tx => TransactionState.modifyState fork tx blockEnv.coinbase _) hpaid
    exact congrArg (fun tx => FrameTxOutput.mk tx payer receipts _ _) htipped

end EthLib.Execution.Transactions

end
