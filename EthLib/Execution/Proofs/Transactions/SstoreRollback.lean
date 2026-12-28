module

public import EthLib.Execution.Proofs.Evm.Call.Marks
public import EthLib.Execution.Proofs.Evm.Call.MeterRules
public import EthLib.Execution.Proofs.Evm.Instructions.Storage
public import EthLib.Execution.Proofs.Evm.Logic.Callee
public import EthLib.Execution.Proofs.Evm.Op
public import EthLib.Execution.Proofs.State.Tracker
public import EthLib.Execution.Proofs.Transactions.Unfold

/-!
# Proofs: exact SSTORE gas failure and first-frame rollback from Glamsterdam

From Glamsterdam, an `SSTORE` step under `StateGasMeter` halts out of gas under an exact test.

That test checks the call stipend, the execution price, and the combined execution and state cost.

When a first-frame message call halts there or later reverts, `processMessageCall` restores writes.
-/

@[expose] public section

namespace EthLib.Execution.Transactions

set_option autoImplicit false

open Base Execution.State Execution.Evm Execution.Evm.Logic Execution.Evm.GasCosts

/-- A state gas refill costs at most the call stipend even for a cold key and takes no state gas. -/
private theorem sstoreCost_le_stipend_of_refill {f : Fork} (hf : .glamsterdam ≤ f)
    (o c v : U256) (access : AccessKind)
    (h : sstoreStateRefill f o c v ≠ 0) :
    sstoreCost f o c v access ≤ CALL_STIPEND ∧ sstoreStateGas f o c v = 0 := by
  obtain ⟨-, ho, hc, -⟩ := sstoreStateRefill_ne_zero h
  have ne : o ≠ c := by
    rw [ho]
    exact Ne.symm hc
  constructor
  · simp only [sstoreCost_eq, hf, ne, false_and, ↓reduceIte]
    cases access <;> decide
  · rw [sstoreStateGas_eq]
    split
    · rename_i fill
      exact (hc fill.2.2.1).elim
    · rfl

/-- Above the stipend, charging execution and state gas depends on the pools before refill. -/
private theorem stateGasMeter_charge_cases (m : StateGasMeter) (p d r : Nat)
    -- A refill needs no state gas and the execution price fits the call stipend.
    (safe : r ≠ 0 → p ≤ CALL_STIPEND ∧ d = 0)
    -- Execution gas exceeds the call stipend.
    (high : ¬m.gasLeft ≤ CALL_STIPEND) :
    -- Charge execution gas first and then state gas after any refill.
    let bill := (m.refill r).charge p >>= fun q => q.chargeState d
    let low := m.gasLeft < p ∨ m.gasLeft + m.reservoir < p + d
    -- A shortage stops the step and a paid step reduces gas held by the execution price.
    (low ∧ bill = .error .outOfGas) ∨
      (¬low ∧ ∃ u, bill = .ok u ∧ u.gasHeld + p = m.gasHeld) := by
  have cond : r = 0 ∨ (p ≤ CALL_STIPEND ∧ d = 0) := by
    by_cases h : r = 0
    · exact .inl h
    · exact .inr (safe h)
  dsimp only [StateGasMeter.charge, StateGasMeter.refill, bind, StateGasMeter.gasHeld]
  split
  · exact .inl ⟨by omega, rfl⟩
  · simp only [Except.bind, StateGasMeter.chargeState]
    split
    · refine .inr ⟨by omega, _, rfl, ?_⟩
      dsimp only
      omega
    · split
      · refine .inr ⟨by omega, _, rfl, ?_⟩
        dsimp only
        omega
      · exact .inl ⟨by omega, rfl⟩

/-- Opcode `0x55` dispatches to `sstoreStep` from Glamsterdam onward. -/
private theorem step_eq_sstoreStep {f : Fork} {x : Evm f StateGasMeter} (hf : .glamsterdam ≤ f)
    (pc : x.pc < x.code.size) (op : x.code.get x.pc pc = 0x55) :
    step f x = .next <$> sstoreStep x :=
  step_of_instruction (op := .sstore) pc
    (Op.ofByte_eq_some_iff.mpr ⟨op.symm, Nat.le_trans (by decide) hf⟩) rfl

/-- Past the stipend check, `sstoreStep` reduces to gas billing and writing the slot. -/
private theorem sstoreStep_eq_bill {f : Fork} (hf : .glamsterdam ≤ f) {x : Evm f StateGasMeter}
    {w v : U256} {rest : List U256}
    -- The key and value are on top of the stack.
    (stack : x.stack.val = w :: v :: rest)
    -- This call may write to storage.
    (dyn : x.message.isStatic = false)
    -- Execution gas exceeds the call stipend.
    (high : ¬x.gas.gasLeft ≤ CALL_STIPEND) {written : TransactionState}
    -- The state accepts the write after recording the read.
    (write : (x.state.recordStorageRead x.message.currentTarget (U256.toBeBytes w)).setStorage
      x.message.currentTarget (U256.toBeBytes w) v = .ok written) :
    -- Price the slot access and charge execution and state gas.
    let a := x.message.currentTarget
    let k := U256.toBeBytes w
    let o := x.state.getStorageOriginal a k
    let c := x.state.getStorage a k
    let h := accessStorageKey x a k
    let seen := recordStorageRead h.2 a k
    let base := { seen with stack := ⟨rest, by
      have bound := x.stack.property
      rw [stack] at bound
      simp only [List.length_cons] at bound
      omega⟩ }
    let p := sstoreCost f o c v h.1
    let r := sstoreStateRefill f o c v
    let d := sstoreStateGas f o c v
    let bill := (x.gas.refill r).charge p >>= fun q => q.chargeState d
    -- Only a paid write updates the refund and advances the counter.
    sstoreStep x = keepReads base id (bill.map fun u => advance
      { base with gas := u, state := written, substate := { base.substate with
          refundCounter := x.substate.refundCounter + sstoreRefund f o c v } }) := by
  have be : f ≥ .berlin := Nat.le_trans (by decide) hf
  have hs : x.stack = ⟨w :: v :: rest, stack ▸ x.stack.property⟩ := Subtype.ext stack
  simp only [sstoreStep, dyn, Bool.false_eq_true, and_false, ↓reduceIte, popWord, hs,
    Stack.pop, bind, Except.bind, pure, Except.pure, GasMeter.gasLeft, high,
    accessStorageKey, be, recordStorageRead, refillStateGas,
    GasMeter.refill, chargeGas, GasMeter.charge, chargeStateGas,
    GasMeter.chargeState, Except.mapError, Except.map]
  congr 1
  generalize StateGasMeter.charge _ _ = charge
  cases charge with
  | error e => rfl
  | ok m =>
    simp only
    generalize StateGasMeter.chargeState _ _ = state
    cases state with
    | error e => rfl
    | ok u => simp only [dyn, Bool.false_eq_true, ↓reduceIte, write]

/-- From Glamsterdam, an `SSTORE` step halts under the exact three-way gas test or writes. -/
theorem step_sstore_of_glamsterdam {f : Fork}
    -- The fork is Glamsterdam or later.
    (hf : .glamsterdam ≤ f) {x : Evm f StateGasMeter} {w v : U256} {rest : List U256}
    -- The key and value are on top of the stack.
    (stack : x.stack.val = w :: v :: rest)
    -- The frame is running without an error.
    (go : x.running = true)
    -- No error is recorded on the frame.
    (ok : x.error = none)
    -- The frame may write to storage.
    (dyn : x.message.isStatic = false)
    -- The program counter points into the code.
    (pc : x.pc < x.code.size)
    -- The opcode at the program counter is `SSTORE`.
    (op : x.code.get x.pc pc = 0x55)
    -- The current target account exists in state.
    (live : x.state.accountExists x.message.currentTarget = true) :
    -- Compute the charges and read boundary for the storage slot.
    let a := x.message.currentTarget
    let k := U256.toBeBytes w
    let o := x.state.getStorageOriginal a k
    let c := x.state.getStorage a k
    let h := accessStorageKey x a k
    let p := sstoreCost f o c v h.1
    let d := sstoreStateGas f o c v
    let g := x.gas.gasLeft
    let seen := if g ≤ CALL_STIPEND then x else recordStorageRead h.2 a k
    -- There is a unique successor frame `y`.
    ∃ y, Step f x y ∧ (∀ u, Step f x u → u = y) ∧
      -- The frame halts exactly when the stipend, execution price, or combined cost check fails.
      (y.running = false ↔ g ≤ CALL_STIPEND ∨ g < p ∨ g + x.gas.reservoir < p + d) ∧
      -- On failure it halts out of gas and keeps state and substate at the read boundary.
      (y.running = false → y.error = some .outOfGas ∧ y.output = .empty ∧
        y.gas = x.gas.halt ∧ y.state = seen.state ∧ y.substate = seen.substate) ∧
      -- On success it writes the word, applies the signed refund, and deducts the execution price.
      (y.running = true → y.error = none ∧ y.state.getStorage a k = v ∧
        y.substate.refundCounter = x.substate.refundCounter + sstoreRefund f o c v ∧
        y.gas.gasHeld + p = x.gas.gasHeld) := by
  intro a k o c h p d g seen
  have dispatch := step_eq_sstoreStep hf pc op
  by_cases low : g ≤ CALL_STIPEND
  · have ist : f ≥ .istanbul := Nat.le_trans (by decide) hf
    have fail := sstoreStep_of_gasLeft_le ist stack low (.inr dyn)
    rw [fail] at dispatch
    have step : Step f x (exceptionalHalt x .outOfGas) := .halt go dispatch rfl
    have read : seen = x := ite_eq_left low
    rw [read]
    exact ⟨_, step, fun _ other => other.deterministic step,
      ⟨fun _ => .inl low, fun _ => rfl⟩,
      fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun h => by cases h⟩
  have read : seen = recordStorageRead h.2 a k := ite_eq_right low
  rw [read]
  obtain ⟨s, write⟩ := TransactionState.exists_setStorage
    (tx := x.state.recordStorageRead a k) (address := a) k v live
  have calcStep := sstoreStep_eq_bill hf stack dyn low write
  dsimp only at calcStep
  have be : f ≥ .berlin := Nat.le_trans (by decide) hf
  have safe := sstoreCost_le_stipend_of_refill hf o c v h.1
  rcases stateGasMeter_charge_cases x.gas p d (sstoreStateRefill f o c v) safe low with
    ⟨short, fail⟩ | ⟨enough, u, paid, held⟩
  · rw [fail] at calcStep
    rw [calcStep] at dispatch
    have step : Step f x _ := Step.next go dispatch
    refine ⟨_, step, fun _ other => other.deterministic step,
      ⟨fun _ => .inr short, fun _ => rfl⟩,
      fun _ => ⟨rfl, rfl, ?_, rfl, rfl⟩, fun h => by cases h⟩
    simp only [exceptionalHalt, recordStorageRead, accessStorageKey, be, ↓reduceIte,
      GasMeter.exhaust, id]
  · rw [paid] at calcStep
    rw [calcStep] at dispatch
    have step : Step f x _ := Step.next go dispatch
    refine ⟨_, step, fun _ other => other.deterministic step, ?_, ?_, fun _ => ⟨?_,
      TransactionState.getStorage_setStorage_self write, rfl, held⟩⟩
    · simp only [advance, recordStorageRead, accessStorageKey,
        be, ↓reduceIte, go, Bool.true_eq_false, low, false_or]
      exact iff_of_false (fun h => h) enough
    · simp only [advance, recordStorageRead, accessStorageKey,
        be, ↓reduceIte, go, Bool.true_eq_false, false_implies]
    · simp only [advance, recordStorageRead, accessStorageKey,
        be, ↓reduceIte, ok]

/-- Every meter operation in a frame keeps the reservoir baseline. -/
private theorem baseline_rules :
    MeterRules (fun a b : StateGasMeter => b.baseline = a.baseline) where
  refl _ := rfl
  trans ab bc := bc.trans ab
  charge := by
    intro m u p h
    simp only [GasMeter.charge, StateGasMeter.charge] at h
    split at h <;> cases h
    rfl
  chargeState := by
    intro m u d h
    simp only [GasMeter.chargeState, StateGasMeter.chargeState] at h
    split at h
    · cases h
      rfl
    · split at h <;> cases h
      rfl
  refill _ _ := rfl
  exhaust _ := rfl
  rollback _ := rfl
  drain _ := rfl
  credit _ _ _ := rfl
  absorb _ _ success := by cases success <;> rfl

/-- A failed message returns the writes and refund from the end of preparation. -/
private theorem processMessageCall_of_rollback {f : Fork} {n : Nat} {m : Message f}
    {s : TransactionState} {b : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address}
    {F : FirstFrame f StateGasMeter} {z : Evm f StateGasMeter}
    -- The message calls an account.
    (call : m.target.isSome = true)
    -- Preparation produces the first frame.
    (prep : prepareFirstFrame (Meter := StateGasMeter) n m s b auths paid = .ok F)
    -- The message returns the rollback of the stopped frame.
    (ran : (processMessage f F.message F.state F.substate F.meter F.held).map Subtype.val =
      .ok (rollbackOnError F.state z))
    -- The endpoint has an error.
    (failed : z.error.isSome = true)
    -- After a halt other than `REVERT`, restoring the meter does nothing.
    (halted : z.error ≠ some .revert → z.gas = z.gas.restore)
    -- The baseline is fixed throughout the run.
    (base : z.gas.baseline = F.meter.baseline)
    -- The initial grant is fixed throughout the run.
    (grant : z.gas.grant = F.meter.grant)
    -- The committed state gas is fixed throughout the run.
    (comm : z.gas.committed = F.meter.committed) :
    -- The failed call retains the read history and discards the logs.
    processMessageCall (Meter := StateGasMeter) n m s b auths paid = .ok
      { state := z.state.restoreTxState F.state, gasLeft := z.gas.gasHeld
        reservoir := F.meter.baseline, refund := F.refund, logs := #[], simulatedLogs := #[]
        accountsToDelete := Substate.empty.accountsToDelete
        touchedAccounts := Substate.empty.touchedAccounts
        error := z.error, output := z.output, stateGasUsed := F.meter.restore.stateGasUsed } := by
  have gas : (if z.error = some .revert then GasMeter.rollback z.gas else z.gas) =
      z.gas.restore := by
    split
    · rfl
    · exact halted ‹_›
  simp only [rollbackOnError, failed, ↓reduceIte, gas] at ran
  obtain ⟨⟨evm, bound⟩, he, eq⟩ := map_ok_iff.mp ran
  change evm = _ at eq
  subst evm
  obtain ⟨target, ht⟩ := Option.isSome_iff_exists.mp call
  rw [processMessageCall_unfold, prep, ht]
  simp only [he, bind, Except.bind, pure, Except.pure]
  rw [ofFrame_of_error (by exact failed)]
  simp only [GasMeter.gasLeft, GasMeter.reservoir, GasMeter.stateGasUsed,
    StateGasMeter.stateGasUsed, StateGasMeter.restore, base, grant, comm]
  rfl

/-- A stopped path to an error determines the failed first-frame call output. -/
theorem processMessageCall_of_failed_run {f : Fork} {n : Nat} {m : Message f}
    {s : TransactionState} {b : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address}
    {F : FirstFrame f StateGasMeter} {i z : Evm f StateGasMeter}
    -- The message calls an account.
    (call : m.target.isSome = true)
    -- Preparation produces the first frame after applying authorizations.
    (prep : prepareFirstFrame (Meter := StateGasMeter) n m s b auths paid = .ok F)
    -- The call enters ordinary code.
    (start : FrameStarts f F.message F.state F.substate F.meter i)
    -- The interpreter follows a path from entry to the endpoint.
    (path : Reaches (StepBy f F.message.gas (processRunner f F.message.gas)) i z)
    -- The endpoint has stopped.
    (stop : z.running = false)
    -- The endpoint carries an error.
    (failed : z.error.isSome = true)
    -- An exceptional halt has already restored the meter.
    (halted : z.error ≠ some .revert → z.gas = z.gas.restore) :
    -- Rollback uses the same block state as the snapshot.
    z.state.blockState = F.state.blockState ∧
    -- The call restores writes while keeping reads and returning the error data.
    processMessageCall (Meter := StateGasMeter) n m s b auths paid = .ok
      { state := z.state.restoreTxState F.state, gasLeft := z.gas.gasHeld
        reservoir := F.meter.baseline, refund := F.refund, logs := #[], simulatedLogs := #[]
        accountsToDelete := Substate.empty.accountsToDelete
        touchedAccounts := Substate.empty.touchedAccounts
        error := z.error, output := z.output, stateGasUsed := F.meter.restore.stateGasUsed } := by
  obtain ⟨pre, entry, sub, entered, rfl⟩ := start
  have ran := (runFrame_eq_of_reaches StepBy.gasHeld_le StepBy.runFrame_eq path F.held).trans
    (runFrame_of_running_eq_false stop)
  have blk := blockState_runFrame (keepsBlockState_processRunner f _) ran
  have base := baseline_rules.runFrame ran
  obtain ⟨grant, comm⟩ := StateGasMeter.meterRules.runFrame ran
  refine ⟨blk.trans (blockState_entered entered),
    processMessageCall_of_rollback call prep ?_ failed halted base grant comm⟩
  rcases entered with ⟨no, rfl, rfl⟩ | ⟨yes, move, rfl⟩
  · exact processMessage_map_val no pre ran
  · exact processMessage_map_val_value yes move pre ran

/-- Halting at `SSTORE` or reverting later restores writes and bounds the returned gas. -/
theorem processMessageCall_sstore_rollback {f : Fork}
    -- The fork is Glamsterdam or later.
    (hf : .glamsterdam ≤ f) {n : Nat} {m : Message f}
    {s : TransactionState} {b : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {F : FirstFrame f StateGasMeter}
    {i x y z : Evm f StateGasMeter} {w v : U256} {rest : List U256}
    -- The message calls an account.
    (call : m.target.isSome = true)
    -- Preparation produces the first frame after applying authorizations.
    (prep : prepareFirstFrame (Meter := StateGasMeter) n m s b auths paid = .ok F)
    -- The call enters ordinary code.
    (start : FrameStarts f F.message F.state F.substate F.meter i)
    -- Execution reaches `x` from entry.
    (before : Reaches (StepBy f F.message.gas (processRunner f F.message.gas)) i x)
    -- The frame is running without error at `SSTORE`.
    (go : x.running = true)
    -- No error is recorded on `x`.
    (ok : x.error = none)
    -- The frame may write to storage.
    (dyn : x.message.isStatic = false)
    -- The program counter points into the code.
    (pc : x.pc < x.code.size)
    -- The opcode at the program counter is `SSTORE`.
    (op : x.code.get x.pc pc = 0x55)
    -- The key and value are on top of the stack.
    (stack : x.stack.val = w :: v :: rest)
    -- The current target account exists in state.
    (live : x.state.accountExists x.message.currentTarget = true)
    -- The `SSTORE` step takes `x` to `y`.
    (stepXY : Step f x y)
    -- Execution continues from `y` to a stopped endpoint `z`.
    (suffix : Reaches (StepBy f F.message.gas (processRunner f F.message.gas)) y z)
    -- The endpoint has stopped.
    (stop : z.running = false)
    -- The endpoint is either the immediate `SSTORE` halt or a later `REVERT`.
    (reason : z = y ∨ z.error = some .revert) :
    -- Compute the execution price of the storage write.
    let a := x.message.currentTarget
    let k := U256.toBeBytes w
    let o := x.state.getStorageOriginal a k
    let c := x.state.getStorage a k
    let p := sstoreCost f o c v (accessStorageKey x a k).1
    -- The block state agrees with the snapshot taken after authorization.
    z.state.blockState = F.state.blockState ∧
    -- The call restores writes while keeping reads and returning the error data.
    processMessageCall (Meter := StateGasMeter) n m s b auths paid = .ok
      { state := z.state.restoreTxState F.state, gasLeft := z.gas.gasHeld
        reservoir := F.meter.baseline, refund := F.refund, logs := #[], simulatedLogs := #[]
        accountsToDelete := Substate.empty.accountsToDelete
        touchedAccounts := Substate.empty.touchedAccounts
        error := z.error, output := z.output, stateGasUsed := F.meter.restore.stateGasUsed } ∧
    -- An immediate halt returns no execution gas.
    (z = y → z.gas.gasHeld = 0) ∧
    -- A later `REVERT` cannot recover the `SSTORE` execution price.
    (z ≠ y → z.gas.gasHeld + p ≤ x.gas.gasHeld) := by
  intro a k o c p
  obtain ⟨y', step', uniq, -, bad, good⟩ :=
    step_sstore_of_glamsterdam hf stack go ok dyn pc op live
  have eqY : y = y' := uniq y stepXY
  subst eqY
  have path : Reaches (StepBy f F.message.gas (processRunner f F.message.gas)) i z :=
    before.trans (.step (.step step') suffix)
  have err : z.error.isSome = true := by
    rcases reason with rfl | rev
    · rw [(bad stop).1]
      rfl
    · rw [rev]
      rfl
  have rolled : z.error ≠ some .revert → z.gas = z.gas.restore := by
    intro ne
    have eq := reason.resolve_right ne
    subst z
    rw [(bad stop).2.2.1]
    rfl
  obtain ⟨blk, out⟩ := processMessageCall_of_failed_run call prep start path stop err rolled
  refine ⟨blk, out, ?_, ?_⟩
  · intro eq
    subst z
    rw [(bad stop).2.2.1]
    rfl
  · intro ne
    have runs : y.running = true := by
      cases run : y.running with
      | true => rfl
      | false => exact (ne (suffix.eq_of_stopped StepBy.running run)).elim
    have held : y.gas.gasHeld + p = x.gas.gasHeld := (good runs).2.2.2
    have le : z.gas.gasHeld ≤ y.gas.gasHeld := suffix.gasHeld_le StepBy.gasHeld_le
    exact Nat.le_trans (Nat.add_le_add_right le p) (Nat.le_of_eq held)

end EthLib.Execution.Transactions
