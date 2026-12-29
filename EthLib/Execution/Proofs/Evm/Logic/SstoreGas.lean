module

public import EthLib.Execution.Proofs.Evm.Instructions.Storage
public import EthLib.Execution.Proofs.Evm.Logic.Slots
public import EthLib.Execution.Proofs.Evm.Op
public import EthLib.Execution.Proofs.State.Tracker

/-!
# Proofs: SSTORE under the state gas meter

From Glamsterdam, an SSTORE step halts out of gas exactly when one of three checks fails.

The gas left, not the reservoir ([EIP-8037][e8037s]), must exceed the stipend ([EIP-2200][e2200]).

Then the gas left must pay the execution price.

Last, the gas left and the reservoir must pay both prices, state gas included ([EIP-8037][e8037]).

When all three pass and the account exists, a write to a known slot of the account gives the
next frame with its exact meter.

[e2200]: https://eips.ethereum.org/EIPS/eip-2200#specification
[e8037s]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#pre-state-and-post-state-gas-validation
[e8037]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#transaction-level-gas-accounting-reservoir-model
-/

@[expose] public section

namespace EthLib.Execution.Evm.Logic

set_option autoImplicit false

open Base State GasCosts

/-- A state gas refill costs at most the call stipend even for a cold key and takes no state gas. -/
private theorem sstoreCost_le_stipend_of_refill {f : Fork} (o c v : U256) (access : AccessKind)
    (h : sstoreStateRefill f o c v ≠ 0) :
    sstoreCost f o c v access ≤ CALL_STIPEND ∧ sstoreStateGas f o c v = 0 := by
  obtain ⟨hf, ho, hc, -⟩ := sstoreStateRefill_ne_zero h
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
      (¬low ∧ ∃ u, bill = .ok u ∧ u.gasHeld + p = m.gasHeld ∧
        -- After a refill, only the state charge that exceeds the reservoir adds to the spill.
        let q := m.refill r
        let excess := d - q.reservoir
        u = { q with
          gasLeft := q.gasLeft - p - excess
          reservoir := q.reservoir - d
          spill := q.spill + excess }) := by
  have cond : r = 0 ∨ (p ≤ CALL_STIPEND ∧ d = 0) := by
    by_cases h : r = 0
    · exact .inl h
    · exact .inr (safe h)
  dsimp only [StateGasMeter.charge, StateGasMeter.refill, bind, StateGasMeter.gasHeld]
  split
  · exact .inl ⟨by omega, rfl⟩
  · simp only [Except.bind, StateGasMeter.chargeState]
    split
    · refine .inr ⟨by omega, _, rfl, by dsimp only; omega, ?_⟩
      simp only [StateGasMeter.mk.injEq, and_true, true_and]
      omega
    · split
      · refine .inr ⟨by omega, _, rfl, by dsimp only; omega, ?_⟩
        simp only [StateGasMeter.mk.injEq, and_true, true_and]
        omega
      · exact .inl ⟨by omega, rfl⟩

/-- Past the stipend check, the SSTORE step reduces to gas billing and writing the slot. -/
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
    -- The frame is running.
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
    -- The frame steps to `y`.
    ∃ y, Step f x y ∧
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
  -- Opcode `0x55` dispatches to the SSTORE step from Glamsterdam onward.
  have dispatch : step f x = .next <$> sstoreStep x := step_of_instruction (op := .sstore) pc
    (Op.ofByte_eq_some_iff.mpr ⟨op.symm, Nat.le_trans (by decide) hf⟩) rfl
  by_cases low : g ≤ CALL_STIPEND
  · have ist : f ≥ .istanbul := Nat.le_trans (by decide) hf
    have fail := sstoreStep_of_gasLeft_le ist stack low (.inr dyn)
    rw [fail] at dispatch
    have step : Step f x (exceptionalHalt x .outOfGas) := .halt go dispatch rfl
    have read : seen = x := ite_eq_left low
    rw [read]
    exact ⟨_, step, ⟨fun _ => .inl low, fun _ => rfl⟩,
      fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun h => by cases h⟩
  have read : seen = recordStorageRead h.2 a k := ite_eq_right low
  rw [read]
  obtain ⟨s, write⟩ := TransactionState.exists_setStorage
    (tx := x.state.recordStorageRead a k) (address := a) k v live
  have calcStep := sstoreStep_eq_bill hf stack dyn low write
  dsimp only at calcStep
  have be : f ≥ .berlin := Nat.le_trans (by decide) hf
  have safe := sstoreCost_le_stipend_of_refill (f := f) o c v h.1
  rcases stateGasMeter_charge_cases x.gas p d (sstoreStateRefill f o c v) safe low with
    ⟨short, fail⟩ | ⟨enough, u, paid, held, -⟩
  · rw [fail] at calcStep
    rw [calcStep] at dispatch
    have step : Step f x _ := Step.next go dispatch
    refine ⟨_, step, ⟨fun _ => .inr short, fun _ => rfl⟩,
      fun _ => ⟨rfl, rfl, ?_, rfl, rfl⟩, fun h => by cases h⟩
    simp only [exceptionalHalt, recordStorageRead, accessStorageKey, be, ↓reduceIte,
      GasMeter.exhaust, id]
  · rw [paid] at calcStep
    rw [calcStep] at dispatch
    have step : Step f x _ := Step.next go dispatch
    refine ⟨_, step, ?_, ?_, fun _ => ⟨?_,
      TransactionState.getStorage_setStorage_self write, rfl, held⟩⟩
    · simp only [advance, recordStorageRead, accessStorageKey,
        be, ↓reduceIte, go, Bool.true_eq_false, low, false_or]
      exact iff_of_false (fun h => h) enough
    · simp only [advance, recordStorageRead, accessStorageKey,
        be, ↓reduceIte, go, Bool.true_eq_false, false_implies]
    · simp only [advance, recordStorageRead, accessStorageKey,
        be, ↓reduceIte, ok]

/-! ## A write to a known slot

[EIP-8038][price] sets the price and refund, and [EIP-8037][state] sets the state charge or refill.

[price]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8038.md#sstore-pricing
[state]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#gas-accounting-for-sstore-opcode-level
-/

/-- From Glamsterdam, a paid SSTORE gives the next frame with its warm slot and exact meter. -/
theorem step_sstore_of_enough_gas {f : Fork}
    -- The fork uses the state gas meter of EIP-8037.
    (hf : .glamsterdam ≤ f) {x : Evm f StateGasMeter}
    -- The slot, the word to write and the rest of the stack.
    {fact : SlotFact} {v : U256} {rest : List U256}
    -- The frame is running.
    (go : x.running = true)
    -- The frame has no pending error.
    (ok : x.error = none)
    -- The frame may write.
    (dyn : x.message.isStatic = false)
    -- The program counter is inside the code.
    (pc : x.pc < x.code.size)
    -- The current instruction is SSTORE.
    (op : x.code.get x.pc pc = 0x55)
    -- The stack starts with the key and the new word.
    (stack : x.stack.val = fact.key :: v :: rest)
    -- The target account exists.
    (live : x.state.accountExists x.message.currentTarget = true)
    -- The slot belongs to the target.
    (target : fact.address = x.message.currentTarget)
    -- The original word, current word and access kind agree with the frame.
    (slot : fact.Holds x.state x.substate)
    -- Execution gas alone exceeds the stipend.
    (high : CALL_STIPEND < x.gas.gasLeft)
    -- Execution gas covers the access and write.
    (exec : sstoreCost f fact.original fact.current v fact.access ≤ x.gas.gasLeft)
    -- The two pools together cover that price and any state gas.
    (total : sstoreTotalCost f fact.original fact.current v fact.access ≤
      x.gas.gasLeft + x.gas.reservoir) :
    -- A refill first repays the state gas drawn from execution gas.
    let q := x.gas.refill (sstoreStateRefill f fact.original fact.current v)
    -- A state charge draws on execution gas only for the excess over the reservoir.
    let d := sstoreStateGas f fact.original fact.current v
    let excess := d - q.reservoir
    -- The interpreter takes one step.
    ∃ y, Step f x y ∧
      -- The frame keeps running.
      y.running = true ∧
      -- It has no error.
      y.error = none ∧
      -- The message stays the same.
      y.message = x.message ∧
      -- The code stays the same.
      y.code = x.code ∧
      -- The valid jump destinations stay the same.
      y.validJumpDestinations = x.validJumpDestinations ∧
      -- The counter advances one byte.
      y.pc = x.pc + 1 ∧
      -- The key and the word leave the stack.
      y.stack.val = rest ∧
      -- Memory stays the same.
      y.memory = x.memory ∧
      -- The output stays the same.
      y.output = x.output ∧
      -- The return data stays the same.
      y.returnData = x.returnData ∧
      -- The state is the write of the new word after the read of the slot.
      (x.state.recordStorageRead x.message.currentTarget (U256.toBeBytes fact.key)).setStorage
        x.message.currentTarget (U256.toBeBytes fact.key) v = .ok y.state ∧
      -- The target still exists.
      y.state.accountExists y.message.currentTarget = true ∧
      -- The slot is warm and holds the new word with the same original word.
      ({ fact with current := v, access := .warm } : SlotFact).Holds y.state y.substate ∧
      -- The slot joins the accessed keys, the refund adjusts the counter, and the rest stays.
      y.substate = { x.substate with
        accessedStorageKeys := x.substate.accessedStorageKeys.insert x.message.currentTarget
          ((x.substate.accessedStorageKeys.getD x.message.currentTarget ∅).insert
            (U256.toBeBytes fact.key))
        refundCounter := x.substate.refundCounter +
          sstoreRefund f fact.original fact.current v } ∧
      -- The frame pays the execution price and the excess.
      y.gas = { q with
        gasLeft := q.gasLeft - sstoreCost f fact.original fact.current v fact.access - excess
        -- The reservoir pays as much of the state charge as it holds.
        reservoir := q.reservoir - d
        -- The excess adds to the spill.
        spill := q.spill + excess } ∧
      -- All other slots keep their values and warmth, and every account stays the same.
      Agrees [fact.slot] [] [] x.state x.substate.accessedStorageKeys y.state
        y.substate.accessedStorageKeys := by
  intro q d excess
  have be : .berlin ≤ f := Nat.le_trans (by decide) hf
  obtain ⟨ho, hc, hw⟩ := slot
  rw [target] at ho hc hw
  -- The target exists after the read, so the state accepts the write.
  obtain ⟨s, write⟩ := TransactionState.exists_setStorage
    (tx := x.state.recordStorageRead x.message.currentTarget (U256.toBeBytes fact.key))
    (address := x.message.currentTarget) (U256.toBeBytes fact.key) v live
  have bill := sstoreStep_eq_bill hf stack dyn (Nat.not_le.mpr high) write
  simp only [accessStorageKey, be, ↓reduceIte, ho, hc, hw] at bill
  -- The two price bounds exclude both shortages in the billing rule.
  have safe := sstoreCost_le_stipend_of_refill (f := f) fact.original fact.current v fact.access
  rcases stateGasMeter_charge_cases x.gas _ _ _ safe (Nat.not_le.mpr high) with
    ⟨short, -⟩ | ⟨-, u, paid, -, meter⟩
  · exact (short.elim (Nat.not_lt.mpr exec) (Nat.not_lt.mpr total)).elim
  -- Dispatch the paid instruction and read the fields of its result.
  have dispatch : step f x = .next <$> sstoreStep x := step_of_instruction (op := .sstore) pc
    (Op.ofByte_eq_some_iff.mpr ⟨op.symm, Nat.le_trans (by decide) hf⟩) rfl
  rw [paid] at bill
  simp only [bill, Except.map, keepReads, recordStorageRead, advance] at dispatch
  have account (a : Address) : s.getAccountOptional a = x.state.getAccountOptional a := by
    rw [TransactionState.getAccountOptional_setStorage write]
    rfl
  have original : s.getStorageOriginal = x.state.getStorageOriginal := by
    rw [TransactionState.getStorageOriginal_setStorage write]
    rfl
  refine ⟨_, Step.next go dispatch, go, ok, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    write, ?_, ?_, rfl, meter, ?_⟩
  · change s.accountExists x.message.currentTarget = true
    rw [TransactionState.accountExists, account]
    exact live
  · simp only [SlotFact.Holds]
    refine ⟨?_, ?_, ?_⟩
    · rw [original, target]
      exact ho
    · rw [target]
      exact TransactionState.getStorage_setStorage_self write
    · simp [AccessKind.of, target]
  -- Agreement with the input frame needs just the one exception for the written slot.
  refine (Agrees.refl [] [] [] x.state x.substate.accessedStorageKeys).touch
    (slots := []) (fact' := fact) ?_ ?_ original account
    (fun hash => by rw [TransactionState.getCode_setStorage write]; rfl)
    (by rw [TransactionState.blockState_setStorage write]; rfl)
  · intro a k h
    rw [target] at h
    rw [TransactionState.getStorage_setStorage_of_ne write (h.imp Ne.symm Ne.symm)]
    rfl
  · intro a k h
    rw [target] at h
    exact mem_insert_getD_of_ne x.substate (h.imp Ne.symm Ne.symm)

end EthLib.Execution.Evm.Logic
