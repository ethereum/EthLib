module

public import EthLib.Execution.Proofs.Evm.Instructions.Storage
public import EthLib.Execution.Proofs.Evm.Logic.Reach
public import EthLib.Execution.Proofs.Evm.Op
public import EthLib.Execution.Proofs.State.Tracker

/-!
# Proofs: the out-of-gas test of SSTORE under the state gas meter

From Glamsterdam, an SSTORE step halts out of gas exactly when one of three checks fails.

The execution gas left must be above the call stipend of [EIP-2200][eip2200].

[EIP-8037][eip8037-pre] applies that check to the execution gas left only, not to the reservoir.

Then the execution gas left must pay the execution price.

Last, the execution gas left and the reservoir must pay the execution price and the state gas.

[EIP-8037][eip8037] draws state gas from the reservoir first, then from the gas left.

[eip2200]: https://eips.ethereum.org/EIPS/eip-2200#specification
[eip8037-pre]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#pre-state-and-post-state-gas-validation
[eip8037]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#transaction-level-gas-accounting-reservoir-model
-/

@[expose] public section

namespace EthLib.Execution.Evm.Logic

set_option autoImplicit false

open Base State GasCosts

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
  have safe := sstoreCost_le_stipend_of_refill hf o c v h.1
  rcases stateGasMeter_charge_cases x.gas p d (sstoreStateRefill f o c v) safe low with
    ⟨short, fail⟩ | ⟨enough, u, paid, held⟩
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

end EthLib.Execution.Evm.Logic
