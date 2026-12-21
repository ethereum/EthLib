module

public import EthLib.Base.Except
public import EthLib.Execution.Evm.Machine.Frame

/-!
# Proofs: `Evm.Machine.Frame`

A charge that succeeds changes only the gas.

With one counter of gas, a charge succeeds exactly when the frame has the gas.

It then takes the charge from the gas left, and changes nothing else.

From Glamsterdam, a message that never runs gives its caller back its reservoir.

A frame under one counter can take a state gas meter in its place, with every other field kept.
-/

@[expose] public section

namespace EthLib.Execution.Evm

variable {fork : EthLib.Base.Fork}

/-- With one counter of gas, a charge fails exactly when it is above the gas left. -/
theorem chargeGas_eq_error_iff {evm : Evm fork Nat} {amount : Nat} {e : EvmError} :
    chargeGas evm amount = .error e ↔ evm.gas < amount ∧ e = .outOfGas := by
  simp only [chargeGas, GasMeter.charge]
  split
  · simp_all [bind, Except.bind, eq_comm]
  · simp only [bind, Except.bind, pure, Except.pure, reduceCtorEq, false_iff, not_and]
    intro
    omega

/-- A charge succeeds exactly when the meter pays it, and then it changes only the gas. -/
theorem chargeGas_eq_ok_iff_charge {Meter : Type} [GasMeter Meter] {evm after : Evm fork Meter}
    {amount : Nat} :
    chargeGas evm amount = .ok after ↔
      ∃ gas, GasMeter.charge evm.gas amount = .ok gas ∧ after = { evm with gas } := by
  simp only [chargeGas, Base.bind_ok_iff, pure, Except.pure, Except.ok.injEq]
  simp only [eq_comm]

/-- A charge that succeeds keeps the program counter. -/
theorem pc_chargeGas {Meter : Type} [GasMeter Meter] {evm after : Evm fork Meter}
    {amount : Nat} (h : chargeGas evm amount = .ok after) : after.pc = evm.pc := by
  obtain ⟨_, -, rfl⟩ := chargeGas_eq_ok_iff_charge.mp h
  rfl

/-- A charge fails only for lack of gas, with a lawful meter. -/
theorem chargeGas_eq_error {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    {evm : Evm fork Meter} {amount : Nat} {e : EvmError} (h : chargeGas evm amount = .error e) :
    e = .outOfGas := by
  unfold chargeGas at h
  cases hc : GasMeter.charge evm.gas amount with
  | error e' =>
    rw [hc] at h
    cases h
    exact LawfulGasMeter.charge_error hc
  | ok g =>
    rw [hc] at h
    cases h

/-- With a lawful meter, a charge above the gas that the frame holds does not succeed. -/
theorem chargeGas_ne_ok_of_gasHeld_lt {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    {evm after : Evm fork Meter} {amount : Nat} (hgas : GasMeter.gasHeld evm.gas < amount) :
    chargeGas evm amount ≠ .ok after := by
  intro h
  obtain ⟨g, hc, rfl⟩ := chargeGas_eq_ok_iff_charge.mp h
  -- A charge that succeeds takes at least `amount` from the gas held.
  have := LawfulGasMeter.gasHeld_charge hc
  omega

/-- With one counter of gas, a charge within the gas left takes it from the gas left. -/
theorem chargeGas_eq_ok_iff {evm after : Evm fork Nat} {amount : Nat} :
    chargeGas evm amount = .ok after ↔
      amount ≤ evm.gas ∧ after = { evm with gas := evm.gas - amount } := by
  rw [chargeGas_eq_ok_iff_charge]
  simp only [GasMeter.charge]
  split
  · simp only [reduceCtorEq, false_and, exists_false, false_iff, not_and]
    intro
    omega
  · simp only [Except.ok.injEq, exists_eq_left']
    constructor
    · intro h
      exact ⟨by omega, h⟩
    · exact And.right

/-- With the meter of state gas, a refill of nothing keeps the gas left. -/
theorem gasLeft_refill_zero_stateGas (meter : StateGasMeter) :
    GasMeter.gasLeft (GasMeter.refill meter 0) = GasMeter.gasLeft meter := by
  simp only [GasMeter.gasLeft, GasMeter.refill, StateGasMeter.refill, Nat.zero_min,
    Nat.add_zero]

/-- From Glamsterdam, a call whose message never runs leaves the meter of the caller as before.

The caller passes on its reservoir, then gets it back with the execution gas of the message. -/
theorem credit_drain (meter : StateGasMeter) (gas : Nat) :
    GasMeter.credit (GasMeter.drain meter) gas (GasMeter.reservoir meter) =
      { meter with gasLeft := meter.gasLeft + gas } := by
  simp only [GasMeter.credit, GasMeter.drain, GasMeter.reservoir, StateGasMeter.cancel,
    StateGasMeter.drain, StateGasMeter.start, Nat.zero_add]

/-! ## The frame with another meter -/

namespace Logic

/-- A frame with the same fields and a state gas meter in place of its counter. -/
def withStateGas (evm : Evm fork Nat) (meter : StateGasMeter) : Evm fork StateGasMeter :=
  { pc := evm.pc
    stack := evm.stack
    memory := evm.memory
    code := evm.code
    validJumpDestinations := evm.validJumpDestinations
    gas := meter
    running := evm.running
    message := evm.message
    output := evm.output
    returnData := evm.returnData
    state := evm.state
    substate := evm.substate
    error := evm.error }

section Fields

variable (evm : Evm fork Nat) (meter : StateGasMeter)

/-- The frame with a state gas meter keeps the program counter. -/
@[simp] theorem pc_withStateGas : (withStateGas evm meter).pc = evm.pc := rfl
/-- The frame with a state gas meter keeps the stack. -/
@[simp] theorem stack_withStateGas : (withStateGas evm meter).stack = evm.stack := rfl
/-- The frame with a state gas meter keeps the memory. -/
@[simp] theorem memory_withStateGas : (withStateGas evm meter).memory = evm.memory := rfl
/-- The frame with a state gas meter keeps the code. -/
@[simp] theorem code_withStateGas : (withStateGas evm meter).code = evm.code := rfl
/-- The frame with a state gas meter keeps the jump destinations. -/
@[simp] theorem validJumpDestinations_withStateGas :
    (withStateGas evm meter).validJumpDestinations = evm.validJumpDestinations := rfl
/-- The frame with a state gas meter has the meter it is given. -/
@[simp] theorem gas_withStateGas : (withStateGas evm meter).gas = meter := rfl
/-- The frame with a state gas meter keeps the running flag. -/
@[simp] theorem running_withStateGas : (withStateGas evm meter).running = evm.running := rfl
/-- The frame with a state gas meter keeps the message. -/
@[simp] theorem message_withStateGas : (withStateGas evm meter).message = evm.message := rfl
/-- The frame with a state gas meter keeps the output. -/
@[simp] theorem output_withStateGas : (withStateGas evm meter).output = evm.output := rfl
/-- The frame with a state gas meter keeps the return data. -/
@[simp] theorem returnData_withStateGas :
    (withStateGas evm meter).returnData = evm.returnData := rfl
/-- The frame with a state gas meter keeps the state. -/
@[simp] theorem state_withStateGas : (withStateGas evm meter).state = evm.state := rfl
/-- The frame with a state gas meter keeps the substate. -/
@[simp] theorem substate_withStateGas : (withStateGas evm meter).substate = evm.substate := rfl
/-- The frame with a state gas meter keeps the error. -/
@[simp] theorem error_withStateGas : (withStateGas evm meter).error = evm.error := rfl

end Fields

end Logic

end EthLib.Execution.Evm
