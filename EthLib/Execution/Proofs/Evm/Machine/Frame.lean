module

public import EthLib.Base.Except
public import EthLib.Execution.Evm.Machine.Frame

/-!
# Proofs: `Evm.Machine.Frame`

A charge that succeeds changes only the gas.

With one counter of gas, a charge succeeds exactly when the frame has the gas.

It then takes the charge from the gas left, and changes nothing else.

From Glamsterdam, a message that never runs gives its caller back its reservoir.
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

/-- A charge of state gas succeeds exactly when the meter pays it, and then it changes only the gas.

The meter pays the state gas as its own rule says, so this holds at every fork. -/
theorem chargeStateGas_eq_ok_iff_chargeState {Meter : Type} [GasMeter Meter]
    {evm after : Evm fork Meter} {amount : Nat} :
    chargeStateGas evm amount = .ok after ↔
      ∃ gas, GasMeter.chargeState evm.gas amount = .ok gas ∧ after = { evm with gas } := by
  simp only [chargeStateGas, Base.bind_ok_iff, pure, Except.pure, Except.ok.injEq]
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

end EthLib.Execution.Evm
