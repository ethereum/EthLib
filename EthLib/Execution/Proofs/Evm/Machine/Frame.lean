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

/-- Without a refill the journal and the current pool stay as they were. -/
theorem FrameTxState.refillSlot_zero (st : FrameTxState) (address : Base.Address)
    (key : Base.Bytes32) (index : Nat) :
    st.refillSlot address key index 0 = (st, 0) := rfl

/-- A refill clears the owner and credits only the frame that paid for the slot. -/
theorem FrameTxState.refillSlot_of_owner {st : FrameTxState} {address : Base.Address}
    {key : Base.Bytes32} {owner amount : Nat} (index : Nat)
    (owns : st.owner? address key = some owner) (positive : amount ≠ 0) :
    st.refillSlot address key index amount =
      if owner = index then (st.eraseOwner address key, amount)
      else ((st.eraseOwner address key).addRefund owner amount, 0) := by
  simp only [FrameTxState.refillSlot, positive, owns, ↓reduceIte]

/-- A refill keeps approvals and gives the current frame either zero or the full amount. -/
theorem FrameTxState.refillSlot_facts (st : FrameTxState) (address : Base.Address)
    (key : Base.Bytes32) (index amount : Nat) :
    let (after, credit) := st.refillSlot address key index amount
    after.payer = st.payer ∧ after.senderApproved = st.senderApproved ∧
      (credit = 0 ∨ credit = amount) := by
  unfold FrameTxState.refillSlot
  dsimp only
  split
  · exact ⟨rfl, rfl, .inl rfl⟩
  · cases st.owner? address key <;> dsimp only <;> split
    all_goals first | exact ⟨rfl, rfl, .inr rfl⟩ | exact ⟨rfl, rfl, .inl rfl⟩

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
