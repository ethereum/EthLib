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

That meter, with no reservoir, acts as the counter under each operation that moves no state gas.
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

/-! ## The frame converted to the state gas meter -/

/-- The frame `evm`, with the state gas meter that holds its gas left and no reservoir. -/
def Evm.toStateGasMeter (evm : Evm fork Nat) : Evm fork StateGasMeter :=
  Logic.withStateGas evm (StateGasMeter.start evm.gas 0)

/-- A frame built with the state gas meter of a counter is the frame of that counter, converted. -/
theorem Evm.mk_start_zero
    -- The fields of the frame, with the counter `n` in place of the meter.
    (pc : Nat) (stack : Stack) (memory code : ByteArray)
    (flags : Array Bool) (n : Nat) (running : Bool) (message : Message fork)
    (output returnData : ByteArray) (state : State.TransactionState) (substate : Substate)
    (error : Option EvmError) :
    -- The frame with the state gas meter of `n` is the frame with `n`, converted.
    (Evm.mk pc stack memory code flags (StateGasMeter.start n 0) running message output
      returnData state substate error) =
    (Evm.mk pc stack memory code flags n running message output returnData state substate
      error).toStateGasMeter := rfl

-- The proofs split the frame before reflexivity, so that simp rewrites under instances.

/-- The converted frame holds the state gas meter of the counter. -/
@[simp] theorem Evm.gas_toStateGasMeter (e : Evm fork Nat) :
    e.toStateGasMeter.gas = StateGasMeter.start e.gas 0 := by cases e; rfl

/-- The converted frame keeps the program counter. -/
@[simp] theorem Evm.pc_toStateGasMeter (e : Evm fork Nat) : e.toStateGasMeter.pc = e.pc := by
  cases e; rfl

/-- The converted frame keeps the stack. -/
@[simp] theorem Evm.stack_toStateGasMeter (e : Evm fork Nat) :
    e.toStateGasMeter.stack = e.stack := by cases e; rfl

/-- The converted frame keeps the memory. -/
@[simp] theorem Evm.memory_toStateGasMeter (e : Evm fork Nat) :
    e.toStateGasMeter.memory = e.memory := by cases e; rfl

/-- The converted frame keeps the code. -/
@[simp] theorem Evm.code_toStateGasMeter (e : Evm fork Nat) : e.toStateGasMeter.code = e.code := by
  cases e; rfl

/-- The converted frame keeps the valid jump destinations. -/
@[simp] theorem Evm.validJumpDestinations_toStateGasMeter (e : Evm fork Nat) :
    e.toStateGasMeter.validJumpDestinations = e.validJumpDestinations := by cases e; rfl

/-- The converted frame keeps the running flag. -/
@[simp] theorem Evm.running_toStateGasMeter (e : Evm fork Nat) :
    e.toStateGasMeter.running = e.running := by cases e; rfl

/-- The converted frame keeps the message. -/
@[simp] theorem Evm.message_toStateGasMeter (e : Evm fork Nat) :
    e.toStateGasMeter.message = e.message := by cases e; rfl

/-- The converted frame keeps the output. -/
@[simp] theorem Evm.output_toStateGasMeter (e : Evm fork Nat) :
    e.toStateGasMeter.output = e.output := by cases e; rfl

/-- The converted frame keeps the return data. -/
@[simp] theorem Evm.returnData_toStateGasMeter (e : Evm fork Nat) :
    e.toStateGasMeter.returnData = e.returnData := by cases e; rfl

/-- The converted frame keeps the state. -/
@[simp] theorem Evm.state_toStateGasMeter (e : Evm fork Nat) :
    e.toStateGasMeter.state = e.state := by cases e; rfl

/-- The converted frame keeps the substate. -/
@[simp] theorem Evm.substate_toStateGasMeter (e : Evm fork Nat) :
    e.toStateGasMeter.substate = e.substate := by cases e; rfl

/-- The converted frame keeps the error. -/
@[simp] theorem Evm.error_toStateGasMeter (e : Evm fork Nat) :
    e.toStateGasMeter.error = e.error := by cases e; rfl

/-! ## The meter operations -/

namespace StateGasMeter

/-- A charge of execution gas commutes with the state gas meter of a counter. -/
@[simp] theorem charge_start_zero (n amount : Nat) :
    GasMeter.charge (StateGasMeter.start n 0) amount =
      (StateGasMeter.start · 0) <$> GasMeter.charge n amount := by
  change StateGasMeter.charge _ _ = _
  simp only [StateGasMeter.charge, StateGasMeter.start, GasMeter.charge]
  by_cases h : n < amount <;> simp [h, Functor.map, Except.map]

/-- A charge of no state gas keeps the state gas meter. -/
@[simp] theorem chargeState_zero (meter : StateGasMeter) :
    GasMeter.chargeState meter 0 = .ok meter := rfl

/-- A refill of no state gas keeps the state gas meter. -/
@[simp] theorem refill_zero (meter : StateGasMeter) : GasMeter.refill meter 0 = meter := by
  simp [GasMeter.refill, StateGasMeter.refill]

/-- The gas left of the state gas meter of a counter is the counter. -/
@[simp] theorem gasLeft_start_zero (n : Nat) :
    GasMeter.gasLeft (StateGasMeter.start n 0) = n := rfl

/-- An exceptional halt commutes with the state gas meter of a counter. -/
@[simp] theorem exhaust_start_zero (n : Nat) :
    GasMeter.exhaust (StateGasMeter.start n 0) = StateGasMeter.start (GasMeter.exhaust n) 0 := rfl

/-- A revert commutes with the state gas meter of a counter: no spill comes back. -/
@[simp] theorem rollback_start_zero (n : Nat) :
    GasMeter.rollback (StateGasMeter.start n 0) = StateGasMeter.start (GasMeter.rollback n) 0 :=
  rfl

/-- Absorbing a child commutes with the state gas meter of a counter. -/
@[simp] theorem absorb_start_zero (n child : Nat) (succeeded : Bool) :
    GasMeter.absorb (StateGasMeter.start n 0) (StateGasMeter.start child 0) succeeded =
      StateGasMeter.start (GasMeter.absorb n child succeeded) 0 := by
  cases succeeded <;> rfl

/-- The state gas meter of a counter has no reservoir. -/
@[simp] theorem reservoir_start_zero (n : Nat) :
    GasMeter.reservoir (StateGasMeter.start n 0) = 0 := rfl

/-- Passing on the empty reservoir keeps the state gas meter of a counter. -/
@[simp] theorem drain_start_zero (n : Nat) :
    GasMeter.drain (StateGasMeter.start n 0) = StateGasMeter.start (GasMeter.drain n) 0 := rfl

/-- The credit of a message with no reservoir commutes with the state gas meter of a counter. -/
@[simp] theorem credit_start_zero (n gas : Nat) :
    GasMeter.credit (StateGasMeter.start n 0) gas 0 =
      StateGasMeter.start (GasMeter.credit n gas 0) 0 := rfl

end StateGasMeter

/-- One counter has no reservoir. -/
@[simp] theorem GasMeter.reservoir_nat (n : Nat) : GasMeter.reservoir n = 0 := rfl

/-- A charge of no state gas keeps a counter. -/
@[simp] theorem GasMeter.chargeState_nat_zero (n : Nat) : GasMeter.chargeState n 0 = .ok n := by
  change (if _ < _ then _ else _) = _
  simp

/-- The gas left of one counter is the counter. -/
@[simp] theorem GasMeter.gasLeft_nat (n : Nat) : GasMeter.gasLeft n = n := rfl

end EthLib.Execution.Evm
