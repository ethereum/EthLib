module

public import EthLib.Base.Proofs.Except
public import EthLib.Execution.Evm.Interpreter
public import EthLib.Execution.Proofs.Evm.Instructions.Storage

/-!
# Proofs: the parts of an instruction commute with a state gas meter that holds a counter

A state gas meter of [EIP-8037][eip8037] can hold a counter as its execution gas left.

It keeps its reservoir, with no state gas drawn from its gas left.

Every meter operation that moves no state gas commutes with it.

Up to BPO5, no instruction moves state gas, so each one that sends no message commutes too.

From Glamsterdam, each one but SSTORE and SELFDESTRUCT commutes.

[eip8037]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#transaction-level-gas-accounting-reservoir-model
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Bytes32 Fork U256)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork}

/-! ## A state gas meter that holds a counter -/

/-- The meter `base` with `gas` execution gas left and no state gas drawn from it.

Its baseline is its reservoir, so an exceptional halt leaves its reservoir as it is. -/
def StateGasMeter.holding (base : StateGasMeter) (gas : Nat) : StateGasMeter :=
  { base with gasLeft := gas, spill := 0, baseline := base.reservoir }

/-- A charge of execution gas commutes with a meter that holds a counter. -/
theorem StateGasMeter.charge_holding (base : StateGasMeter) (n amount : Nat) :
    GasMeter.charge (base.holding n) amount = base.holding <$> GasMeter.charge n amount := by
  change StateGasMeter.charge _ _ = _
  simp only [StateGasMeter.charge, StateGasMeter.holding, GasMeter.charge]
  by_cases h : n < amount <;> simp [h, Functor.map, Except.map, StateGasMeter.holding]

/-- A meter that holds a counter has the counter as its gas left. -/
@[simp] theorem StateGasMeter.gasLeft_holding (base : StateGasMeter) (n : Nat) :
    GasMeter.gasLeft (base.holding n) = n := rfl

/-- The frame `evm` under the meter `base` that holds its counter. -/
def Evm.onMeter (base : StateGasMeter) (evm : Evm fork Nat) : Evm fork StateGasMeter :=
  Logic.withStateGas evm (base.holding evm.gas)

/-- With no reservoir, the meter of a counter is a meter that holds it. -/
theorem Evm.toStateGasMeter_eq_onMeter (e : Evm fork Nat) :
    e.toStateGasMeter = e.onMeter (StateGasMeter.start 0 0) := by
  cases e; rfl

/-- A frame built with a meter that holds a counter is the frame of that counter, under it. -/
theorem Evm.mk_onMeter (base : StateGasMeter)
    -- The fields of the frame, with the counter `n` in place of the meter.
    (pc : Nat) (stack : Stack) (memory code : ByteArray)
    (flags : Array Bool) (n : Nat) (running : Bool) (message : Message fork)
    (output returnData : ByteArray) (state : TransactionState) (substate : Substate)
    (error : Option EvmError) :
    -- The frame with the meter `base` that holds `n` is the frame with `n`, under `base`.
    (Evm.mk pc stack memory code flags (base.holding n) running message output returnData state
      substate error) =
    (Evm.mk pc stack memory code flags n running message output returnData state substate
      error).onMeter base := rfl

section Fields

variable (base : StateGasMeter) (e : Evm fork Nat)

/-- The frame under a meter holds that meter with its counter. -/
@[simp] theorem Evm.gas_onMeter : (e.onMeter base).gas = base.holding e.gas := rfl
/-- The frame under a meter keeps the program counter. -/
@[simp] theorem Evm.pc_onMeter : (e.onMeter base).pc = e.pc := rfl
/-- The frame under a meter keeps the stack. -/
@[simp] theorem Evm.stack_onMeter : (e.onMeter base).stack = e.stack := rfl
/-- The frame under a meter keeps the memory. -/
@[simp] theorem Evm.memory_onMeter : (e.onMeter base).memory = e.memory := rfl
/-- The frame under a meter keeps the code. -/
@[simp] theorem Evm.code_onMeter : (e.onMeter base).code = e.code := rfl
/-- The frame under a meter keeps the valid jump destinations. -/
@[simp] theorem Evm.validJumpDestinations_onMeter :
    (e.onMeter base).validJumpDestinations = e.validJumpDestinations := rfl
/-- The frame under a meter keeps the running flag. -/
@[simp] theorem Evm.running_onMeter : (e.onMeter base).running = e.running := rfl
/-- The frame under a meter keeps the message. -/
@[simp] theorem Evm.message_onMeter : (e.onMeter base).message = e.message := rfl
/-- The frame under a meter keeps the output. -/
@[simp] theorem Evm.output_onMeter : (e.onMeter base).output = e.output := rfl
/-- The frame under a meter keeps the return data. -/
@[simp] theorem Evm.returnData_onMeter : (e.onMeter base).returnData = e.returnData := rfl
/-- The frame under a meter keeps the state. -/
@[simp] theorem Evm.state_onMeter : (e.onMeter base).state = e.state := rfl
/-- The frame under a meter keeps the substate. -/
@[simp] theorem Evm.substate_onMeter : (e.onMeter base).substate = e.substate := rfl
/-- The frame under a meter keeps the error. -/
@[simp] theorem Evm.error_onMeter : (e.onMeter base).error = e.error := rfl

end Fields

/-! ## The parts of an instruction -/

section Parts

variable (base : StateGasMeter) (e : Evm fork Nat)

/-- A pop commutes with the frame under a meter. -/
theorem popWord_onMeter :
    popWord (e.onMeter base) = (fun p => (p.1, p.2.onMeter base)) <$> popWord e := by
  unfold popWord
  simp only [Evm.stack_onMeter]
  cases e.stack.pop <;> rfl

/-- A push commutes with the frame under a meter. -/
theorem pushWord_onMeter (x : U256) :
    pushWord (e.onMeter base) x = Evm.onMeter base <$> pushWord e x := by
  unfold pushWord
  simp only [Evm.stack_onMeter]
  cases e.stack.push x <;> rfl

/-- A charge of execution gas commutes with the frame under a meter. -/
theorem chargeGas_onMeter (amount : Nat) :
    chargeGas (e.onMeter base) amount = Evm.onMeter base <$> chargeGas e amount := by
  unfold chargeGas
  simp only [Evm.gas_onMeter, StateGasMeter.charge_holding]
  cases GasMeter.charge e.gas amount <;> rfl

/-- An exceptional halt commutes with the frame under a meter: its reservoir is its baseline. -/
theorem exceptionalHalt_onMeter (err : EvmError) :
    exceptionalHalt (e.onMeter base) err = (exceptionalHalt e err).onMeter base := by
  cases e; rfl

/-- A move of the program counter commutes with the frame under a meter. -/
theorem advance_onMeter (n : Nat) : advance (e.onMeter base) n = (advance e n).onMeter base := by
  cases e; rfl

/-- A record of a read of an account commutes with the frame under a meter. -/
theorem recordAccountRead_onMeter (address : Address) :
    recordAccountRead (e.onMeter base) address = (recordAccountRead e address).onMeter base := by
  cases e; rfl

/-- A record of a read of a slot commutes with the frame under a meter. -/
theorem recordStorageRead_onMeter (address : Address) (key : Bytes32) :
    recordStorageRead (e.onMeter base) address key =
      (recordStorageRead e address key).onMeter base := by
  cases e; rfl

/-- A check of the gas left reads the same gas left on the frame under a meter. -/
theorem checkGas_onMeter (amount : Nat) : checkGas (e.onMeter base) amount = checkGas e amount := by
  cases e; rfl

/-- A charge of a price and of the growth of memory commutes with the frame under a meter. -/
theorem chargeGasAndMemory_onMeter (cost : Nat) (ranges : List (U256 × U256)) :
    chargeGasAndMemory (e.onMeter base) cost ranges =
      Evm.onMeter base <$> chargeGasAndMemory e cost ranges := by
  unfold chargeGasAndMemory
  simp only [Evm.memory_onMeter, chargeGas_onMeter]
  cases chargeGas e _ <;> rfl

/-- An access to an address commutes with the frame under a meter. -/
theorem accessAddress_onMeter (address : Address) :
    accessAddress (e.onMeter base) address =
      ((accessAddress e address).1, (accessAddress e address).2.onMeter base) := by
  cases e; unfold accessAddress; split <;> rfl

/-- An access to a slot commutes with the frame under a meter. -/
theorem accessStorageKey_onMeter (address : Address) (key : Bytes32) :
    accessStorageKey (e.onMeter base) address key =
      ((accessStorageKey e address key).1, (accessStorageKey e address key).2.onMeter base) := by
  cases e; unfold accessStorageKey; split <;> rfl

/-- A pop of topics commutes with the frame under a meter. -/
theorem popTopics_onMeter (n : Nat) :
    popTopics (e.onMeter base) n = (fun p => (p.1, p.2.onMeter base)) <$> popTopics e n := by
  induction n generalizing e with
  | zero => rfl
  | succ k ih =>
    simp only [popTopics, popWord_onMeter]
    cases popWord e with
    | error => rfl
    | ok p =>
      simp only [Base.map_ok, Base.ok_bind, ih]
      cases popTopics p.2 k <;> rfl

/-- The rest of an instruction that keeps its reads commutes with the frame under a meter. -/
theorem keepReads_onMeter
    {high : Except EvmError (Evm fork StateGasMeter)} {low : Except EvmError (Evm fork Nat)}
    -- The rest on the frame under the meter is the rest under the meter.
    (h : high = Evm.onMeter base <$> low) :
    keepReads (e.onMeter base) id high = Evm.onMeter base <$> keepReads e id low := by
  subst h
  unfold keepReads
  cases low with
  | error err =>
    by_cases aborts : err.aborts <;>
      simp [aborts, Functor.map, Except.map, exceptionalHalt_onMeter]
  | ok a => rfl

end Parts

/-! ## The parts of an instruction, with no reservoir -/

-- The steps of a message rewrite with these forms of the parts above.

section Converted

variable (e : Evm fork Nat)

/-- A pop commutes with the conversion of the frame. -/
theorem popWord_toStateGasMeter :
    popWord e.toStateGasMeter = (fun p => (p.1, p.2.toStateGasMeter)) <$> popWord e :=
  popWord_onMeter (StateGasMeter.start 0 0) e

/-- A push commutes with the conversion of the frame. -/
theorem pushWord_toStateGasMeter (x : U256) :
    pushWord e.toStateGasMeter x = Evm.toStateGasMeter <$> pushWord e x :=
  pushWord_onMeter (StateGasMeter.start 0 0) e x

/-- A charge of execution gas commutes with the conversion of the frame. -/
theorem chargeGas_toStateGasMeter (amount : Nat) :
    chargeGas e.toStateGasMeter amount = Evm.toStateGasMeter <$> chargeGas e amount :=
  chargeGas_onMeter (StateGasMeter.start 0 0) e amount

/-- An exceptional halt commutes with the conversion of the frame. -/
theorem exceptionalHalt_toStateGasMeter (err : EvmError) :
    exceptionalHalt e.toStateGasMeter err = (exceptionalHalt e err).toStateGasMeter :=
  exceptionalHalt_onMeter (StateGasMeter.start 0 0) e err

/-- A move of the program counter commutes with the conversion of the frame. -/
theorem advance_toStateGasMeter (n : Nat) :
    advance e.toStateGasMeter n = (advance e n).toStateGasMeter :=
  advance_onMeter (StateGasMeter.start 0 0) e n

/-- A record of a read of an account commutes with the conversion of the frame. -/
theorem recordAccountRead_toStateGasMeter (address : Address) :
    recordAccountRead e.toStateGasMeter address =
      (recordAccountRead e address).toStateGasMeter :=
  recordAccountRead_onMeter (StateGasMeter.start 0 0) e address

/-- A record of a read of a slot commutes with the conversion of the frame. -/
theorem recordStorageRead_toStateGasMeter (address : Address) (key : Bytes32) :
    recordStorageRead e.toStateGasMeter address key =
      (recordStorageRead e address key).toStateGasMeter :=
  recordStorageRead_onMeter (StateGasMeter.start 0 0) e address key

/-- A check of the gas left reads the same gas left on the converted frame. -/
theorem checkGas_toStateGasMeter (amount : Nat) :
    checkGas e.toStateGasMeter amount = checkGas e amount :=
  checkGas_onMeter (StateGasMeter.start 0 0) e amount

/-- A charge of a price and of the growth of memory commutes with the conversion of the frame. -/
theorem chargeGasAndMemory_toStateGasMeter (cost : Nat) (ranges : List (U256 × U256)) :
    chargeGasAndMemory e.toStateGasMeter cost ranges =
      Evm.toStateGasMeter <$> chargeGasAndMemory e cost ranges :=
  chargeGasAndMemory_onMeter (StateGasMeter.start 0 0) e cost ranges

/-- An access to an address commutes with the conversion of the frame. -/
theorem accessAddress_toStateGasMeter (address : Address) :
    accessAddress e.toStateGasMeter address =
      ((accessAddress e address).1, (accessAddress e address).2.toStateGasMeter) :=
  accessAddress_onMeter (StateGasMeter.start 0 0) e address

/-- An access to a slot commutes with the conversion of the frame. -/
theorem accessStorageKey_toStateGasMeter (address : Address) (key : Bytes32) :
    accessStorageKey e.toStateGasMeter address key =
      ((accessStorageKey e address key).1, (accessStorageKey e address key).2.toStateGasMeter) :=
  accessStorageKey_onMeter (StateGasMeter.start 0 0) e address key

/-- A pop of topics commutes with the conversion of the frame. -/
theorem popTopics_toStateGasMeter (n : Nat) :
    popTopics e.toStateGasMeter n = (fun p => (p.1, p.2.toStateGasMeter)) <$> popTopics e n :=
  popTopics_onMeter (StateGasMeter.start 0 0) e n

/-- The rest of an instruction that keeps its reads commutes with the conversion of the frame. -/
theorem keepReads_toStateGasMeter
    {high : Except EvmError (Evm fork StateGasMeter)} {low : Except EvmError (Evm fork Nat)}
    -- The rest on the converted frame is the converted rest.
    (h : high = Evm.toStateGasMeter <$> low) :
    keepReads e.toStateGasMeter id high = Evm.toStateGasMeter <$> keepReads e id low :=
  keepReads_onMeter (StateGasMeter.start 0 0) e h

end Converted

/-! ## Charges and refills of no state gas -/

/-- A charge of no state gas keeps a frame of the state gas meter. -/
theorem chargeStateGas_stateGasMeter_zero (e : Evm fork StateGasMeter) :
    chargeStateGas e 0 = .ok e := rfl

/-- A charge of no state gas keeps a frame of one counter. -/
theorem chargeStateGas_nat_zero (e : Evm fork Nat) : chargeStateGas e 0 = .ok e := by
  unfold chargeStateGas
  simp only [GasMeter.chargeState_nat_zero]
  rfl

/-- A refill of no state gas keeps a frame of the state gas meter. -/
theorem refillStateGas_stateGasMeter_zero (e : Evm fork StateGasMeter) :
    refillStateGas e 0 = e := by
  cases e; simp [refillStateGas]

/-- A refill keeps a frame of one counter. -/
theorem refillStateGas_nat (e : Evm fork Nat) (amount : Nat) : refillStateGas e amount = e := rfl

/-- A refill of no state gas for a slot keeps a frame of the state gas meter. -/
theorem refillSlotStateGas_stateGasMeter_zero (e : Evm fork StateGasMeter) (address : Address)
    (key : Bytes32) : refillSlotStateGas e address key 0 = e := by
  unfold refillSlotStateGas
  split
  · exact refillStateGas_stateGasMeter_zero e
  · rfl

/-- A refill of no state gas for a slot keeps a frame of one counter. -/
theorem refillSlotStateGas_nat_zero (e : Evm fork Nat) (address : Address) (key : Bytes32) :
    refillSlotStateGas e address key 0 = e := by
  unfold refillSlotStateGas
  split <;> rfl

/-- A charge of no state gas for a slot is a charge of no state gas. -/
theorem chargeSlotStateGas_zero {Meter : Type} [GasMeter Meter] (e : Evm fork Meter)
    (address : Address) (key : Bytes32) :
    chargeSlotStateGas e address key 0 = chargeStateGas e 0 := by
  unfold chargeSlotStateGas
  cases chargeStateGas e 0 with
  | error => rfl
  | ok mid =>
    show (match mid.message.txEnv.frame with
      | some view => if 0 = 0 then pure mid else _
      | none => pure mid) = Except.ok mid
    split <;> rfl

/-! ## The amounts of state gas up to BPO5 -/

/-- Up to BPO5, SSTORE pays no state gas. -/
theorem sstoreStateGas_eq_zero_of_lt_glamsterdam (h : fork < .glamsterdam)
    (original current new : U256) :
    sstoreStateGas fork original current new = 0 := by
  have pre : ¬fork ≥ .glamsterdam := Nat.not_le_of_lt h
  simp [sstoreStateGas_eq, pre]

/-- Up to BPO5, SSTORE refills no state gas. -/
theorem sstoreStateRefill_eq_zero_of_lt_glamsterdam (h : fork < .glamsterdam)
    (original current new : U256) : sstoreStateRefill fork original current new = 0 := by
  have pre : ¬fork ≥ .glamsterdam := Nat.not_le_of_lt h
  simp [sstoreStateRefill_eq, pre]

/-- Push the meter out of the parts of an instruction, for a meter that holds a counter. -/
scoped macro "to_state_gas_meter_simp" : tactic => `(tactic| simp [Evm.mk_start_zero,
  Evm.mk_onMeter, popWord_onMeter, pushWord_onMeter, chargeGas_onMeter, chargeGasAndMemory_onMeter,
  advance_onMeter, recordAccountRead_onMeter, recordStorageRead_onMeter, checkGas_onMeter,
  exceptionalHalt_onMeter, accessAddress_onMeter, accessStorageKey_onMeter, popTopics_onMeter,
  popWord_toStateGasMeter, pushWord_toStateGasMeter, chargeGas_toStateGasMeter,
  chargeGasAndMemory_toStateGasMeter,
  advance_toStateGasMeter, recordAccountRead_toStateGasMeter, recordStorageRead_toStateGasMeter,
  checkGas_toStateGasMeter, exceptionalHalt_toStateGasMeter, accessAddress_toStateGasMeter,
  accessStorageKey_toStateGasMeter, popTopics_toStateGasMeter, readFrame, readNumber,
  bind_map_left, map_bind, Base.map_ok, Base.ok_bind, Base.map_error, Base.pure_eq_ok,
  Base.throw_eq_error, Base.error_bind, chargeStateGas_stateGasMeter_zero,
  chargeStateGas_nat_zero, refillStateGas_stateGasMeter_zero, refillStateGas_nat,
  refillSlotStateGas_stateGasMeter_zero, refillSlotStateGas_nat_zero, chargeSlotStateGas_zero])

/-- Prove that an unfolded instruction commutes with the meter, for a meter that holds a counter. -/
scoped macro "to_state_gas_meter_step" : tactic => `(tactic| (repeat' (first
  | to_state_gas_meter_simp
  | (refine keepReads_onMeter _ _ ?_)
  | (refine keepReads_toStateGasMeter _ ?_)
  | (refine bind_congr fun _ => ?_)
  | (split <;> try simp only [*, ↓reduceIte, Bool.false_eq_true]))))

/-! ## The instructions that send no message -/

/-- A run of one counter and a run of the state gas meter agree under the meter `base`. -/
def CommutesWithStateGasMeter (base : StateGasMeter)
    (runNat : Evm fork Nat → Except EvmError (Evm fork Nat))
    (runState : Evm fork StateGasMeter → Except EvmError (Evm fork StateGasMeter)) : Prop :=
  ∀ e, runState (e.onMeter base) = Evm.onMeter base <$> runNat e

/-- Both instructions are missing, or both are present and agree under the meter `base`. -/
def OptionCommutesWithStateGasMeter (base : StateGasMeter)
    (runNat : Option (Evm fork Nat → Except EvmError (Evm fork Nat)))
    (runState : Option (Evm fork StateGasMeter → Except EvmError (Evm fork StateGasMeter))) :
    Prop :=
  match runNat, runState with
  | none, none => True
  | some x, some y => CommutesWithStateGasMeter base x y
  | _, _ => False

/-- The first present instruction of two agreeing pairs agrees too. -/
private theorem OptionCommutesWithStateGasMeter.orElse {base : StateGasMeter}
    {a a' : Option (Evm fork Nat → Except EvmError (Evm fork Nat))}
    {b b' : Option (Evm fork StateGasMeter → Except EvmError (Evm fork StateGasMeter))}
    (h : OptionCommutesWithStateGasMeter base a b)
    (h' : OptionCommutesWithStateGasMeter base a' b') :
    OptionCommutesWithStateGasMeter base (a <|> a') (b <|> b') := by
  cases a <;> cases b <;>
    simp_all [OptionCommutesWithStateGasMeter, HOrElse.hOrElse, OrElse.orElse, Option.orElse]

/-- A branch on one condition between two agreeing pairs of instructions agrees too. -/
private theorem OptionCommutesWithStateGasMeter.ite {base : StateGasMeter} {c : Prop} [Decidable c]
    {a a' : Option (Evm fork Nat → Except EvmError (Evm fork Nat))}
    {b b' : Option (Evm fork StateGasMeter → Except EvmError (Evm fork StateGasMeter))}
    (h : c → OptionCommutesWithStateGasMeter base a b)
    (h' : ¬c → OptionCommutesWithStateGasMeter base a' b') :
    OptionCommutesWithStateGasMeter base (if c then a else a') (if c then b else b') := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact h hc
  · simp only [hc, ↓reduceIte]; exact h' hc

/-- A dependent branch on one condition between two agreeing pairs of instructions agrees too. -/
private theorem OptionCommutesWithStateGasMeter.dite {base : StateGasMeter} {c : Prop}
    [Decidable c]
    -- The instructions under one counter when the condition holds.
    {a : c → Option (Evm fork Nat → Except EvmError (Evm fork Nat))}
    -- The instructions under one counter when the condition fails.
    {a' : ¬c → Option (Evm fork Nat → Except EvmError (Evm fork Nat))}
    -- The instructions under the state gas meter when the condition holds.
    {b : c → Option (Evm fork StateGasMeter → Except EvmError (Evm fork StateGasMeter))}
    -- The instructions under the state gas meter when the condition fails.
    {b' : ¬c → Option (Evm fork StateGasMeter → Except EvmError (Evm fork StateGasMeter))}
    -- The two pairs agree when the condition holds.
    (h : ∀ hc, OptionCommutesWithStateGasMeter base (a hc) (b hc))
    -- The two pairs agree when it fails.
    (h' : ∀ hc, OptionCommutesWithStateGasMeter base (a' hc) (b' hc)) :
    -- The branches agree.
    OptionCommutesWithStateGasMeter base (if hc : c then a hc else a' hc)
      (if hc : c then b hc else b' hc) := by
  by_cases hc : c
  · simp only [hc, ↓reduceDIte]; exact h hc
  · simp only [hc, ↓reduceDIte]; exact h' hc

section Steps

variable (base : StateGasMeter) (e : Evm fork Nat)

/-- A one-operand instruction of the stack commutes with the frame under a meter. -/
theorem unaryOp_onMeter (c : Nat) (f : U256 → U256) :
    unaryOp c f (e.onMeter base) = Evm.onMeter base <$> unaryOp c f e := by
  unfold unaryOp; to_state_gas_meter_step
/-- A two-operand instruction of the stack commutes with the frame under a meter. -/
theorem binaryOp_onMeter (c : Nat) (f : U256 → U256 → U256) :
    binaryOp c f (e.onMeter base) = Evm.onMeter base <$> binaryOp c f e := by
  unfold binaryOp; to_state_gas_meter_step
/-- A three-operand instruction of the stack commutes with the frame under a meter. -/
theorem ternaryOp_onMeter (c : Nat) (f : U256 → U256 → U256 → U256) :
    ternaryOp c f (e.onMeter base) = Evm.onMeter base <$> ternaryOp c f e := by
  unfold ternaryOp; to_state_gas_meter_step
/-- EXP commutes with the frame under a meter. -/
theorem expStep_onMeter :
    expStep fork (e.onMeter base) = Evm.onMeter base <$> expStep fork e := by
  unfold expStep; to_state_gas_meter_step
/-- KECCAK256 commutes with the frame under a meter. -/
theorem keccak256Step_onMeter :
    keccak256Step (e.onMeter base) = Evm.onMeter base <$> keccak256Step e := by
  unfold keccak256Step; to_state_gas_meter_step
/-- POP commutes with the frame under a meter. -/
theorem popStep_onMeter :
    popStep (e.onMeter base) = Evm.onMeter base <$> popStep e := by
  unfold popStep; to_state_gas_meter_step
/-- A PUSH instruction commutes with the frame under a meter. -/
theorem pushN_onMeter (n : Fin 33) :
    pushN n (e.onMeter base) = Evm.onMeter base <$> pushN n e := by
  unfold pushN; to_state_gas_meter_step
/-- A DUP instruction commutes with the frame under a meter. -/
theorem dupN_onMeter (n : Fin 16) :
    dupN n (e.onMeter base) = Evm.onMeter base <$> dupN n e := by
  unfold dupN; to_state_gas_meter_step
/-- A SWAP instruction commutes with the frame under a meter. -/
theorem swapN_onMeter (n : Fin 16) :
    swapN n (e.onMeter base) = Evm.onMeter base <$> swapN n e := by
  unfold swapN; to_state_gas_meter_step
/-- DUPN commutes with the frame under a meter. -/
theorem dupnStep_onMeter :
    dupnStep (e.onMeter base) = Evm.onMeter base <$> dupnStep e := by
  unfold dupnStep; to_state_gas_meter_step
/-- SWAPN commutes with the frame under a meter. -/
theorem swapnStep_onMeter :
    swapnStep (e.onMeter base) = Evm.onMeter base <$> swapnStep e := by
  unfold swapnStep; to_state_gas_meter_step
/-- EXCHANGE commutes with the frame under a meter. -/
theorem exchangeStep_onMeter :
    exchangeStep (e.onMeter base) = Evm.onMeter base <$> exchangeStep e := by
  unfold exchangeStep; to_state_gas_meter_step
/-- STOP commutes with the frame under a meter. -/
theorem stopStep_onMeter :
    stopStep (e.onMeter base) = Evm.onMeter base <$> stopStep e := by
  unfold stopStep; to_state_gas_meter_step
/-- JUMP commutes with the frame under a meter. -/
theorem jumpStep_onMeter :
    jumpStep (e.onMeter base) = Evm.onMeter base <$> jumpStep e := by
  unfold jumpStep; to_state_gas_meter_step
/-- JUMPI commutes with the frame under a meter. -/
theorem jumpiStep_onMeter :
    jumpiStep (e.onMeter base) = Evm.onMeter base <$> jumpiStep e := by
  unfold jumpiStep; to_state_gas_meter_step
/-- JUMPDEST commutes with the frame under a meter. -/
theorem jumpdestStep_onMeter :
    jumpdestStep (e.onMeter base) = Evm.onMeter base <$> jumpdestStep e := by
  unfold jumpdestStep; to_state_gas_meter_step
/-- MLOAD commutes with the frame under a meter. -/
theorem mloadStep_onMeter :
    mloadStep (e.onMeter base) = Evm.onMeter base <$> mloadStep e := by
  unfold mloadStep; to_state_gas_meter_step
/-- MSTORE commutes with the frame under a meter. -/
theorem mstoreStep_onMeter :
    mstoreStep (e.onMeter base) = Evm.onMeter base <$> mstoreStep e := by
  unfold mstoreStep; to_state_gas_meter_step
/-- MSTORE8 commutes with the frame under a meter. -/
theorem mstore8Step_onMeter :
    mstore8Step (e.onMeter base) = Evm.onMeter base <$> mstore8Step e := by
  unfold mstore8Step; to_state_gas_meter_step
/-- MCOPY commutes with the frame under a meter. -/
theorem mcopyStep_onMeter :
    mcopyStep (e.onMeter base) = Evm.onMeter base <$> mcopyStep e := by
  unfold mcopyStep; to_state_gas_meter_step
/-- CALLDATALOAD commutes with the frame under a meter. -/
theorem calldataloadStep_onMeter :
    calldataloadStep (e.onMeter base) = Evm.onMeter base <$> calldataloadStep e := by
  unfold calldataloadStep; to_state_gas_meter_step
/-- A copy to memory commutes with the frame under a meter. -/
theorem copyToMemory_onMeter (offset : Nat) (source : ByteArray) :
    copyToMemory offset source (e.onMeter base) =
      Evm.onMeter base <$> copyToMemory offset source e := by
  unfold copyToMemory; to_state_gas_meter_step
/-- RETURNDATACOPY commutes with the frame under a meter. -/
theorem returndatacopyStep_onMeter :
    returndatacopyStep (e.onMeter base) = Evm.onMeter base <$> returndatacopyStep e := by
  unfold returndatacopyStep; to_state_gas_meter_step
/-- A halt with output commutes with the frame under a meter. -/
theorem haltWithOutput_onMeter :
    haltWithOutput (e.onMeter base) = Evm.onMeter base <$> haltWithOutput e := by
  unfold haltWithOutput; to_state_gas_meter_step
/-- RETURN commutes with the frame under a meter. -/
theorem returnStep_onMeter :
    returnStep (e.onMeter base) = Evm.onMeter base <$> returnStep e :=
  haltWithOutput_onMeter base e
/-- REVERT commutes with the frame under a meter. -/
theorem revertStep_onMeter :
    revertStep (e.onMeter base) = Evm.onMeter base <$> revertStep e := by
  unfold revertStep
  simp only [haltWithOutput_onMeter, bind_map_left, map_bind]
  to_state_gas_meter_step
/-- BLOCKHASH commutes with the frame under a meter. -/
theorem blockhashStep_onMeter :
    blockhashStep (e.onMeter base) = Evm.onMeter base <$> blockhashStep e := by
  unfold blockhashStep; to_state_gas_meter_step
/-- BLOBHASH commutes with the frame under a meter. -/
theorem blobhashStep_onMeter (h : .dencun ≤ fork) :
    blobhashStep h (e.onMeter base) = Evm.onMeter base <$> blobhashStep h e := by
  unfold blobhashStep; to_state_gas_meter_step
/-- BALANCE commutes with the frame under a meter. -/
theorem balanceStep_onMeter :
    balanceStep (e.onMeter base) = Evm.onMeter base <$> balanceStep e := by
  unfold balanceStep; to_state_gas_meter_step
/-- EXTCODESIZE commutes with the frame under a meter. -/
theorem extcodesizeStep_onMeter :
    extcodesizeStep (e.onMeter base) = Evm.onMeter base <$> extcodesizeStep e := by
  unfold extcodesizeStep; to_state_gas_meter_step
/-- EXTCODECOPY commutes with the frame under a meter. -/
theorem extcodecopyStep_onMeter :
    extcodecopyStep (e.onMeter base) = Evm.onMeter base <$> extcodecopyStep e := by
  unfold extcodecopyStep; to_state_gas_meter_step
/-- EXTCODEHASH commutes with the frame under a meter. -/
theorem extcodehashStep_onMeter :
    extcodehashStep (e.onMeter base) = Evm.onMeter base <$> extcodehashStep e := by
  unfold extcodehashStep; to_state_gas_meter_step
/-- SLOAD commutes with the frame under a meter. -/
theorem sloadStep_onMeter :
    sloadStep (e.onMeter base) = Evm.onMeter base <$> sloadStep e := by
  unfold sloadStep; to_state_gas_meter_step
/-- TLOAD commutes with the frame under a meter. -/
theorem tloadStep_onMeter :
    tloadStep (e.onMeter base) = Evm.onMeter base <$> tloadStep e := by
  unfold tloadStep; to_state_gas_meter_step
/-- TSTORE commutes with the frame under a meter. -/
theorem tstoreStep_onMeter :
    tstoreStep (e.onMeter base) = Evm.onMeter base <$> tstoreStep e := by
  unfold tstoreStep; to_state_gas_meter_step
/-- VOUCH commutes with the frame under a meter. -/
theorem vouchStep_onMeter :
    vouchStep (e.onMeter base) = Evm.onMeter base <$> vouchStep e := by
  unfold vouchStep; to_state_gas_meter_step
/-- SETSELFDELEGATE commutes with the frame under a meter. -/
theorem setselfdelegateStep_onMeter :
    setselfdelegateStep fork (e.onMeter base) =
      Evm.onMeter base <$> setselfdelegateStep fork e := by
  unfold setselfdelegateStep; to_state_gas_meter_simp
  split
  · rfl
  simp only [map_bind]
  refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => ?_
  split
  · rfl
  split
  · rfl
  simp only [map_bind]
  rfl
/-- FRAMEDATALOAD commutes with the frame under a meter. -/
theorem framedataloadStep_onMeter :
    framedataloadStep (e.onMeter base) = Evm.onMeter base <$> framedataloadStep e := by
  unfold framedataloadStep; to_state_gas_meter_step
/-- A copy of frame data commutes with the frame under a meter. -/
theorem frameCopy_onMeter (cost : Nat) (source : FrameView → U256 → Option ByteArray) :
    frameCopy cost source (e.onMeter base) = Evm.onMeter base <$> frameCopy cost source e := by
  unfold frameCopy; to_state_gas_meter_step
/-- FRAMEPARAM commutes with the frame under a meter. -/
theorem frameparamStep_onMeter :
    frameparamStep (e.onMeter base) = Evm.onMeter base <$> frameparamStep e := by
  unfold frameparamStep; to_state_gas_meter_step
/-- HASCLAIM commutes with the frame under a meter. -/
theorem hasclaimStep_onMeter :
    hasclaimStep (e.onMeter base) = Evm.onMeter base <$> hasclaimStep e := by
  unfold hasclaimStep; to_state_gas_meter_step
/-- A LOG instruction commutes with the frame under a meter. -/
theorem logStep_onMeter (n : Nat) :
    logStep n (e.onMeter base) = Evm.onMeter base <$> logStep n e := by
  unfold logStep; to_state_gas_meter_step
/-- Up to BPO5, SSTORE commutes with the frame under a meter: it moves no state gas. -/
theorem sstoreStep_onMeter (h : fork < .glamsterdam) :
    sstoreStep (e.onMeter base) = Evm.onMeter base <$> sstoreStep e := by
  have pre : ¬fork ≥ .glamsterdam := Nat.not_le_of_lt h
  unfold sstoreStep
  simp only [sstoreStateGas_eq_zero_of_lt_glamsterdam h,
    sstoreStateRefill_eq_zero_of_lt_glamsterdam h, pre, false_and, ↓reduceIte]
  to_state_gas_meter_step
/-- Up to BPO5, SELFDESTRUCT commutes with the frame under a meter: it pays no state gas. -/
theorem selfdestructStep_onMeter (h : fork < .glamsterdam) :
    selfdestructStep fork (e.onMeter base) = Evm.onMeter base <$> selfdestructStep fork e := by
  have pre : ¬fork ≥ .glamsterdam := Nat.not_le_of_lt h
  unfold selfdestructStep finishSelfdestruct selfdestructStateGas
  simp only [pre, false_and, ↓reduceIte]
  to_state_gas_meter_step

end Steps

/-- Close the agreement of one instruction by the lemma of its step. -/
local macro "commutes_step" : tactic => `(tactic| (intro e; (try dsimp only); first
  | (simp only [unaryOp_onMeter, binaryOp_onMeter, ternaryOp_onMeter,
      expStep_onMeter, keccak256Step_onMeter, popStep_onMeter,
      pushN_onMeter, dupN_onMeter, swapN_onMeter,
      dupnStep_onMeter, swapnStep_onMeter, exchangeStep_onMeter,
      stopStep_onMeter, jumpStep_onMeter, jumpiStep_onMeter,
      jumpdestStep_onMeter, mloadStep_onMeter, mstoreStep_onMeter,
      mstore8Step_onMeter, mcopyStep_onMeter, calldataloadStep_onMeter,
      copyToMemory_onMeter, returndatacopyStep_onMeter,
      returnStep_onMeter, revertStep_onMeter, blockhashStep_onMeter,
      blobhashStep_onMeter, balanceStep_onMeter,
      extcodesizeStep_onMeter, extcodecopyStep_onMeter,
      extcodehashStep_onMeter, sloadStep_onMeter, tloadStep_onMeter,
      tstoreStep_onMeter, vouchStep_onMeter, setselfdelegateStep_onMeter, logStep_onMeter,
      Evm.message_onMeter,
      Evm.code_onMeter]; done)
  | to_state_gas_meter_step))

/-- Split the branches of a table on the fork, then close each pair of instructions. -/
local macro "commutes_table" : tactic => `(tactic| ((repeat (first
    | refine OptionCommutesWithStateGasMeter.ite (fun _ => ?_) (fun _ => ?_)
    | refine OptionCommutesWithStateGasMeter.dite (fun _ => ?_) (fun _ => ?_))) <;>
  simp only [OptionCommutesWithStateGasMeter] <;> first | trivial | commutes_step))

/-- The instructions of the stack agree under the meter `base`. -/
theorem stackOnlyStep_commutesWithStateGasMeter (op : Op) (base : StateGasMeter) :
    OptionCommutesWithStateGasMeter base (stackOnlyStep fork op) (stackOnlyStep fork op) := by
  cases op <;> simp only [stackOnlyStep] <;> commutes_table

/-- The instructions of control flow agree under the meter `base`. -/
theorem controlFlowStep_commutesWithStateGasMeter (op : Op) (base : StateGasMeter) :
    OptionCommutesWithStateGasMeter base (controlFlowStep (fork := fork) op)
      (controlFlowStep op) := by
  cases op <;> simp only [controlFlowStep] <;> commutes_table

/-- The instructions of memory and data agree under the meter `base`. -/
theorem memoryDataStep_commutesWithStateGasMeter (op : Op) (base : StateGasMeter) :
    OptionCommutesWithStateGasMeter base (memoryDataStep (fork := fork) op)
      (memoryDataStep op) := by
  cases op <;> simp only [memoryDataStep] <;> commutes_table

/-- RETURN and REVERT agree under the meter `base`. -/
theorem returnOpStep_commutesWithStateGasMeter (op : Op) (base : StateGasMeter) :
    OptionCommutesWithStateGasMeter base (returnOpStep fork op) (returnOpStep fork op) := by
  cases op <;> simp only [returnOpStep] <;> commutes_table

/-- The instructions of the environment agree under the meter `base`. -/
theorem environmentStep_commutesWithStateGasMeter (op : Op) (base : StateGasMeter) :
    OptionCommutesWithStateGasMeter base (environmentStep fork op) (environmentStep fork op) := by
  cases op <;> simp only [environmentStep] <;> commutes_table

/-- The instructions that read another account agree under the meter `base`. -/
theorem accountStep_commutesWithStateGasMeter (op : Op) (base : StateGasMeter) :
    OptionCommutesWithStateGasMeter base (accountStep fork op) (accountStep fork op) := by
  cases op <;> simp only [accountStep] <;> commutes_table

/-- The instructions of storage agree under the meter `base`, but SSTORE from Glamsterdam. -/
theorem storageStep_commutesWithStateGasMeter {op : Op}
    (h : fork < .glamsterdam ∨ op ≠ .sstore) (base : StateGasMeter) :
    OptionCommutesWithStateGasMeter base (storageStep (fork := fork) op) (storageStep op) := by
  cases op <;> simp only [storageStep, OptionCommutesWithStateGasMeter] <;> (try trivial)
  · exact sloadStep_onMeter base
  · exact fun e => sstoreStep_onMeter base e (h.resolve_right (by simp))

/-- The instructions of transient storage agree under the meter `base`. -/
theorem transientStorageStep_commutesWithStateGasMeter (op : Op) (base : StateGasMeter) :
    OptionCommutesWithStateGasMeter base (transientStorageStep fork op)
      (transientStorageStep fork op) := by
  cases op <;> simp only [transientStorageStep] <;> commutes_table

/-- The LOG instructions agree under the meter `base`. -/
theorem logOpStep_commutesWithStateGasMeter (op : Op) (base : StateGasMeter) :
    OptionCommutesWithStateGasMeter base (logOpStep (fork := fork) op) (logOpStep op) := by
  cases op <;> simp only [logOpStep] <;> commutes_table

/-- The SELFDESTRUCT table agrees under the meter `base`, but SELFDESTRUCT from Glamsterdam. -/
theorem selfdestructOpStep_commutesWithStateGasMeter {op : Op}
    (h : fork < .glamsterdam ∨ op ≠ .selfdestruct) (base : StateGasMeter) :
    OptionCommutesWithStateGasMeter base (selfdestructOpStep fork op)
      (selfdestructOpStep fork op) := by
  cases op <;> simp only [selfdestructOpStep, OptionCommutesWithStateGasMeter]
  exact fun e => selfdestructStep_onMeter base e (h.resolve_right (by simp))

/-- The instructions of frame transactions agree under the meter `base`, but APPROVE and TXPARAM.

From Hegotá, those two read the state gas pool of the meter. -/
theorem frameStep_commutesWithStateGasMeter {op : Op}
    (h : fork < .hegota ∨ op ≠ .approve ∧ op ≠ .txparam) (base : StateGasMeter) :
    OptionCommutesWithStateGasMeter base (frameStep fork op) (frameStep fork op) := by
  by_cases late : .hegota ≤ fork
  · have other := h.resolve_left (Nat.not_lt.mpr late)
    cases op <;> simp only [frameStep, late, ↓reduceIte, OptionCommutesWithStateGasMeter,
      CommutesWithStateGasMeter] <;> first
      | trivial
      | exact absurd rfl other.1
      | exact absurd rfl other.2
      | exact framedataloadStep_onMeter base
      | exact fun e => frameCopy_onMeter base e _ _
      | exact frameparamStep_onMeter base
      | exact hasclaimStep_onMeter base
  · simp only [frameStep, late, ↓reduceIte, OptionCommutesWithStateGasMeter]

/-- SETSELFDELEGATE agrees under the meter `base`. -/
theorem setselfdelegateOpStep_commutesWithStateGasMeter (op : Op) (base : StateGasMeter) :
    OptionCommutesWithStateGasMeter base (setselfdelegateOpStep fork op)
      (setselfdelegateOpStep fork op) := by
  cases op <;> simp only [setselfdelegateOpStep, OptionCommutesWithStateGasMeter]
  exact setselfdelegateStep_onMeter base

/-- Each instruction that sends no message agrees under the meter `base`.

From Glamsterdam, SSTORE and SELFDESTRUCT are left out: they move state gas.

APPROVE and TXPARAM are left out too: from Hegotá they read the state gas pool. -/
theorem instruction_commutesWithStateGasMeter {op : Op}
    (h : fork < .glamsterdam ∨ op ≠ .sstore ∧ op ≠ .selfdestruct ∧ op ≠ .approve ∧ op ≠ .txparam)
    (base : StateGasMeter) :
    OptionCommutesWithStateGasMeter base (instruction fork op) (instruction fork op) := by
  unfold instruction
  exact (stackOnlyStep_commutesWithStateGasMeter op base).orElse <|
    (controlFlowStep_commutesWithStateGasMeter op base).orElse <|
    (memoryDataStep_commutesWithStateGasMeter op base).orElse <|
    (returnOpStep_commutesWithStateGasMeter op base).orElse <|
    (environmentStep_commutesWithStateGasMeter op base).orElse <|
    (accountStep_commutesWithStateGasMeter op base).orElse <|
    (storageStep_commutesWithStateGasMeter (h.imp_right And.left) base).orElse <|
    (transientStorageStep_commutesWithStateGasMeter op base).orElse <|
    (logOpStep_commutesWithStateGasMeter op base).orElse <|
    (selfdestructOpStep_commutesWithStateGasMeter (h.imp_right fun h => h.2.1) base).orElse <|
    (frameStep_commutesWithStateGasMeter (h.imp
      (fun h => Nat.lt_of_lt_of_le h (by decide)) fun h => h.2.2) base).orElse
    (setselfdelegateOpStep_commutesWithStateGasMeter op base)

end EthLib.Execution.Evm
