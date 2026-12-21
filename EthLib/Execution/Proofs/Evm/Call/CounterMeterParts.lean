module

public import EthLib.Base.Proofs.Except
public import EthLib.Execution.Evm.Interpreter
public import EthLib.Execution.Proofs.Evm.Instructions.Storage

/-!
# Proofs: the parts of an instruction commute with the state gas meter of a counter

The state gas meter of [EIP-8037][eip8037] that starts with no reservoir holds only execution gas.

Every meter operation commutes with it, except a charge or a refill of state gas that is not 0.

Up to BPO5, those amounts are 0, so each instruction that sends no message commutes too.

[eip8037]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#transaction-level-gas-accounting-reservoir-model
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Bytes32 Fork U256)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork}

/-! ## The frame with the state gas meter -/

/-- The frame `evm`, with the state gas meter that holds its gas left and no reservoir. -/
def Evm.toStateGasMeter (evm : Evm fork Nat) : Evm fork StateGasMeter :=
  Logic.withStateGas evm (StateGasMeter.start evm.gas 0)

/-- A frame built with the state gas meter of a counter is the frame of that counter, converted. -/
theorem Evm.mk_start_zero
    -- The fields of the frame, with the counter `n` in place of the meter.
    (pc : Nat) (stack : Stack) (memory code : ByteArray)
    (flags : Array Bool) (n : Nat) (running : Bool) (message : Message fork)
    (output returnData : ByteArray) (state : TransactionState) (substate : Substate)
    (error : Option EvmError) :
    -- The frame with the state gas meter of `n` is the frame with `n`, converted.
    (Evm.mk pc stack memory code flags (StateGasMeter.start n 0) running message output
      returnData state substate error) =
    (Evm.mk pc stack memory code flags n running message output returnData state substate
      error).toStateGasMeter := rfl

-- The proofs go by cases, not by reflexivity, so that simp rewrites under instances.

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

/-- A charge of no state gas keeps the state gas meter of a counter. -/
@[simp] theorem chargeState_start_zero_zero (n : Nat) :
    GasMeter.chargeState (StateGasMeter.start n 0) 0 = .ok (StateGasMeter.start n 0) := rfl

/-- A refill of no state gas keeps the state gas meter of a counter. -/
@[simp] theorem refill_start_zero_zero (n : Nat) :
    GasMeter.refill (StateGasMeter.start n 0) 0 = StateGasMeter.start n 0 := rfl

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

/-! ## The parts of an instruction -/

/-- A pop commutes with the conversion of the frame. -/
theorem popWord_toStateGasMeter (e : Evm fork Nat) :
    popWord e.toStateGasMeter = (fun p => (p.1, p.2.toStateGasMeter)) <$> popWord e := by
  unfold popWord
  simp only [Evm.stack_toStateGasMeter]
  cases e.stack.pop <;> rfl

/-- A push commutes with the conversion of the frame. -/
theorem pushWord_toStateGasMeter (e : Evm fork Nat) (x : U256) :
    pushWord e.toStateGasMeter x = Evm.toStateGasMeter <$> pushWord e x := by
  unfold pushWord
  simp only [Evm.stack_toStateGasMeter]
  cases e.stack.push x <;> rfl

/-- A charge of execution gas commutes with the conversion of the frame. -/
theorem chargeGas_toStateGasMeter (e : Evm fork Nat) (amount : Nat) :
    chargeGas e.toStateGasMeter amount = Evm.toStateGasMeter <$> chargeGas e amount := by
  unfold chargeGas
  simp only [Evm.gas_toStateGasMeter, StateGasMeter.charge_start_zero]
  cases GasMeter.charge e.gas amount <;> rfl

/-- A charge of no state gas commutes with the conversion of the frame. -/
theorem chargeStateGas_zero_toStateGasMeter (e : Evm fork Nat) :
    chargeStateGas e.toStateGasMeter 0 = Evm.toStateGasMeter <$> chargeStateGas e 0 := by
  cases e; rfl

/-- A charge of no state gas keeps a frame of one counter. -/
theorem chargeStateGas_nat_zero (e : Evm fork Nat) : chargeStateGas e 0 = .ok e := by
  unfold chargeStateGas
  simp only [GasMeter.chargeState_nat_zero]
  rfl

/-- A refill of no state gas commutes with the conversion of the frame. -/
theorem refillStateGas_zero_toStateGasMeter (e : Evm fork Nat) :
    refillStateGas e.toStateGasMeter 0 = (refillStateGas e 0).toStateGasMeter := by cases e; rfl

/-- A refill keeps a frame of one counter. -/
theorem refillStateGas_nat (e : Evm fork Nat) (amount : Nat) : refillStateGas e amount = e := rfl

/-- An exceptional halt commutes with the conversion of the frame. -/
theorem exceptionalHalt_toStateGasMeter (e : Evm fork Nat) (err : EvmError) :
    exceptionalHalt e.toStateGasMeter err = (exceptionalHalt e err).toStateGasMeter := by
  cases e; rfl

/-- A move of the program counter commutes with the conversion of the frame. -/
theorem advance_toStateGasMeter (e : Evm fork Nat) (n : Nat) :
    advance e.toStateGasMeter n = (advance e n).toStateGasMeter := by cases e; rfl

/-- A record of a read of an account commutes with the conversion of the frame. -/
theorem recordAccountRead_toStateGasMeter (e : Evm fork Nat) (address : Address) :
    recordAccountRead e.toStateGasMeter address =
      (recordAccountRead e address).toStateGasMeter := by
  cases e; rfl

/-- A record of a read of a slot commutes with the conversion of the frame. -/
theorem recordStorageRead_toStateGasMeter (e : Evm fork Nat) (address : Address) (key : Bytes32) :
    recordStorageRead e.toStateGasMeter address key =
      (recordStorageRead e address key).toStateGasMeter := by
  cases e; rfl

/-- A check of the gas left reads the same gas left on the converted frame. -/
theorem checkGas_toStateGasMeter (e : Evm fork Nat) (amount : Nat) :
    checkGas e.toStateGasMeter amount = checkGas e amount := by cases e; rfl

/-- A charge of a price and of the growth of memory commutes with the conversion of the frame. -/
theorem chargeGasAndMemory_toStateGasMeter (e : Evm fork Nat) (cost : Nat)
    (ranges : List (U256 × U256)) :
    chargeGasAndMemory e.toStateGasMeter cost ranges =
      Evm.toStateGasMeter <$> chargeGasAndMemory e cost ranges := by
  unfold chargeGasAndMemory
  simp only [Evm.memory_toStateGasMeter, chargeGas_toStateGasMeter]
  cases chargeGas e _ <;> rfl

/-- An access to an address commutes with the conversion of the frame. -/
theorem accessAddress_toStateGasMeter (e : Evm fork Nat) (address : Address) :
    accessAddress e.toStateGasMeter address =
      ((accessAddress e address).1, (accessAddress e address).2.toStateGasMeter) := by
  cases e; unfold accessAddress; split <;> rfl

/-- An access to a slot commutes with the conversion of the frame. -/
theorem accessStorageKey_toStateGasMeter (e : Evm fork Nat) (address : Address) (key : Bytes32) :
    accessStorageKey e.toStateGasMeter address key =
      ((accessStorageKey e address key).1, (accessStorageKey e address key).2.toStateGasMeter) := by
  cases e; unfold accessStorageKey; split <;> rfl

/-- A pop of topics commutes with the conversion of the frame. -/
theorem popTopics_toStateGasMeter (e : Evm fork Nat) (n : Nat) :
    popTopics e.toStateGasMeter n = (fun p => (p.1, p.2.toStateGasMeter)) <$> popTopics e n := by
  induction n generalizing e with
  | zero => rfl
  | succ k ih =>
    simp only [popTopics, popWord_toStateGasMeter]
    cases popWord e with
    | error => rfl
    | ok p =>
      simp only [Base.map_ok, Base.ok_bind, ih]
      cases popTopics p.2 k <;> rfl

/-- The rest of an instruction that keeps its reads commutes with the conversion of the frame. -/
theorem keepReads_toStateGasMeter (e : Evm fork Nat)
    {high : Except EvmError (Evm fork StateGasMeter)} {low : Except EvmError (Evm fork Nat)}
    -- The rest on the converted frame is the converted rest.
    (h : high = Evm.toStateGasMeter <$> low) :
    keepReads e.toStateGasMeter id high = Evm.toStateGasMeter <$> keepReads e id low := by
  subst h
  unfold keepReads
  cases low with
  | error err =>
    by_cases aborts : err.aborts <;>
      simp [aborts, Functor.map, Except.map, exceptionalHalt_toStateGasMeter]
  | ok a => rfl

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

/-- Push the conversion of the frame out of the parts of an instruction. -/
macro "to_state_gas_meter_simp" : tactic => `(tactic| simp [Evm.mk_start_zero,
  popWord_toStateGasMeter, pushWord_toStateGasMeter, chargeGas_toStateGasMeter,
  chargeGasAndMemory_toStateGasMeter,
  advance_toStateGasMeter, recordAccountRead_toStateGasMeter, recordStorageRead_toStateGasMeter,
  checkGas_toStateGasMeter, exceptionalHalt_toStateGasMeter, accessAddress_toStateGasMeter,
  accessStorageKey_toStateGasMeter, popTopics_toStateGasMeter, readFrame, readNumber,
  bind_map_left, map_bind, Base.map_ok, Base.ok_bind, Base.map_error, Base.pure_eq_ok,
  Base.throw_eq_error, Base.error_bind, chargeStateGas_zero_toStateGasMeter,
  chargeStateGas_nat_zero, refillStateGas_zero_toStateGasMeter, refillStateGas_nat])

/-- Prove that an unfolded instruction commutes with the conversion of the frame. -/
macro "to_state_gas_meter_step" : tactic => `(tactic| (repeat' (first
  | to_state_gas_meter_simp
  | (refine keepReads_toStateGasMeter _ ?_)
  | (refine bind_congr fun _ => ?_)
  | split)))

/-! ## The instructions that send no message -/

/-- A run of one counter and a run of the state gas meter agree on converted frames. -/
def CommutesWithStateGasMeter (runNat : Evm fork Nat → Except EvmError (Evm fork Nat))
    (runState : Evm fork StateGasMeter → Except EvmError (Evm fork StateGasMeter)) : Prop :=
  ∀ e, runState e.toStateGasMeter = Evm.toStateGasMeter <$> runNat e

/-- Both instructions are missing, or both are present and agree on converted frames. -/
def OptionCommutesWithStateGasMeter
    (runNat : Option (Evm fork Nat → Except EvmError (Evm fork Nat)))
    (runState : Option (Evm fork StateGasMeter → Except EvmError (Evm fork StateGasMeter))) :
    Prop :=
  match runNat, runState with
  | none, none => True
  | some x, some y => CommutesWithStateGasMeter x y
  | _, _ => False

/-- The first present instruction of two agreeing pairs agrees too. -/
private theorem OptionCommutesWithStateGasMeter.orElse
    {a a' : Option (Evm fork Nat → Except EvmError (Evm fork Nat))}
    {b b' : Option (Evm fork StateGasMeter → Except EvmError (Evm fork StateGasMeter))}
    (h : OptionCommutesWithStateGasMeter a b) (h' : OptionCommutesWithStateGasMeter a' b') :
    OptionCommutesWithStateGasMeter (a <|> a') (b <|> b') := by
  cases a <;> cases b <;>
    simp_all [OptionCommutesWithStateGasMeter, HOrElse.hOrElse, OrElse.orElse, Option.orElse]

/-- A branch on one condition between two agreeing pairs of instructions agrees too. -/
private theorem OptionCommutesWithStateGasMeter.ite {c : Prop} [Decidable c]
    {a a' : Option (Evm fork Nat → Except EvmError (Evm fork Nat))}
    {b b' : Option (Evm fork StateGasMeter → Except EvmError (Evm fork StateGasMeter))}
    (h : c → OptionCommutesWithStateGasMeter a b)
    (h' : ¬c → OptionCommutesWithStateGasMeter a' b') :
    OptionCommutesWithStateGasMeter (if c then a else a') (if c then b else b') := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact h hc
  · simp only [hc, ↓reduceIte]; exact h' hc

/-- A dependent branch on one condition between two agreeing pairs of instructions agrees too. -/
private theorem OptionCommutesWithStateGasMeter.dite {c : Prop} [Decidable c]
    -- The instructions under one counter when the condition holds.
    {a : c → Option (Evm fork Nat → Except EvmError (Evm fork Nat))}
    -- The instructions under one counter when the condition fails.
    {a' : ¬c → Option (Evm fork Nat → Except EvmError (Evm fork Nat))}
    -- The instructions under the state gas meter when the condition holds.
    {b : c → Option (Evm fork StateGasMeter → Except EvmError (Evm fork StateGasMeter))}
    -- The instructions under the state gas meter when the condition fails.
    {b' : ¬c → Option (Evm fork StateGasMeter → Except EvmError (Evm fork StateGasMeter))}
    -- The two pairs agree when the condition holds.
    (h : ∀ hc, OptionCommutesWithStateGasMeter (a hc) (b hc))
    -- The two pairs agree when it fails.
    (h' : ∀ hc, OptionCommutesWithStateGasMeter (a' hc) (b' hc)) :
    -- The branches agree.
    OptionCommutesWithStateGasMeter (if hc : c then a hc else a' hc)
      (if hc : c then b hc else b' hc) := by
  by_cases hc : c
  · simp only [hc, ↓reduceDIte]; exact h hc
  · simp only [hc, ↓reduceDIte]; exact h' hc

section Steps

variable (e : Evm fork Nat)

/-- A one-operand instruction of the stack commutes with the conversion of the frame. -/
theorem unaryOp_toStateGasMeter (c : Nat) (f : U256 → U256) :
    unaryOp c f e.toStateGasMeter = Evm.toStateGasMeter <$> unaryOp c f e := by
  unfold unaryOp; to_state_gas_meter_step
/-- A two-operand instruction of the stack commutes with the conversion of the frame. -/
theorem binaryOp_toStateGasMeter (c : Nat) (f : U256 → U256 → U256) :
    binaryOp c f e.toStateGasMeter = Evm.toStateGasMeter <$> binaryOp c f e := by
  unfold binaryOp; to_state_gas_meter_step
/-- A three-operand instruction of the stack commutes with the conversion of the frame. -/
theorem ternaryOp_toStateGasMeter (c : Nat) (f : U256 → U256 → U256 → U256) :
    ternaryOp c f e.toStateGasMeter = Evm.toStateGasMeter <$> ternaryOp c f e := by
  unfold ternaryOp; to_state_gas_meter_step
/-- EXP commutes with the conversion of the frame. -/
theorem expStep_toStateGasMeter :
    expStep fork e.toStateGasMeter = Evm.toStateGasMeter <$> expStep fork e := by
  unfold expStep; to_state_gas_meter_step
/-- KECCAK256 commutes with the conversion of the frame. -/
theorem keccak256Step_toStateGasMeter :
    keccak256Step e.toStateGasMeter = Evm.toStateGasMeter <$> keccak256Step e := by
  unfold keccak256Step; to_state_gas_meter_step
/-- POP commutes with the conversion of the frame. -/
theorem popStep_toStateGasMeter :
    popStep e.toStateGasMeter = Evm.toStateGasMeter <$> popStep e := by
  unfold popStep; to_state_gas_meter_step
/-- A PUSH instruction commutes with the conversion of the frame. -/
theorem pushN_toStateGasMeter (n : Fin 33) :
    pushN n e.toStateGasMeter = Evm.toStateGasMeter <$> pushN n e := by
  unfold pushN; to_state_gas_meter_step
/-- A DUP instruction commutes with the conversion of the frame. -/
theorem dupN_toStateGasMeter (n : Fin 16) :
    dupN n e.toStateGasMeter = Evm.toStateGasMeter <$> dupN n e := by
  unfold dupN; to_state_gas_meter_step
/-- A SWAP instruction commutes with the conversion of the frame. -/
theorem swapN_toStateGasMeter (n : Fin 16) :
    swapN n e.toStateGasMeter = Evm.toStateGasMeter <$> swapN n e := by
  unfold swapN; to_state_gas_meter_step
/-- DUPN commutes with the conversion of the frame. -/
theorem dupnStep_toStateGasMeter :
    dupnStep e.toStateGasMeter = Evm.toStateGasMeter <$> dupnStep e := by
  unfold dupnStep; to_state_gas_meter_step
/-- SWAPN commutes with the conversion of the frame. -/
theorem swapnStep_toStateGasMeter :
    swapnStep e.toStateGasMeter = Evm.toStateGasMeter <$> swapnStep e := by
  unfold swapnStep; to_state_gas_meter_step
/-- EXCHANGE commutes with the conversion of the frame. -/
theorem exchangeStep_toStateGasMeter :
    exchangeStep e.toStateGasMeter = Evm.toStateGasMeter <$> exchangeStep e := by
  unfold exchangeStep; to_state_gas_meter_step
/-- STOP commutes with the conversion of the frame. -/
theorem stopStep_toStateGasMeter :
    stopStep e.toStateGasMeter = Evm.toStateGasMeter <$> stopStep e := by
  unfold stopStep; to_state_gas_meter_step
/-- JUMP commutes with the conversion of the frame. -/
theorem jumpStep_toStateGasMeter :
    jumpStep e.toStateGasMeter = Evm.toStateGasMeter <$> jumpStep e := by
  unfold jumpStep; to_state_gas_meter_step
/-- JUMPI commutes with the conversion of the frame. -/
theorem jumpiStep_toStateGasMeter :
    jumpiStep e.toStateGasMeter = Evm.toStateGasMeter <$> jumpiStep e := by
  unfold jumpiStep; to_state_gas_meter_step
/-- JUMPDEST commutes with the conversion of the frame. -/
theorem jumpdestStep_toStateGasMeter :
    jumpdestStep e.toStateGasMeter = Evm.toStateGasMeter <$> jumpdestStep e := by
  unfold jumpdestStep; to_state_gas_meter_step
/-- MLOAD commutes with the conversion of the frame. -/
theorem mloadStep_toStateGasMeter :
    mloadStep e.toStateGasMeter = Evm.toStateGasMeter <$> mloadStep e := by
  unfold mloadStep; to_state_gas_meter_step
/-- MSTORE commutes with the conversion of the frame. -/
theorem mstoreStep_toStateGasMeter :
    mstoreStep e.toStateGasMeter = Evm.toStateGasMeter <$> mstoreStep e := by
  unfold mstoreStep; to_state_gas_meter_step
/-- MSTORE8 commutes with the conversion of the frame. -/
theorem mstore8Step_toStateGasMeter :
    mstore8Step e.toStateGasMeter = Evm.toStateGasMeter <$> mstore8Step e := by
  unfold mstore8Step; to_state_gas_meter_step
/-- MCOPY commutes with the conversion of the frame. -/
theorem mcopyStep_toStateGasMeter :
    mcopyStep e.toStateGasMeter = Evm.toStateGasMeter <$> mcopyStep e := by
  unfold mcopyStep; to_state_gas_meter_step
/-- CALLDATALOAD commutes with the conversion of the frame. -/
theorem calldataloadStep_toStateGasMeter :
    calldataloadStep e.toStateGasMeter = Evm.toStateGasMeter <$> calldataloadStep e := by
  unfold calldataloadStep; to_state_gas_meter_step
/-- A copy to memory commutes with the conversion of the frame. -/
theorem copyToMemory_toStateGasMeter (base : Nat) (source : ByteArray) :
    copyToMemory base source e.toStateGasMeter =
      Evm.toStateGasMeter <$> copyToMemory base source e := by
  unfold copyToMemory; to_state_gas_meter_step
/-- RETURNDATACOPY commutes with the conversion of the frame. -/
theorem returndatacopyStep_toStateGasMeter :
    returndatacopyStep e.toStateGasMeter = Evm.toStateGasMeter <$> returndatacopyStep e := by
  unfold returndatacopyStep; to_state_gas_meter_step
/-- A halt with output commutes with the conversion of the frame. -/
theorem haltWithOutput_toStateGasMeter :
    haltWithOutput e.toStateGasMeter = Evm.toStateGasMeter <$> haltWithOutput e := by
  unfold haltWithOutput; to_state_gas_meter_step
/-- RETURN commutes with the conversion of the frame. -/
theorem returnStep_toStateGasMeter :
    returnStep e.toStateGasMeter = Evm.toStateGasMeter <$> returnStep e :=
  haltWithOutput_toStateGasMeter e
/-- REVERT commutes with the conversion of the frame. -/
theorem revertStep_toStateGasMeter :
    revertStep e.toStateGasMeter = Evm.toStateGasMeter <$> revertStep e := by
  unfold revertStep
  simp only [haltWithOutput_toStateGasMeter, bind_map_left, map_bind]
  to_state_gas_meter_step
/-- BLOCKHASH commutes with the conversion of the frame. -/
theorem blockhashStep_toStateGasMeter :
    blockhashStep e.toStateGasMeter = Evm.toStateGasMeter <$> blockhashStep e := by
  unfold blockhashStep; to_state_gas_meter_step
/-- BLOBHASH commutes with the conversion of the frame. -/
theorem blobhashStep_toStateGasMeter (h : .dencun ≤ fork) :
    blobhashStep h e.toStateGasMeter = Evm.toStateGasMeter <$> blobhashStep h e := by
  unfold blobhashStep; to_state_gas_meter_step
/-- BALANCE commutes with the conversion of the frame. -/
theorem balanceStep_toStateGasMeter :
    balanceStep e.toStateGasMeter = Evm.toStateGasMeter <$> balanceStep e := by
  unfold balanceStep; to_state_gas_meter_step
/-- EXTCODESIZE commutes with the conversion of the frame. -/
theorem extcodesizeStep_toStateGasMeter :
    extcodesizeStep e.toStateGasMeter = Evm.toStateGasMeter <$> extcodesizeStep e := by
  unfold extcodesizeStep; to_state_gas_meter_step
/-- EXTCODECOPY commutes with the conversion of the frame. -/
theorem extcodecopyStep_toStateGasMeter :
    extcodecopyStep e.toStateGasMeter = Evm.toStateGasMeter <$> extcodecopyStep e := by
  unfold extcodecopyStep; to_state_gas_meter_step
/-- EXTCODEHASH commutes with the conversion of the frame. -/
theorem extcodehashStep_toStateGasMeter :
    extcodehashStep e.toStateGasMeter = Evm.toStateGasMeter <$> extcodehashStep e := by
  unfold extcodehashStep; to_state_gas_meter_step
/-- SLOAD commutes with the conversion of the frame. -/
theorem sloadStep_toStateGasMeter :
    sloadStep e.toStateGasMeter = Evm.toStateGasMeter <$> sloadStep e := by
  unfold sloadStep; to_state_gas_meter_step
/-- TLOAD commutes with the conversion of the frame. -/
theorem tloadStep_toStateGasMeter :
    tloadStep e.toStateGasMeter = Evm.toStateGasMeter <$> tloadStep e := by
  unfold tloadStep; to_state_gas_meter_step
/-- TSTORE commutes with the conversion of the frame. -/
theorem tstoreStep_toStateGasMeter :
    tstoreStep e.toStateGasMeter = Evm.toStateGasMeter <$> tstoreStep e := by
  unfold tstoreStep; to_state_gas_meter_step
/-- A LOG instruction commutes with the conversion of the frame. -/
theorem logStep_toStateGasMeter (n : Nat) :
    logStep n e.toStateGasMeter = Evm.toStateGasMeter <$> logStep n e := by
  unfold logStep; to_state_gas_meter_step
/-- Up to BPO5, SSTORE commutes with the conversion: it pays and refills no state gas. -/
theorem sstoreStep_toStateGasMeter (h : fork < .glamsterdam) :
    sstoreStep e.toStateGasMeter = Evm.toStateGasMeter <$> sstoreStep e := by
  have pre : ¬fork ≥ .glamsterdam := Nat.not_le_of_lt h
  unfold sstoreStep
  simp only [sstoreStateGas_eq_zero_of_lt_glamsterdam h,
    sstoreStateRefill_eq_zero_of_lt_glamsterdam h, pre, false_and, ↓reduceIte]
  to_state_gas_meter_step
/-- Up to BPO5, SELFDESTRUCT commutes with the conversion: it pays no state gas. -/
theorem selfdestructStep_toStateGasMeter (h : fork < .glamsterdam) :
    selfdestructStep fork e.toStateGasMeter = Evm.toStateGasMeter <$> selfdestructStep fork e := by
  have pre : ¬fork ≥ .glamsterdam := Nat.not_le_of_lt h
  unfold selfdestructStep finishSelfdestruct selfdestructStateGas
  simp only [pre, false_and, ↓reduceIte]
  to_state_gas_meter_step

end Steps

/-- Close the agreement of one instruction by the lemma of its step. -/
local macro "commutes_step" : tactic => `(tactic| (intro e; (try dsimp only); first
  | (simp only [unaryOp_toStateGasMeter, binaryOp_toStateGasMeter, ternaryOp_toStateGasMeter,
      expStep_toStateGasMeter, keccak256Step_toStateGasMeter, popStep_toStateGasMeter,
      pushN_toStateGasMeter, dupN_toStateGasMeter, swapN_toStateGasMeter,
      dupnStep_toStateGasMeter, swapnStep_toStateGasMeter, exchangeStep_toStateGasMeter,
      stopStep_toStateGasMeter, jumpStep_toStateGasMeter, jumpiStep_toStateGasMeter,
      jumpdestStep_toStateGasMeter, mloadStep_toStateGasMeter, mstoreStep_toStateGasMeter,
      mstore8Step_toStateGasMeter, mcopyStep_toStateGasMeter, calldataloadStep_toStateGasMeter,
      copyToMemory_toStateGasMeter, returndatacopyStep_toStateGasMeter,
      returnStep_toStateGasMeter, revertStep_toStateGasMeter, blockhashStep_toStateGasMeter,
      blobhashStep_toStateGasMeter, balanceStep_toStateGasMeter,
      extcodesizeStep_toStateGasMeter, extcodecopyStep_toStateGasMeter,
      extcodehashStep_toStateGasMeter, sloadStep_toStateGasMeter, tloadStep_toStateGasMeter,
      tstoreStep_toStateGasMeter, logStep_toStateGasMeter, Evm.message_toStateGasMeter,
      Evm.code_toStateGasMeter]; done)
  | to_state_gas_meter_step))

/-- Split the branches of a table on the fork, then close each pair of instructions. -/
local macro "commutes_table" : tactic => `(tactic| ((repeat (first
    | refine OptionCommutesWithStateGasMeter.ite (fun _ => ?_) (fun _ => ?_)
    | refine OptionCommutesWithStateGasMeter.dite (fun _ => ?_) (fun _ => ?_))) <;>
  simp only [OptionCommutesWithStateGasMeter] <;> first | trivial | commutes_step))

/-- The instructions of the stack agree on converted frames. -/
theorem stackOnlyStep_commutesWithStateGasMeter (op : Op) :
    OptionCommutesWithStateGasMeter (stackOnlyStep fork op) (stackOnlyStep fork op) := by
  cases op <;> simp only [stackOnlyStep] <;> commutes_table

/-- The instructions of control flow agree on converted frames. -/
theorem controlFlowStep_commutesWithStateGasMeter (op : Op) :
    OptionCommutesWithStateGasMeter (controlFlowStep (fork := fork) op) (controlFlowStep op) := by
  cases op <;> simp only [controlFlowStep] <;> commutes_table

/-- The instructions of memory and data agree on converted frames. -/
theorem memoryDataStep_commutesWithStateGasMeter (op : Op) :
    OptionCommutesWithStateGasMeter (memoryDataStep (fork := fork) op) (memoryDataStep op) := by
  cases op <;> simp only [memoryDataStep] <;> commutes_table

/-- RETURN and REVERT agree on converted frames. -/
theorem returnOpStep_commutesWithStateGasMeter (op : Op) :
    OptionCommutesWithStateGasMeter (returnOpStep fork op) (returnOpStep fork op) := by
  cases op <;> simp only [returnOpStep] <;> commutes_table

/-- The instructions of the environment agree on converted frames. -/
theorem environmentStep_commutesWithStateGasMeter (op : Op) :
    OptionCommutesWithStateGasMeter (environmentStep fork op) (environmentStep fork op) := by
  cases op <;> simp only [environmentStep] <;> commutes_table

/-- The instructions that read another account agree on converted frames. -/
theorem accountStep_commutesWithStateGasMeter (op : Op) :
    OptionCommutesWithStateGasMeter (accountStep fork op) (accountStep fork op) := by
  cases op <;> simp only [accountStep] <;> commutes_table

/-- Up to BPO5, the instructions of storage agree on converted frames. -/
theorem storageStep_commutesWithStateGasMeter (h : fork < .glamsterdam) (op : Op) :
    OptionCommutesWithStateGasMeter (storageStep (fork := fork) op) (storageStep op) := by
  cases op <;> simp only [storageStep, OptionCommutesWithStateGasMeter] <;> (try trivial)
  · exact sloadStep_toStateGasMeter
  · exact fun e => sstoreStep_toStateGasMeter e h

/-- The instructions of transient storage agree on converted frames. -/
theorem transientStorageStep_commutesWithStateGasMeter (op : Op) :
    OptionCommutesWithStateGasMeter (transientStorageStep fork op)
      (transientStorageStep fork op) := by
  cases op <;> simp only [transientStorageStep] <;> commutes_table

/-- The LOG instructions agree on converted frames. -/
theorem logOpStep_commutesWithStateGasMeter (op : Op) :
    OptionCommutesWithStateGasMeter (logOpStep (fork := fork) op) (logOpStep op) := by
  cases op <;> simp only [logOpStep] <;> commutes_table

/-- Up to BPO5, SELFDESTRUCT agrees on converted frames. -/
theorem selfdestructOpStep_commutesWithStateGasMeter (h : fork < .glamsterdam) (op : Op) :
    OptionCommutesWithStateGasMeter (selfdestructOpStep fork op) (selfdestructOpStep fork op) := by
  cases op <;> simp only [selfdestructOpStep, OptionCommutesWithStateGasMeter] <;> (try trivial)
  exact fun e => selfdestructStep_toStateGasMeter e h

/-- Up to BPO5, every instruction that sends no message agrees on converted frames. -/
theorem instruction_commutesWithStateGasMeter (h : fork < .glamsterdam) (op : Op) :
    OptionCommutesWithStateGasMeter (instruction fork op) (instruction fork op) := by
  unfold instruction
  exact (stackOnlyStep_commutesWithStateGasMeter op).orElse <|
    (controlFlowStep_commutesWithStateGasMeter op).orElse <|
    (memoryDataStep_commutesWithStateGasMeter op).orElse <|
    (returnOpStep_commutesWithStateGasMeter op).orElse <|
    (environmentStep_commutesWithStateGasMeter op).orElse <|
    (accountStep_commutesWithStateGasMeter op).orElse <|
    (storageStep_commutesWithStateGasMeter h op).orElse <|
    (transientStorageStep_commutesWithStateGasMeter op).orElse <|
    (logOpStep_commutesWithStateGasMeter op).orElse
    (selfdestructOpStep_commutesWithStateGasMeter h op)

end EthLib.Execution.Evm
