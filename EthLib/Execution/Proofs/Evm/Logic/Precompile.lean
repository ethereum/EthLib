module

public import EthLib.Execution.Proofs.Evm.Logic.Effect
import EthLib.Execution.Proofs.Evm.Precompiles.Table

/-!
# Proofs: a message that runs a precompile

A message whose code address the transaction maps to a precompile runs that precompile, not code.

It does so unless the message disables precompiles, as a delegation does.

The runner of the interpreter, with the one-counter gas meter, provably runs it so.

Two rules for a call that sends no value of its own read the result of a precompile from it.

They cover CALL and CALLCODE with no value, STATICCALL and DELEGATECALL.

Two more rules state them at CALL.
-/

@[expose] public section

namespace EthLib.Execution.Evm.Logic

open EthLib.Base (Fork U256 Address toAddressMasked)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork}

/-- The frame that a message to the precompile at `address` stops in, from the frame it starts in.

With precompiles disabled, or no precompile there at the fork, it stops as it is. -/
def precompileEnd {Meter : Type} [GasMeter Meter] (fork : Fork) (address : Nat)
    (evm : Evm fork Meter) : Evm fork Meter :=
  if evm.message.disablePrecompiles then { evm with running := false }
  else (runPrecompile fork address evm).getD { evm with running := false }

/-- A message that disables precompiles stops as it is. -/
@[simp] theorem precompileEnd_of_disablePrecompiles {Meter : Type} [GasMeter Meter]
    {address : Nat} {evm : Evm fork Meter} (disabled : evm.message.disablePrecompiles = true) :
    precompileEnd fork address evm = { evm with running := false } := by
  simp [precompileEnd, disabled]

/-- A message that runs precompiles stops as the precompile does, or as it is if there is none. -/
@[simp] theorem precompileEnd_of_not_disablePrecompiles {Meter : Type} [GasMeter Meter]
    {address : Nat} {evm : Evm fork Meter} (enabled : evm.message.disablePrecompiles = false) :
    precompileEnd fork address evm =
      (runPrecompile fork address evm).getD { evm with running := false } := by
  simp [precompileEnd, enabled]

/-- A message to a precompile ends in the frame that the precompile stops in, from its entry frame.

The entry frame starts after the move of the value of the message, if it has one.

The frame that ends the message is rolled back on a failure. -/
theorem processMessage_map_val_precompile {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    {message : Message fork} {state entry : TransactionState} {substate entrySubstate : Substate}
    {meter : Meter} {held : GasMeter.gasHeld meter ≤ message.gas} {address : Nat}
    (entered : Entered fork message state substate entry entrySubstate)
    (precompile : precompileAddress fork message = some address) :
    (processMessage fork message state substate meter held).map Subtype.val =
      .ok (rollbackOnError state
        (precompileEnd fork address (startFrame message entry entrySubstate meter))) := by
  -- The frame starts with the message itself, which decides whether precompiles run.
  have own : ∀ entry entrySubstate,
      (startFrame message entry entrySubstate meter).message = message := fun _ _ => rfl
  rw [processMessage, processMessageWith.eq_def]
  -- The value moves first, if there is one, and the frame starts from the entry state.
  rcases entered with ⟨skip, rfl, rfl⟩ | ⟨skip, moved, rfl⟩
  case' inl => simp only [skip, ite_false, pure_bind, precompile]
  case' inr =>
    simp only [skip, ne_eq, not_false_eq_true, and_self, ite_true, moved, Except.mapError,
      liftExcept, pure_bind, precompile]
  -- Then the precompile runs, unless the message disables precompiles.
  all_goals
    split
    · rename_i disabled
      simp [Except.map, Functor.map, Except.pure, pure, startFrame, precompileEnd, disabled]
    · rename_i enabled
      split <;> rename_i ran <;>
        simp only [skip, ite_true, ite_false, not_false_eq_true, and_self] at ran <;>
        simp [Except.map, Functor.map, Except.pure, pure, precompileEnd, own, enabled, ran]

/-- A message to a precompile ends where the precompile stops, rolled back on a failure.

The message has a target, and the transaction maps its code address to that precompile.

The frame starts from the entry state and substate, after the move of the value if there is one. -/
def RunsPrecompile (caller : Evm fork Nat) (message : Message fork) (child : Evm fork Nat) : Prop :=
  ∀ address, message.target.isSome → precompileAddress fork message = some address →
    ∀ entry entrySubstate,
      Entered fork message caller.state caller.substate.child entry entrySubstate →
      child = rollbackOnError caller.state
        (precompileEnd fork address (startFrame message entry entrySubstate message.gas))

/-- The runner of the interpreter, with the one-counter meter, meets the assumption on precompiles.

It does so at every bound.

A precompile sends no message, so no induction on the bound is needed. -/
theorem meets_runsPrecompile (bound : Nat) :
    Meets (RunsPrecompile (fork := fork)) (processRunner fork bound) := by
  refine ⟨fun caller message _ child ran address htarget precompile entry entrySubstate entered =>
    ?_, (meets_process fork bound).aborts⟩
  obtain ⟨target, ht⟩ := Option.isSome_iff_exists.mp htarget
  simp only [processRunner, ht] at ran
  have h := processMessage_map_val_precompile
    (meter := GasMeter.start message.gas message.reservoir)
    (held := Nat.le_of_eq (LawfulGasMeter.gasHeld_start (Meter := Nat) _ _)) entered precompile
  rw [ran] at h
  exact (Except.ok.inj h)

variable {code : ByteArray} {message : Message fork} {pc : Nat} {memory : ByteArray} {gas : Nat}
  {state : TransactionState} {substate : Substate} {returnData : ByteArray}

/-- A call that sends no value of its own, to an address that the transaction maps to a precompile.

It covers either outcome, for each kind of call.

The frame that ends the message is where the precompile stops, rolled back on a failure.

It starts from the state of the caller and the child of its substate. -/
private theorem callKindPrecompile_route (hfork : .berlin ≤ fork) {kind : CallKind}
    {byte : UInt8} {op : Op} {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    (precompiles : ∀ caller message child, callee caller message child →
      RunsPrecompile caller message child)
    {asked to inputStart inputSize outputStart outputSize : U256} {rest : List U256}
    {calleeCode : ByteArray} {mapped : Address}
    (hlt : pc < code.size) (hbyte : code[pc] = byte)
    (decoded : Op.ofByte fork byte = some op) (hnone : instruction (Meter := Nat) fork op = none)
    (hrun : messageInstruction (Meter := Nat) fork op = some (callStep kind))
    (hcode : state.getCode (state.getAccount (toAddressMasked to)).codeHash = .ok calleeCode)
    (hdel : .pectra ≤ fork → delegatedAddress calleeCode = none)
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    (hgas : (callBaseCost fork (decide (toAddressMasked to ∉ substate.accessedAddresses))) +
      (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost ≤
        gas)
    (hmap : message.txEnv.precompiles (toAddressMasked to) = some mapped)
    (hadded : Precompiles.isPrecompile fork mapped.toU256.toNat = true) :
    let expand := extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]
    let call := messageCallGas fork 0 asked.toNat gas expand.cost
      (callBaseCost fork (decide (toAddressMasked to ∉ substate.accessedAddresses)))
    HoareUnder fork callee
      (At code message pc (asked :: to :: ((if kind.sendsValue then [0] else []) ++
          inputStart :: inputSize :: outputStart :: outputSize :: rest))
        memory gas state substate returnData)
      fun after => ∃ caller msg, CallSends kind message memory gas state substate asked to
          inputStart inputSize outputStart outputSize calleeCode none caller msg ∧
        let child := rollbackOnError caller.state (precompileEnd fork mapped.toU256.toNat
          (startFrame msg (startState fork msg caller.state) caller.substate.child msg.gas))
        At code message (pc + 1) ((if child.error.isNone then 1 else 0) :: rest)
          (memoryWrite (memoryExtend memory expand.expandBy) outputStart.toNat
            (child.output.extract 0 (min outputSize.toNat child.output.size)))
          (gas - (call.cost + expand.cost) + child.gas)
          (incorporateChild fork caller child).state (incorporateChild fork caller child).substate
          child.output after := by
  intro expand call
  refine (callKindRoute (route := none) hfork hlt hbyte decoded hnone hrun hcode hdel hdepth
    (by simpa only [routeCost, Nat.add_zero] using hgas)).toUnder.consequence
    (fun _ h => h) ?_
  rintro after ⟨caller, msg, child, sends, hcallee, -, hat⟩
  refine ⟨caller, msg, sends, ?_⟩
  obtain ⟨-, -, -, -, -, -, msgTarget, msgCodeAddress, -, -, -, msgValue, msgTransfers, -, -, -,
    msgTx⟩ := sends
  -- The message runs the precompile that the transaction maps `to` to.
  have precompile : precompileAddress fork msg = some mapped.toU256.toNat :=
    precompileAddress_of_precompiles (code := toAddressMasked to)
      (by simp [msgCodeAddress, routeAddr])
      (by rw [msgTx]; exact hmap) hadded
  -- It moves no value: DELEGATECALL moves none, and the other kinds send 0.
  have still : ¬(msg.shouldTransferValue = true ∧ msg.value ≠ 0) := by
    rw [msgValue, msgTransfers]
    cases kind <;> simp
  have ended := precompiles _ _ _ hcallee _ (by simp [msgTarget]) precompile _ _
    (.inl ⟨still, rfl, rfl⟩)
  subst ended
  simpa only [routeCost, Nat.add_zero] using hat

/-- A call that sends no value of its own to an address mapped to a precompile, which succeeds.

The caller pushes 1, writes the start of `output` and gets back the gas that the price leaves.

The 1 says only that the frame did not halt with an error, not what `output` says.

So a precompile that answers no with an empty output, as P256VERIFY does, still gives 1. -/
theorem callKindPrecompile (hfork : .berlin ≤ fork) {kind : CallKind} {byte : UInt8} {op : Op}
    {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    -- Assume each frame that ends a message meets the assumption on precompiles.
    (precompiles : ∀ caller message child, callee caller message child →
      RunsPrecompile caller message child)
    {asked to inputStart inputSize outputStart outputSize : U256} {rest : List U256}
    {cold : Bool} {calleeCode : ByteArray} {mapped : Address} {output : ByteArray}
    (hlt : pc < code.size) (hbyte : code[pc] = byte)
    -- The opcode at the program counter runs the step of a call of kind `kind`.
    --
    -- Its cases are CALL, CALLCODE, DELEGATECALL and STATICCALL.
    (decoded : Op.ofByte fork byte = some op) (hnone : instruction (Meter := Nat) fork op = none)
    (hrun : messageInstruction (Meter := Nat) fork op = some (callStep kind))
    -- The state holds the code of `to`, and from Pectra that code is no delegation.
    (hcode : state.getCode (state.getAccount (toAddressMasked to)).codeHash = .ok calleeCode)
    (hdel : .pectra ≤ fork → delegatedAddress calleeCode = none)
    -- The depth has room, and the gas covers the access to `to` and the growth of memory.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    (hcold : decide (toAddressMasked to ∉ substate.accessedAddresses) = cold)
    (hgas : (callBaseCost fork cold) +
      (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost ≤
        gas)
    -- Assume the transaction maps `to` to the address of a precompile that the fork has.
    --
    -- With the default map, which sends each address to itself, that is the address of `to`.
    (hmap : message.txEnv.precompiles (toAddressMasked to) = some mapped)
    (hadded : Precompiles.isPrecompile fork mapped.toU256.toNat = true) :
    -- The growth of memory, the gas of the message and its data.
    let expand := extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]
    let call := messageCallGas fork 0 asked.toNat gas expand.cost (callBaseCost fork cold)
    let data := memoryReadBytes (memoryExtend memory expand.expandBy) inputStart.toNat
      inputSize.toNat
    let price := (Precompiles.price fork mapped.toU256.toNat data).getD 0
    -- Assume the precompile returns `output` with the gas of the message.
    --
    -- Then the message holds its price, since a precompile with less gas fails.
    Precompiles.run fork mapped.toU256.toNat data call.subCall = some (.ok output) →
    HoareUnder fork callee
      -- CALL and CALLCODE pop a value, here 0, and DELEGATECALL and STATICCALL pop none.
      (At code message pc (asked :: to :: ((if kind.sendsValue then [0] else []) ++
          inputStart :: inputSize :: outputStart :: outputSize :: rest))
        memory gas state substate returnData)
      fun after => ∃ caller msg, CallSends kind message memory gas state substate asked to
          inputStart inputSize outputStart outputSize calleeCode none caller msg ∧
        -- The frame of the precompile stops with its output and the gas its price leaves.
        let child : Evm fork Nat :=
          { startFrame msg (startState fork msg caller.state) caller.substate.child msg.gas with
            gas := msg.gas - price, output, running := false }
        At code message (pc + 1) (1 :: rest)
          (memoryWrite (memoryExtend memory expand.expandBy) outputStart.toNat
            (output.extract 0 (min outputSize.toNat output.size)))
          (gas - (call.cost + expand.cost) + (call.subCall - price))
          (incorporateChild fork caller child).state (incorporateChild fork caller child).substate
          output after := by
  intro expand call data price ran
  subst hcold
  refine (callKindPrecompile_route hfork precompiles hlt hbyte decoded hnone hrun hcode hdel hdepth
    hgas hmap hadded).consequence (fun _ h => h) ?_
  rintro after ⟨caller, msg, sends, hat⟩
  refine ⟨caller, msg, sends, ?_⟩
  obtain ⟨-, -, msgGas, -, -, -, -, -, -, msgDisabled, msgData, -⟩ := sends
  simp only [routeCost, Nat.add_zero] at msgGas
  -- The message carries the data and the gas of the call.
  have runs : Precompiles.run fork mapped.toU256.toNat msg.data msg.gas = some (.ok output) := by
    rw [msgData, msgGas]
    exact ran
  -- A precompile that succeeds had at least its price in gas.
  have room : ¬msg.gas < (Precompiles.price fork mapped.toU256.toNat msg.data).getD 0 := by
    obtain ⟨cost, hcost, enough⟩ := Precompiles.run_ok_price runs
    simpa [hcost] using enough
  -- So the precompile charges its price, and the frame has no error to roll back.
  have stops : precompileEnd fork mapped.toU256.toNat
      (startFrame msg (startState fork msg caller.state) caller.substate.child msg.gas) =
      { startFrame msg (startState fork msg caller.state) caller.substate.child msg.gas with
        gas := msg.gas - price, output, running := false } := by
    rw [show price = (Precompiles.price fork mapped.toU256.toNat msg.data).getD 0 by
      rw [msgData]]
    simp [runPrecompile, startFrame, msgDisabled, GasMeter.gasLeft, GasMeter.charge, runs, room]
  simp only [stops] at hat
  simp only [rollbackOnError, startFrame, Option.isSome_none, Bool.false_eq_true,
    ite_false, Option.isNone_none, ite_true] at hat ⊢
  rw [msgGas] at hat ⊢
  exact hat

/-- A call that sends no value of its own to an address mapped to a precompile, which fails.

The caller pushes 0, writes nothing into the output range, and gets back no gas.

The frame of the precompile halts and is rolled back to the state of the caller. -/
theorem callKindPrecompile_fails (hfork : .berlin ≤ fork) {kind : CallKind} {byte : UInt8}
    {op : Op} {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    -- Assume each frame that ends a message meets the assumption on precompiles.
    (precompiles : ∀ caller message child, callee caller message child →
      RunsPrecompile caller message child)
    {asked to inputStart inputSize outputStart outputSize : U256} {rest : List U256}
    {cold : Bool} {calleeCode : ByteArray} {mapped : Address}
    (hlt : pc < code.size) (hbyte : code[pc] = byte)
    -- The opcode at the program counter runs the step of a call of kind `kind`.
    --
    -- Its cases are CALL, CALLCODE, DELEGATECALL and STATICCALL.
    (decoded : Op.ofByte fork byte = some op) (hnone : instruction (Meter := Nat) fork op = none)
    (hrun : messageInstruction (Meter := Nat) fork op = some (callStep kind))
    -- The state holds the code of `to`, and from Pectra that code is no delegation.
    (hcode : state.getCode (state.getAccount (toAddressMasked to)).codeHash = .ok calleeCode)
    (hdel : .pectra ≤ fork → delegatedAddress calleeCode = none)
    -- The depth has room, and the gas covers the access to `to` and the growth of memory.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    (hcold : decide (toAddressMasked to ∉ substate.accessedAddresses) = cold)
    (hgas : (callBaseCost fork cold) +
      (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost ≤
        gas)
    -- Assume the transaction maps `to` to the address of a precompile that the fork has.
    --
    -- With the default map, which sends each address to itself, that is the address of `to`.
    (hmap : message.txEnv.precompiles (toAddressMasked to) = some mapped)
    (hadded : Precompiles.isPrecompile fork mapped.toU256.toNat = true) :
    -- The growth of memory, the gas of the message and its data.
    let expand := extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]
    let call := messageCallGas fork 0 asked.toNat gas expand.cost (callBaseCost fork cold)
    let data := memoryReadBytes (memoryExtend memory expand.expandBy) inputStart.toNat
      inputSize.toNat
    -- Assume the precompile fails with the gas of the message, or its price exceeds that gas.
    --
    -- A price above the gas is a failure of the precompile too.
    ((∃ e, Precompiles.run fork mapped.toU256.toNat data call.subCall = some (.error e)) ∨
      call.subCall < (Precompiles.price fork mapped.toU256.toNat data).getD 0) →
    HoareUnder fork callee
      -- CALL and CALLCODE pop a value, here 0, and DELEGATECALL and STATICCALL pop none.
      (At code message pc (asked :: to :: ((if kind.sendsValue then [0] else []) ++
          inputStart :: inputSize :: outputStart :: outputSize :: rest))
        memory gas state substate returnData)
      fun after => ∃ caller msg, CallSends kind message memory gas state substate asked to
          inputStart inputSize outputStart outputSize calleeCode none caller msg ∧
        -- The frame of the precompile halts with its error, which leaves no gas and no output.
        --
        -- Its state is rolled back to that of the caller.
        let child : Evm fork Nat := rollbackOnError caller.state (exceptionalHalt
          (startFrame msg (startState fork msg caller.state) caller.substate.child msg.gas)
          (.precompile mapped.toU256.toNat))
        At code message (pc + 1) (0 :: rest)
          (memoryWrite (memoryExtend memory expand.expandBy) outputStart.toNat .empty)
          (gas - (call.cost + expand.cost))
          (incorporateChild fork caller child).state (incorporateChild fork caller child).substate
          .empty after := by
  intro expand call data failed
  subst hcold
  -- A price above the gas makes the precompile fail.
  obtain ⟨e, ran⟩ : ∃ e, Precompiles.run fork mapped.toU256.toNat data call.subCall =
      some (.error e) := by
    rcases failed with failed | short
    · exact failed
    · obtain ⟨cost, hcost⟩ := Option.isSome_iff_exists.mp
        ((Precompiles.price_isSome_iff fork _ data).mpr hadded)
      exact Precompiles.run_outOfGas hcost (by simpa [hcost] using short)
  refine (callKindPrecompile_route hfork precompiles hlt hbyte decoded hnone hrun hcode hdel hdepth
    hgas hmap hadded).consequence (fun _ h => h) ?_
  rintro after ⟨caller, msg, sends, hat⟩
  refine ⟨caller, msg, sends, ?_⟩
  obtain ⟨-, -, msgGas, -, -, -, -, -, -, msgDisabled, msgData, -⟩ := sends
  simp only [routeCost, Nat.add_zero] at msgGas
  -- The message carries the data and the gas of the call, so the precompile fails on it.
  have runs : Precompiles.run fork mapped.toU256.toNat msg.data msg.gas = some (.error e) := by
    rw [msgData, msgGas]
    exact ran
  -- The frame halts exceptionally, which leaves no gas and no output.
  have halts : precompileEnd fork mapped.toU256.toNat
      (startFrame msg (startState fork msg caller.state) caller.substate.child msg.gas) =
      exceptionalHalt
        (startFrame msg (startState fork msg caller.state) caller.substate.child msg.gas)
        (.precompile mapped.toU256.toNat) := by
    simp [runPrecompile, msgDisabled, startFrame, GasMeter.gasLeft, runs]
  simp only [halts] at hat
  simp only [rollbackOnError, exceptionalHalt, Option.isSome_some, ite_true,
    Option.isNone_some, Bool.false_eq_true, ite_false, GasMeter.exhaust, GasMeter.rollback]
    at hat ⊢
  simp only [call, expand]
  simpa using hat

/-- CALL with no value to an address that the transaction maps to a precompile, which succeeds.

The caller pushes 1, writes the start of `output` and gets back the gas that the price leaves.

The 1 says only that the frame did not halt with an error, not what `output` says.

So a precompile that answers no with an empty output, as P256VERIFY does, still gives 1. -/
theorem callPrecompile (hfork : .berlin ≤ fork)
    {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    -- Assume each frame that ends a message meets the assumption on precompiles.
    (precompiles : ∀ caller message child, callee caller message child →
      RunsPrecompile caller message child)
    {asked to inputStart inputSize outputStart outputSize : U256} {rest : List U256}
    {cold : Bool} {calleeCode : ByteArray} {mapped : Address} {output : ByteArray}
    (hlt : pc < code.size) (hbyte : code[pc] = 0xf1)
    -- The state holds the code of `to`, and from Pectra that code is no delegation.
    (hcode : state.getCode (state.getAccount (toAddressMasked to)).codeHash = .ok calleeCode)
    (hdel : .pectra ≤ fork → delegatedAddress calleeCode = none)
    -- The depth has room, and the gas covers the access to `to` and the growth of memory.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    (hcold : decide (toAddressMasked to ∉ substate.accessedAddresses) = cold)
    (hgas : (callBaseCost fork cold) +
      (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost ≤
        gas)
    -- Assume the transaction maps `to` to the address of a precompile that the fork has.
    --
    -- With the default map, which sends each address to itself, that is the address of `to`.
    (hmap : message.txEnv.precompiles (toAddressMasked to) = some mapped)
    (hadded : Precompiles.isPrecompile fork mapped.toU256.toNat = true) :
    -- The growth of memory, the gas of the message and its data.
    let expand := extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]
    let call := messageCallGas fork 0 asked.toNat gas expand.cost (callBaseCost fork cold)
    let data := memoryReadBytes (memoryExtend memory expand.expandBy) inputStart.toNat
      inputSize.toNat
    let price := (Precompiles.price fork mapped.toU256.toNat data).getD 0
    -- Assume the precompile returns `output` with the gas of the message.
    --
    -- Then the message holds its price, since a precompile with less gas fails.
    Precompiles.run fork mapped.toU256.toNat data call.subCall = some (.ok output) →
    HoareUnder fork callee
      (At code message pc
        (asked :: to :: 0 :: inputStart :: inputSize :: outputStart :: outputSize :: rest)
        memory gas state substate returnData)
      fun after => ∃ caller msg, CallSends .call message memory gas state substate asked to
          inputStart inputSize outputStart outputSize calleeCode none caller msg ∧
        -- The frame of the precompile stops with its output and the gas its price leaves.
        let child : Evm fork Nat :=
          { startFrame msg (startState fork msg caller.state) caller.substate.child msg.gas with
            gas := msg.gas - price, output, running := false }
        At code message (pc + 1) (1 :: rest)
          (memoryWrite (memoryExtend memory expand.expandBy) outputStart.toNat
            (output.extract 0 (min outputSize.toNat output.size)))
          (gas - (call.cost + expand.cost) + (call.subCall - price))
          (incorporateChild fork caller child).state (incorporateChild fork caller child).substate
          output after :=
  callKindPrecompile (kind := .call) hfork precompiles hlt hbyte
    (ofByte_of_decode (op := .call) rfl (Fork.frontier_le _)) instruction_call
    messageInstruction_call hcode hdel hdepth hcold hgas hmap hadded

/-- CALL with no value to an address that the transaction maps to a precompile, which fails.

The caller pushes 0, writes nothing into the output range, and gets back no gas.

The frame of the precompile halts and is rolled back to the state of the caller. -/
theorem callPrecompile_fails (hfork : .berlin ≤ fork)
    {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    -- Assume each frame that ends a message meets the assumption on precompiles.
    (precompiles : ∀ caller message child, callee caller message child →
      RunsPrecompile caller message child)
    {asked to inputStart inputSize outputStart outputSize : U256} {rest : List U256}
    {cold : Bool} {calleeCode : ByteArray} {mapped : Address}
    (hlt : pc < code.size) (hbyte : code[pc] = 0xf1)
    -- The state holds the code of `to`, and from Pectra that code is no delegation.
    (hcode : state.getCode (state.getAccount (toAddressMasked to)).codeHash = .ok calleeCode)
    (hdel : .pectra ≤ fork → delegatedAddress calleeCode = none)
    -- The depth has room, and the gas covers the access to `to` and the growth of memory.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    (hcold : decide (toAddressMasked to ∉ substate.accessedAddresses) = cold)
    (hgas : (callBaseCost fork cold) +
      (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost ≤
        gas)
    -- Assume the transaction maps `to` to the address of a precompile that the fork has.
    --
    -- With the default map, which sends each address to itself, that is the address of `to`.
    (hmap : message.txEnv.precompiles (toAddressMasked to) = some mapped)
    (hadded : Precompiles.isPrecompile fork mapped.toU256.toNat = true) :
    -- The growth of memory, the gas of the message and its data.
    let expand := extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]
    let call := messageCallGas fork 0 asked.toNat gas expand.cost (callBaseCost fork cold)
    let data := memoryReadBytes (memoryExtend memory expand.expandBy) inputStart.toNat
      inputSize.toNat
    -- Assume the precompile fails with the gas of the message, or its price exceeds that gas.
    --
    -- A price above the gas is a failure of the precompile too.
    ((∃ e, Precompiles.run fork mapped.toU256.toNat data call.subCall = some (.error e)) ∨
      call.subCall < (Precompiles.price fork mapped.toU256.toNat data).getD 0) →
    HoareUnder fork callee
      (At code message pc
        (asked :: to :: 0 :: inputStart :: inputSize :: outputStart :: outputSize :: rest)
        memory gas state substate returnData)
      fun after => ∃ caller msg, CallSends .call message memory gas state substate asked to
          inputStart inputSize outputStart outputSize calleeCode none caller msg ∧
        -- The frame of the precompile halts with its error, which leaves no gas and no output.
        --
        -- Its state is rolled back to that of the caller.
        let child : Evm fork Nat := rollbackOnError caller.state (exceptionalHalt
          (startFrame msg (startState fork msg caller.state) caller.substate.child msg.gas)
          (.precompile mapped.toU256.toNat))
        At code message (pc + 1) (0 :: rest)
          (memoryWrite (memoryExtend memory expand.expandBy) outputStart.toNat .empty)
          (gas - (call.cost + expand.cost))
          (incorporateChild fork caller child).state (incorporateChild fork caller child).substate
          .empty after :=
  callKindPrecompile_fails (kind := .call) hfork precompiles hlt hbyte
    (ofByte_of_decode (op := .call) rfl (Fork.frontier_le _)) instruction_call
    messageInstruction_call hcode hdel hdepth hcold hgas hmap hadded

end EthLib.Execution.Evm.Logic
