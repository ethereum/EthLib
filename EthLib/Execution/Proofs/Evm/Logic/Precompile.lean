module

public import EthLib.Execution.Proofs.Evm.Logic.Effect
import EthLib.Execution.Proofs.Evm.Precompiles.Table

/-!
# Proofs: a message that runs a precompile

A message whose code address the transaction maps to a precompile runs that precompile, not code.

It does so unless the message disables precompiles, as a delegation does.

The runner of the interpreter, with the one-counter gas meter, provably runs it so.

Rules for a call read the result of a precompile from the frame that ends its message.

They cover CALL and CALLCODE with a value or with none, STATICCALL and DELEGATECALL.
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

/-- A precompile that succeeds on the data and gas of its message stops with its output.

It charges its price, since a precompile with less gas fails. -/
private theorem precompileEnd_startFrame_ok {msg : Message fork} {entry : TransactionState}
    {entrySubstate : Substate} {address : Nat} {output : ByteArray}
    (enabled : msg.disablePrecompiles = false)
    (runs : Precompiles.run fork address msg.data msg.gas = some (.ok output)) :
    precompileEnd fork address (startFrame msg entry entrySubstate msg.gas) =
      { startFrame msg entry entrySubstate msg.gas with
        gas := msg.gas - (Precompiles.price fork address msg.data).getD 0, output,
        running := false } := by
  have room : ¬msg.gas < (Precompiles.price fork address msg.data).getD 0 := by
    obtain ⟨cost, hcost, enough⟩ := Precompiles.run_ok_price runs
    simpa [hcost] using enough
  simp [runPrecompile, startFrame, enabled, GasMeter.gasLeft, GasMeter.charge, runs, room]

/-- A precompile that fails on the data and gas of its message halts its frame exceptionally. -/
private theorem precompileEnd_startFrame_error {msg : Message fork} {entry : TransactionState}
    {entrySubstate : Substate} {address : Nat} {e : Precompiles.PrecompileError}
    (enabled : msg.disablePrecompiles = false)
    (runs : Precompiles.run fork address msg.data msg.gas = some (.error e)) :
    precompileEnd fork address (startFrame msg entry entrySubstate msg.gas) =
      exceptionalHalt (startFrame msg entry entrySubstate msg.gas) (.precompile address) := by
  simp [runPrecompile, enabled, startFrame, GasMeter.gasLeft, runs]

/-- A precompile of the fork with a price above its gas fails with an error. -/
private theorem exists_run_eq_error {address : Nat} {data : ByteArray} {gas : Nat}
    (hadded : Precompiles.isPrecompile fork address = true)
    (failed : (∃ e, Precompiles.run fork address data gas = some (.error e)) ∨
      gas < (Precompiles.price fork address data).getD 0) :
    ∃ e, Precompiles.run fork address data gas = some (.error e) := by
  rcases failed with failed | short
  · exact failed
  · obtain ⟨cost, hcost⟩ := Option.isSome_iff_exists.mp
      ((Precompiles.price_isSome_iff fork _ data).mpr hadded)
    exact Precompiles.run_outOfGas hcost (by simpa [hcost] using short)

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
  -- So the precompile charges its price, and the frame has no error to roll back.
  rw [precompileEnd_startFrame_ok msgDisabled runs, msgData] at hat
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
  obtain ⟨e, ran⟩ := exists_run_eq_error hadded failed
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
  rw [precompileEnd_startFrame_error msgDisabled runs] at hat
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

/-! ## CALL with a value -/

/-- Starting a message leaves the account at every address as it was. -/
private theorem getAccount_startState (message : Message fork) (state : TransactionState)
    (address : Address) :
    (startState fork message state).getAccount address = state.getAccount address := by
  unfold startState
  split
  · by_cases same : address = message.currentTarget
    · subst same
      exact TransactionState.getAccount_touchAccount_self _ _
    · exact TransactionState.getAccount_touchAccount same
  · rfl

/-- CALL with a value that is not 0, to an address that the transaction maps to a precompile.

It covers either outcome.

The value moves first, and the frame that ends the message is where the precompile stops.

That frame is rolled back on a failure. -/
private theorem callValuePrecompile_route (hfork : .berlin ≤ fork)
    {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    -- Assume each frame that ends a message meets the assumption on precompiles.
    (precompiles : ∀ caller message child, callee caller message child →
      RunsPrecompile caller message child)
    {asked to v inputStart inputSize outputStart outputSize : U256} {rest : List U256}
    {cold : Bool} {calleeCode : ByteArray} {mapped : Address}
    (hlt : pc < code.size) (hbyte : code[pc] = 0xf1)
    -- The frame may change the state, and the current account holds at least `v`.
    (hv : v ≠ 0) (hstatic : message.isStatic = false)
    (hbal : v ≤ (state.getAccount message.currentTarget).balance)
    -- Assume the balance of `to` has room for `v` when `to` is another account.
    --
    -- So the move of the value succeeds.
    (hfit : message.currentTarget ≠ toAddressMasked to →
      (state.getAccount (toAddressMasked to)).balance.toNat + v.toNat < 2 ^ 256)
    -- The state holds the code of `to`, and from Pectra that code is no delegation.
    (hcode : state.getCode (state.getAccount (toAddressMasked to)).codeHash = .ok calleeCode)
    (hdel : .pectra ≤ fork → delegatedAddress calleeCode = none)
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    (hcold : decide (toAddressMasked to ∉ substate.accessedAddresses) = cold)
    -- The gas covers the access, the value, a new account and the growth of memory.
    (hgas : (callBaseCost fork cold +
            callNewAccountGas fork state (toAddressMasked to) v + callValueCost fork v) +
      (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost ≤
        gas)
    -- Assume the transaction maps `to` to the address of a precompile that the fork has.
    --
    -- With the default map, which sends each address to itself, that is the address of `to`.
    (hmap : message.txEnv.precompiles (toAddressMasked to) = some mapped)
    (hadded : Precompiles.isPrecompile fork mapped.toU256.toNat = true) :
    let expand := extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]
    let call := messageCallGas fork v asked.toNat gas expand.cost
      (callBaseCost fork cold + callNewAccountGas fork state (toAddressMasked to) v +
        callValueCost fork v)
    HoareUnder fork callee
      (At code message pc
        (asked :: to :: v :: inputStart :: inputSize :: outputStart :: outputSize :: rest)
        memory gas state substate returnData)
      fun after => ∃ caller msg entry entrySubstate,
        -- The caller and the message are those of CALL with a value, with precompiles on.
        (caller.state = (state.recordAccountRead (toAddressMasked to)).recordAccountRead
            message.currentTarget ∧
          caller.substate = { substate with
            accessedAddresses := substate.accessedAddresses.insert (toAddressMasked to) } ∧
          msg.gas = call.subCall ∧
          msg.caller = message.currentTarget ∧ msg.currentTarget = toAddressMasked to ∧
          msg.target = some (toAddressMasked to) ∧ msg.codeAddress = some (toAddressMasked to) ∧
          msg.code = calleeCode ∧
          msg.data = memoryReadBytes (memoryExtend memory expand.expandBy) inputStart.toNat
            inputSize.toNat ∧
          msg.value = v ∧ msg.shouldTransferValue = true ∧ msg.depth = message.depth + 1 ∧
          msg.isStatic = false ∧ msg.disablePrecompiles = false ∧ msg.isCallCode = false ∧
          msg.txEnv = message.txEnv) ∧
        -- The frame of the precompile starts after the move of `v` to the address of `to`.
        Entered fork msg caller.state caller.substate.child entry entrySubstate ∧
        let child := rollbackOnError caller.state (precompileEnd fork mapped.toU256.toNat
          (startFrame msg entry entrySubstate msg.gas))
        At code message (pc + 1) ((if child.error.isNone then 1 else 0) :: rest)
          (memoryWrite (memoryExtend memory expand.expandBy) outputStart.toNat
            (child.output.extract 0 (min outputSize.toNat child.output.size)))
          (gas - (call.cost + expand.cost) + child.gas)
          (incorporateChild fork caller child).state (incorporateChild fork caller child).substate
          child.output after := by
  intro expand call
  refine (callValue hfork hlt hbyte hv hstatic hbal hcode hdel hdepth hcold hgas).consequence
    (fun _ h => h) ?_
  rintro after ⟨caller, msg, child, hcallee, -, hcs, hcss, hmg, hmc, hmt, hmtg, hmca, hmcode, hmd,
    hmv, hmtr, hmdep, hmst, hmdis, hmcc, hmtx, hat⟩
  -- The start of the message and the reads of the call keep every balance.
  have reads : ∀ address,
      (startState fork msg caller.state).getAccount address = state.getAccount address := by
    intro address
    rw [getAccount_startState, hcs]
    simp
  -- So the current account holds `v`, and `to` has room for it, which the move needs.
  have funds : ¬((startState fork msg caller.state).getAccount msg.caller).balance < msg.value := by
    rw [reads, hmc, hmv]
    exact BitVec.not_lt.mpr hbal
  obtain ⟨entry, moved⟩ : ∃ entry, (startState fork msg caller.state).moveEther fork msg.caller
      msg.currentTarget msg.value = .ok entry := by
    by_cases same : msg.caller = msg.currentTarget
    · rw [← same]
      exact TransactionState.moveEther_self_isOk_iff.mpr funds
    · exact (TransactionState.moveEther_isOk_iff same).mpr
        ⟨funds, by rw [reads, hmt, hmv]; exact hfit (by rw [← hmc, ← hmt]; exact same)⟩
  have entered : Entered fork msg caller.state caller.substate.child entry _ :=
    .inr ⟨⟨hmtr, by rw [hmv]; exact hv⟩, moved, rfl⟩
  -- The message runs the precompile that the transaction maps `to` to.
  have precompile : precompileAddress fork msg = some mapped.toU256.toNat :=
    precompileAddress_of_precompiles hmca (by rw [hmtx]; exact hmap) hadded
  have ended := precompiles _ _ _ hcallee _ (by simp [hmtg]) precompile _ _ entered
  subst ended
  exact ⟨caller, msg, entry, _, ⟨hcs, hcss, hmg, hmc, hmt, hmtg, hmca, hmcode, hmd, hmv, hmtr,
    hmdep, hmst, hmdis, hmcc, hmtx⟩, entered, hat⟩

/-- CALL with a value that is not 0 to an address mapped to a precompile, which succeeds.

The value moves to the address of `to`, then the caller pushes 1 and writes the start of `output`.

It gets back the gas that the price leaves. -/
theorem callValuePrecompile (hfork : .berlin ≤ fork)
    {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    -- Assume each frame that ends a message meets the assumption on precompiles.
    (precompiles : ∀ caller message child, callee caller message child →
      RunsPrecompile caller message child)
    {asked to v inputStart inputSize outputStart outputSize : U256} {rest : List U256}
    {cold : Bool} {calleeCode : ByteArray} {mapped : Address} {output : ByteArray}
    (hlt : pc < code.size) (hbyte : code[pc] = 0xf1)
    -- The frame may change the state, and the current account holds at least `v`.
    (hv : v ≠ 0) (hstatic : message.isStatic = false)
    (hbal : v ≤ (state.getAccount message.currentTarget).balance)
    -- Assume the balance of `to` has room for `v` when `to` is another account.
    --
    -- So the move of the value succeeds.
    (hfit : message.currentTarget ≠ toAddressMasked to →
      (state.getAccount (toAddressMasked to)).balance.toNat + v.toNat < 2 ^ 256)
    -- The state holds the code of `to`, and from Pectra that code is no delegation.
    (hcode : state.getCode (state.getAccount (toAddressMasked to)).codeHash = .ok calleeCode)
    (hdel : .pectra ≤ fork → delegatedAddress calleeCode = none)
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    (hcold : decide (toAddressMasked to ∉ substate.accessedAddresses) = cold)
    -- The gas covers the access, the value, a new account and the growth of memory.
    (hgas : (callBaseCost fork cold +
            callNewAccountGas fork state (toAddressMasked to) v + callValueCost fork v) +
      (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost ≤
        gas)
    -- Assume the transaction maps `to` to the address of a precompile that the fork has.
    --
    -- With the default map, which sends each address to itself, that is the address of `to`.
    (hmap : message.txEnv.precompiles (toAddressMasked to) = some mapped)
    (hadded : Precompiles.isPrecompile fork mapped.toU256.toNat = true) :
    -- The growth of memory, the gas of the message and its data.
    let expand := extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]
    let call := messageCallGas fork v asked.toNat gas expand.cost
      (callBaseCost fork cold + callNewAccountGas fork state (toAddressMasked to) v +
        callValueCost fork v)
    let data := memoryReadBytes (memoryExtend memory expand.expandBy) inputStart.toNat
      inputSize.toNat
    let price := (Precompiles.price fork mapped.toU256.toNat data).getD 0
    -- Assume the precompile returns `output` with the gas of the message, stipend included.
    Precompiles.run fork mapped.toU256.toNat data call.subCall = some (.ok output) →
    HoareUnder fork callee
      (At code message pc
        (asked :: to :: v :: inputStart :: inputSize :: outputStart :: outputSize :: rest)
        memory gas state substate returnData)
      fun after => ∃ caller msg entry entrySubstate,
        -- The caller and the message are those of CALL with a value, with precompiles on.
        (caller.state = (state.recordAccountRead (toAddressMasked to)).recordAccountRead
            message.currentTarget ∧
          caller.substate = { substate with
            accessedAddresses := substate.accessedAddresses.insert (toAddressMasked to) } ∧
          msg.gas = call.subCall ∧
          msg.caller = message.currentTarget ∧ msg.currentTarget = toAddressMasked to ∧
          msg.target = some (toAddressMasked to) ∧ msg.codeAddress = some (toAddressMasked to) ∧
          msg.code = calleeCode ∧ msg.data = data ∧
          msg.value = v ∧ msg.shouldTransferValue = true ∧ msg.depth = message.depth + 1 ∧
          msg.isStatic = false ∧ msg.disablePrecompiles = false ∧ msg.isCallCode = false ∧
          msg.txEnv = message.txEnv) ∧
        -- The frame of the precompile starts after the move of `v` to the address of `to`.
        --
        -- From Glamsterdam, a move to another account also adds a log, by EIP-7708.
        Entered fork msg caller.state caller.substate.child entry entrySubstate ∧
        -- The frame of the precompile stops with its output and the gas its price leaves.
        let child : Evm fork Nat :=
          { startFrame msg entry entrySubstate msg.gas with
            gas := msg.gas - price, output, running := false }
        At code message (pc + 1) (1 :: rest)
          (memoryWrite (memoryExtend memory expand.expandBy) outputStart.toNat
            (output.extract 0 (min outputSize.toNat output.size)))
          (gas - (call.cost + expand.cost) + (call.subCall - price))
          (incorporateChild fork caller child).state (incorporateChild fork caller child).substate
          output after := by
  intro expand call data price ran
  refine (callValuePrecompile_route hfork precompiles hlt hbyte hv hstatic hbal hfit hcode hdel
    hdepth hcold hgas hmap hadded).consequence (fun _ h => h) ?_
  rintro after ⟨caller, msg, entry, entrySubstate, sends, entered, hat⟩
  refine ⟨caller, msg, entry, entrySubstate, sends, entered, ?_⟩
  obtain ⟨-, -, hmg, -, -, -, -, -, hmd, -, -, -, -, hmdis, -, -⟩ := sends
  -- The message carries the data and the gas of the call.
  have runs : Precompiles.run fork mapped.toU256.toNat msg.data msg.gas = some (.ok output) := by
    rw [hmd, hmg]
    exact ran
  -- So the precompile charges its price, and the frame has no error to roll back.
  rw [precompileEnd_startFrame_ok hmdis runs, hmd] at hat
  simp only [rollbackOnError, startFrame, Option.isSome_none, Bool.false_eq_true,
    ite_false, Option.isNone_none, ite_true] at hat ⊢
  rw [hmg] at hat ⊢
  exact hat

/-- CALL with a value that is not 0 to an address mapped to a precompile, which fails.

The caller pushes 0, writes nothing into the output range, and gets back no gas.

The frame of the precompile halts, and its state, the moved value included, is rolled back. -/
theorem callValuePrecompile_fails (hfork : .berlin ≤ fork)
    {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    -- Assume each frame that ends a message meets the assumption on precompiles.
    (precompiles : ∀ caller message child, callee caller message child →
      RunsPrecompile caller message child)
    {asked to v inputStart inputSize outputStart outputSize : U256} {rest : List U256}
    {cold : Bool} {calleeCode : ByteArray} {mapped : Address}
    (hlt : pc < code.size) (hbyte : code[pc] = 0xf1)
    -- The frame may change the state, and the current account holds at least `v`.
    (hv : v ≠ 0) (hstatic : message.isStatic = false)
    (hbal : v ≤ (state.getAccount message.currentTarget).balance)
    -- Assume the balance of `to` has room for `v` when `to` is another account.
    --
    -- So the move of the value succeeds.
    (hfit : message.currentTarget ≠ toAddressMasked to →
      (state.getAccount (toAddressMasked to)).balance.toNat + v.toNat < 2 ^ 256)
    -- The state holds the code of `to`, and from Pectra that code is no delegation.
    (hcode : state.getCode (state.getAccount (toAddressMasked to)).codeHash = .ok calleeCode)
    (hdel : .pectra ≤ fork → delegatedAddress calleeCode = none)
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    (hcold : decide (toAddressMasked to ∉ substate.accessedAddresses) = cold)
    -- The gas covers the access, the value, a new account and the growth of memory.
    (hgas : (callBaseCost fork cold +
            callNewAccountGas fork state (toAddressMasked to) v + callValueCost fork v) +
      (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost ≤
        gas)
    -- Assume the transaction maps `to` to the address of a precompile that the fork has.
    --
    -- With the default map, which sends each address to itself, that is the address of `to`.
    (hmap : message.txEnv.precompiles (toAddressMasked to) = some mapped)
    (hadded : Precompiles.isPrecompile fork mapped.toU256.toNat = true) :
    -- The growth of memory, the gas of the message and its data.
    let expand := extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]
    let call := messageCallGas fork v asked.toNat gas expand.cost
      (callBaseCost fork cold + callNewAccountGas fork state (toAddressMasked to) v +
        callValueCost fork v)
    let data := memoryReadBytes (memoryExtend memory expand.expandBy) inputStart.toNat
      inputSize.toNat
    -- Assume the precompile fails with the gas of the message, or its price exceeds that gas.
    --
    -- A price above the gas is a failure of the precompile too.
    ((∃ e, Precompiles.run fork mapped.toU256.toNat data call.subCall = some (.error e)) ∨
      call.subCall < (Precompiles.price fork mapped.toU256.toNat data).getD 0) →
    HoareUnder fork callee
      (At code message pc
        (asked :: to :: v :: inputStart :: inputSize :: outputStart :: outputSize :: rest)
        memory gas state substate returnData)
      fun after => ∃ caller msg entry entrySubstate,
        -- The caller and the message are those of CALL with a value, with precompiles on.
        (caller.state = (state.recordAccountRead (toAddressMasked to)).recordAccountRead
            message.currentTarget ∧
          caller.substate = { substate with
            accessedAddresses := substate.accessedAddresses.insert (toAddressMasked to) } ∧
          msg.gas = call.subCall ∧
          msg.caller = message.currentTarget ∧ msg.currentTarget = toAddressMasked to ∧
          msg.target = some (toAddressMasked to) ∧ msg.codeAddress = some (toAddressMasked to) ∧
          msg.code = calleeCode ∧ msg.data = data ∧
          msg.value = v ∧ msg.shouldTransferValue = true ∧ msg.depth = message.depth + 1 ∧
          msg.isStatic = false ∧ msg.disablePrecompiles = false ∧ msg.isCallCode = false ∧
          msg.txEnv = message.txEnv) ∧
        -- The frame of the precompile starts after the move of `v` to the address of `to`.
        Entered fork msg caller.state caller.substate.child entry entrySubstate ∧
        -- The frame of the precompile halts with its error, which leaves no gas and no output.
        --
        -- Its state is rolled back to that of the caller.
        let child : Evm fork Nat := rollbackOnError caller.state (exceptionalHalt
          (startFrame msg entry entrySubstate msg.gas) (.precompile mapped.toU256.toNat))
        At code message (pc + 1) (0 :: rest)
          (memoryWrite (memoryExtend memory expand.expandBy) outputStart.toNat .empty)
          (gas - (call.cost + expand.cost))
          (incorporateChild fork caller child).state (incorporateChild fork caller child).substate
          .empty after := by
  intro expand call data failed
  -- A price above the gas makes the precompile fail.
  obtain ⟨e, ran⟩ := exists_run_eq_error hadded failed
  refine (callValuePrecompile_route hfork precompiles hlt hbyte hv hstatic hbal hfit hcode hdel
    hdepth hcold hgas hmap hadded).consequence (fun _ h => h) ?_
  rintro after ⟨caller, msg, entry, entrySubstate, sends, entered, hat⟩
  refine ⟨caller, msg, entry, entrySubstate, sends, entered, ?_⟩
  obtain ⟨-, -, hmg, -, -, -, -, -, hmd, -, -, -, -, hmdis, -, -⟩ := sends
  -- The message carries the data and the gas of the call, so the precompile fails on it.
  have runs : Precompiles.run fork mapped.toU256.toNat msg.data msg.gas = some (.error e) := by
    rw [hmd, hmg]
    exact ran
  -- The frame halts exceptionally, which leaves no gas and no output.
  rw [precompileEnd_startFrame_error hmdis runs] at hat
  simp only [rollbackOnError, exceptionalHalt, Option.isSome_some, ite_true,
    Option.isNone_some, Bool.false_eq_true, ite_false, GasMeter.exhaust, GasMeter.rollback]
    at hat ⊢
  simp only [call, expand]
  simpa using hat

/-! ## CALLCODE with a value -/

/-- CALLCODE with a value that is not 0, to an address that the transaction maps to a precompile.

It covers either outcome.

The value moves from the current account to itself, and then the precompile runs.

The frame that ends the message is where the precompile stops, rolled back on a failure. -/
private theorem callcodeValuePrecompile_route (hfork : .berlin ≤ fork)
    {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    -- Assume each frame that ends a message meets the assumption on precompiles.
    (precompiles : ∀ caller message child, callee caller message child →
      RunsPrecompile caller message child)
    {asked to v inputStart inputSize outputStart outputSize : U256} {rest : List U256}
    {cold : Bool} {calleeCode : ByteArray} {mapped : Address}
    (hlt : pc < code.size) (hbyte : code[pc] = 0xf2)
    -- The value is not 0, the current account holds it, and the frame may be static.
    (hv : v ≠ 0) (hbal : v ≤ (state.getAccount message.currentTarget).balance)
    -- The state holds the code of `to`, and from Pectra that code is no delegation.
    (hcode : state.getCode (state.getAccount (toAddressMasked to)).codeHash = .ok calleeCode)
    (hdel : .pectra ≤ fork → delegatedAddress calleeCode = none)
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    (hcold : decide (toAddressMasked to ∉ substate.accessedAddresses) = cold)
    -- The gas covers the access, the value and the growth of memory.
    (hgas : (callBaseCost fork cold + callValueCost fork v) +
      (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost ≤
        gas)
    -- Assume the transaction maps `to` to the address of a precompile that the fork has.
    (hmap : message.txEnv.precompiles (toAddressMasked to) = some mapped)
    (hadded : Precompiles.isPrecompile fork mapped.toU256.toNat = true) :
    let expand := extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]
    let call := messageCallGas fork v asked.toNat gas expand.cost
      (callBaseCost fork cold + callValueCost fork v)
    HoareUnder fork callee
      (At code message pc
        (asked :: to :: v :: inputStart :: inputSize :: outputStart :: outputSize :: rest)
        memory gas state substate returnData)
      fun after => ∃ caller msg entry entrySubstate,
        -- The caller and the message are those of CALLCODE with a value, with precompiles on.
        (caller.state = (state.recordAccountRead (toAddressMasked to)).recordAccountRead
            message.currentTarget ∧
          caller.substate = { substate with
            accessedAddresses := substate.accessedAddresses.insert (toAddressMasked to) } ∧
          msg.gas = call.subCall ∧
          msg.caller = message.currentTarget ∧ msg.currentTarget = message.currentTarget ∧
          msg.target = some message.currentTarget ∧
          msg.codeAddress = some (toAddressMasked to) ∧ msg.code = calleeCode ∧
          msg.data = memoryReadBytes (memoryExtend memory expand.expandBy) inputStart.toNat
            inputSize.toNat ∧
          msg.value = v ∧ msg.shouldTransferValue = true ∧ msg.depth = message.depth + 1 ∧
          msg.isStatic = message.isStatic ∧ msg.disablePrecompiles = false ∧
          msg.isCallCode = true ∧ msg.txEnv = message.txEnv) ∧
        -- The frame of the precompile starts after `v` moves from the current account to itself.
        Entered fork msg caller.state caller.substate.child entry entrySubstate ∧
        let child := rollbackOnError caller.state (precompileEnd fork mapped.toU256.toNat
          (startFrame msg entry entrySubstate msg.gas))
        At code message (pc + 1) ((if child.error.isNone then 1 else 0) :: rest)
          (memoryWrite (memoryExtend memory expand.expandBy) outputStart.toNat
            (child.output.extract 0 (min outputSize.toNat child.output.size)))
          (gas - (call.cost + expand.cost) + child.gas)
          (incorporateChild fork caller child).state (incorporateChild fork caller child).substate
          child.output after := by
  intro expand call
  refine (callcodeValue hfork hlt hbyte hbal hcode hdel hdepth hcold hgas).consequence
    (fun _ h => h) ?_
  rintro after ⟨caller, msg, child, hcallee, -, hcs, hcss, hmg, hmc, hmt, hmtg, hmca, hmcode, hmd,
    hmv, hmtr, hmdep, hmst, hmdis, hmcc, hmtx, hat⟩
  -- The start of the message and the reads of the call keep the balance of the current account.
  --
  -- So it holds `v`, which a move from it to itself needs.
  have funds : ¬((startState fork msg caller.state).getAccount msg.caller).balance < msg.value := by
    rw [getAccount_startState, hcs, hmc, hmv]
    simpa using BitVec.not_lt.mpr hbal
  obtain ⟨entry, moved⟩ : ∃ entry, (startState fork msg caller.state).moveEther fork msg.caller
      msg.currentTarget msg.value = .ok entry := by
    rw [hmt, ← hmc]
    exact TransactionState.moveEther_self_isOk_iff.mpr funds
  have entered : Entered fork msg caller.state caller.substate.child entry _ :=
    .inr ⟨⟨hmtr, by rw [hmv]; exact hv⟩, moved, rfl⟩
  -- The message runs the precompile that the transaction maps `to` to.
  have precompile : precompileAddress fork msg = some mapped.toU256.toNat :=
    precompileAddress_of_precompiles hmca (by rw [hmtx]; exact hmap) hadded
  have ended := precompiles _ _ _ hcallee _ (by simp [hmtg]) precompile _ _ entered
  subst ended
  exact ⟨caller, msg, entry, _, ⟨hcs, hcss, hmg, hmc, hmt, hmtg, hmca, hmcode, hmd, hmv, hmtr,
    hmdep, hmst, hmdis, hmcc, hmtx⟩, entered, hat⟩

/-- CALLCODE with a value that is not 0 to an address mapped to a precompile, which succeeds.

The value moves from the current account to itself.

Then the caller pushes 1, writes the start of `output` and gets back the gas the price leaves. -/
theorem callcodeValuePrecompile (hfork : .berlin ≤ fork)
    {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    -- Assume each frame that ends a message meets the assumption on precompiles.
    (precompiles : ∀ caller message child, callee caller message child →
      RunsPrecompile caller message child)
    {asked to v inputStart inputSize outputStart outputSize : U256} {rest : List U256}
    {cold : Bool} {calleeCode : ByteArray} {mapped : Address} {output : ByteArray}
    (hlt : pc < code.size) (hbyte : code[pc] = 0xf2)
    -- The value is not 0, the current account holds it, and the frame may be static.
    (hv : v ≠ 0) (hbal : v ≤ (state.getAccount message.currentTarget).balance)
    -- The state holds the code of `to`, and from Pectra that code is no delegation.
    (hcode : state.getCode (state.getAccount (toAddressMasked to)).codeHash = .ok calleeCode)
    (hdel : .pectra ≤ fork → delegatedAddress calleeCode = none)
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    (hcold : decide (toAddressMasked to ∉ substate.accessedAddresses) = cold)
    -- The gas covers the access, the value and the growth of memory.
    (hgas : (callBaseCost fork cold + callValueCost fork v) +
      (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost ≤
        gas)
    -- Assume the transaction maps `to` to the address of a precompile that the fork has.
    --
    -- With the default map, which sends each address to itself, that is the address of `to`.
    (hmap : message.txEnv.precompiles (toAddressMasked to) = some mapped)
    (hadded : Precompiles.isPrecompile fork mapped.toU256.toNat = true) :
    -- The growth of memory, the gas of the message and its data.
    let expand := extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]
    let call := messageCallGas fork v asked.toNat gas expand.cost
      (callBaseCost fork cold + callValueCost fork v)
    let data := memoryReadBytes (memoryExtend memory expand.expandBy) inputStart.toNat
      inputSize.toNat
    let price := (Precompiles.price fork mapped.toU256.toNat data).getD 0
    -- Assume the precompile returns `output` with the gas of the message, stipend included.
    Precompiles.run fork mapped.toU256.toNat data call.subCall = some (.ok output) →
    HoareUnder fork callee
      (At code message pc
        (asked :: to :: v :: inputStart :: inputSize :: outputStart :: outputSize :: rest)
        memory gas state substate returnData)
      fun after => ∃ caller msg entry entrySubstate,
        -- The caller and the message are those of CALLCODE with a value, with precompiles on.
        (caller.state = (state.recordAccountRead (toAddressMasked to)).recordAccountRead
            message.currentTarget ∧
          caller.substate = { substate with
            accessedAddresses := substate.accessedAddresses.insert (toAddressMasked to) } ∧
          msg.gas = call.subCall ∧
          msg.caller = message.currentTarget ∧ msg.currentTarget = message.currentTarget ∧
          msg.target = some message.currentTarget ∧
          msg.codeAddress = some (toAddressMasked to) ∧ msg.code = calleeCode ∧ msg.data = data ∧
          msg.value = v ∧ msg.shouldTransferValue = true ∧ msg.depth = message.depth + 1 ∧
          msg.isStatic = message.isStatic ∧ msg.disablePrecompiles = false ∧
          msg.isCallCode = true ∧ msg.txEnv = message.txEnv) ∧
        -- The frame of the precompile starts after `v` moves from the current account to itself.
        Entered fork msg caller.state caller.substate.child entry entrySubstate ∧
        -- The frame of the precompile stops with its output and the gas its price leaves.
        let child : Evm fork Nat :=
          { startFrame msg entry entrySubstate msg.gas with
            gas := msg.gas - price, output, running := false }
        At code message (pc + 1) (1 :: rest)
          (memoryWrite (memoryExtend memory expand.expandBy) outputStart.toNat
            (output.extract 0 (min outputSize.toNat output.size)))
          (gas - (call.cost + expand.cost) + (call.subCall - price))
          (incorporateChild fork caller child).state (incorporateChild fork caller child).substate
          output after := by
  intro expand call data price ran
  refine (callcodeValuePrecompile_route hfork precompiles hlt hbyte hv hbal hcode hdel hdepth
    hcold hgas hmap hadded).consequence (fun _ h => h) ?_
  rintro after ⟨caller, msg, entry, entrySubstate, sends, entered, hat⟩
  refine ⟨caller, msg, entry, entrySubstate, sends, entered, ?_⟩
  obtain ⟨-, -, hmg, -, -, -, -, -, hmd, -, -, -, -, hmdis, -, -⟩ := sends
  -- The message carries the data and the gas of the call.
  have runs : Precompiles.run fork mapped.toU256.toNat msg.data msg.gas = some (.ok output) := by
    rw [hmd, hmg]
    exact ran
  -- So the precompile charges its price, and the frame has no error to roll back.
  rw [precompileEnd_startFrame_ok hmdis runs, hmd] at hat
  simp only [rollbackOnError, startFrame, Option.isSome_none, Bool.false_eq_true,
    ite_false, Option.isNone_none, ite_true] at hat ⊢
  rw [hmg] at hat ⊢
  exact hat

/-- CALLCODE with a value that is not 0 to an address mapped to a precompile, which fails.

The caller pushes 0, writes nothing into the output range, and gets back no gas.

The frame of the precompile halts, and its state is rolled back to that of the caller. -/
theorem callcodeValuePrecompile_fails (hfork : .berlin ≤ fork)
    {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    -- Assume each frame that ends a message meets the assumption on precompiles.
    (precompiles : ∀ caller message child, callee caller message child →
      RunsPrecompile caller message child)
    {asked to v inputStart inputSize outputStart outputSize : U256} {rest : List U256}
    {cold : Bool} {calleeCode : ByteArray} {mapped : Address}
    (hlt : pc < code.size) (hbyte : code[pc] = 0xf2)
    -- The value is not 0, the current account holds it, and the frame may be static.
    (hv : v ≠ 0) (hbal : v ≤ (state.getAccount message.currentTarget).balance)
    -- The state holds the code of `to`, and from Pectra that code is no delegation.
    (hcode : state.getCode (state.getAccount (toAddressMasked to)).codeHash = .ok calleeCode)
    (hdel : .pectra ≤ fork → delegatedAddress calleeCode = none)
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    (hcold : decide (toAddressMasked to ∉ substate.accessedAddresses) = cold)
    -- The gas covers the access, the value and the growth of memory.
    (hgas : (callBaseCost fork cold + callValueCost fork v) +
      (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost ≤
        gas)
    -- Assume the transaction maps `to` to the address of a precompile that the fork has.
    --
    -- With the default map, which sends each address to itself, that is the address of `to`.
    (hmap : message.txEnv.precompiles (toAddressMasked to) = some mapped)
    (hadded : Precompiles.isPrecompile fork mapped.toU256.toNat = true) :
    -- The growth of memory, the gas of the message and its data.
    let expand := extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]
    let call := messageCallGas fork v asked.toNat gas expand.cost
      (callBaseCost fork cold + callValueCost fork v)
    let data := memoryReadBytes (memoryExtend memory expand.expandBy) inputStart.toNat
      inputSize.toNat
    -- Assume the precompile fails with the gas of the message, or its price exceeds that gas.
    --
    -- A price above the gas is a failure of the precompile too.
    ((∃ e, Precompiles.run fork mapped.toU256.toNat data call.subCall = some (.error e)) ∨
      call.subCall < (Precompiles.price fork mapped.toU256.toNat data).getD 0) →
    HoareUnder fork callee
      (At code message pc
        (asked :: to :: v :: inputStart :: inputSize :: outputStart :: outputSize :: rest)
        memory gas state substate returnData)
      fun after => ∃ caller msg entry entrySubstate,
        -- The caller and the message are those of CALLCODE with a value, with precompiles on.
        (caller.state = (state.recordAccountRead (toAddressMasked to)).recordAccountRead
            message.currentTarget ∧
          caller.substate = { substate with
            accessedAddresses := substate.accessedAddresses.insert (toAddressMasked to) } ∧
          msg.gas = call.subCall ∧
          msg.caller = message.currentTarget ∧ msg.currentTarget = message.currentTarget ∧
          msg.target = some message.currentTarget ∧
          msg.codeAddress = some (toAddressMasked to) ∧ msg.code = calleeCode ∧ msg.data = data ∧
          msg.value = v ∧ msg.shouldTransferValue = true ∧ msg.depth = message.depth + 1 ∧
          msg.isStatic = message.isStatic ∧ msg.disablePrecompiles = false ∧
          msg.isCallCode = true ∧ msg.txEnv = message.txEnv) ∧
        -- The frame of the precompile starts after `v` moves from the current account to itself.
        Entered fork msg caller.state caller.substate.child entry entrySubstate ∧
        -- The frame of the precompile halts with its error, which leaves no gas and no output.
        --
        -- Its state is rolled back to that of the caller.
        let child : Evm fork Nat := rollbackOnError caller.state (exceptionalHalt
          (startFrame msg entry entrySubstate msg.gas) (.precompile mapped.toU256.toNat))
        At code message (pc + 1) (0 :: rest)
          (memoryWrite (memoryExtend memory expand.expandBy) outputStart.toNat .empty)
          (gas - (call.cost + expand.cost))
          (incorporateChild fork caller child).state (incorporateChild fork caller child).substate
          .empty after := by
  intro expand call data failed
  -- A price above the gas makes the precompile fail.
  obtain ⟨e, ran⟩ := exists_run_eq_error hadded failed
  refine (callcodeValuePrecompile_route hfork precompiles hlt hbyte hv hbal hcode hdel hdepth
    hcold hgas hmap hadded).consequence (fun _ h => h) ?_
  rintro after ⟨caller, msg, entry, entrySubstate, sends, entered, hat⟩
  refine ⟨caller, msg, entry, entrySubstate, sends, entered, ?_⟩
  obtain ⟨-, -, hmg, -, -, -, -, -, hmd, -, -, -, -, hmdis, -, -⟩ := sends
  -- The message carries the data and the gas of the call, so the precompile fails on it.
  have runs : Precompiles.run fork mapped.toU256.toNat msg.data msg.gas = some (.error e) := by
    rw [hmd, hmg]
    exact ran
  -- The frame halts exceptionally, which leaves no gas and no output.
  rw [precompileEnd_startFrame_error hmdis runs] at hat
  simp only [rollbackOnError, exceptionalHalt, Option.isSome_some, ite_true,
    Option.isNone_some, Bool.false_eq_true, ite_false, GasMeter.exhaust, GasMeter.rollback]
    at hat ⊢
  simp only [call, expand]
  simpa using hat

end EthLib.Execution.Evm.Logic
