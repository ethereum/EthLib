module

public import EthLib.Execution.Proofs.Evm.Logic.Effect

/-!
# Proofs: a message that runs a precompile

A message whose code address the transaction maps to a precompile runs that precompile, not code.

It does so unless the message disables precompiles, as a delegation does.

Its frame ends with the output of the precompile and the gas that its price leaves, or it halts.

The runner of the interpreter, with the one-counter gas meter, meets that assumption at every bound.

Two rules for CALL with no value read the result of a precompile from it.
-/

@[expose] public section

namespace EthLib.Execution.Evm.Logic

open EthLib.Base (Fork U256 Address toAddressMasked)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork}

/-- The frame that a message to the precompile at `address` stops in, from the frame it starts.

With precompiles disabled, or no precompile there at the fork, it stops as it is. -/
def precompileEnd {Meter : Type} [GasMeter Meter] (fork : Fork) (address : Nat)
    (evm : Evm fork Meter) : Evm fork Meter :=
  if evm.message.disablePrecompiles then { evm with running := false }
  else (runPrecompile fork address evm).getD { evm with running := false }

/-- A message that disables precompiles stops as it is. -/
@[simp] theorem precompileEnd_of_disabled {Meter : Type} [GasMeter Meter] {address : Nat}
    {evm : Evm fork Meter} (disabled : evm.message.disablePrecompiles = true) :
    precompileEnd fork address evm = { evm with running := false } := by
  simp [precompileEnd, disabled]

/-- A message that runs precompiles stops as the precompile does, or as it is if there is none. -/
@[simp] theorem precompileEnd_of_enabled {Meter : Type} [GasMeter Meter] {address : Nat}
    {evm : Evm fork Meter} (enabled : evm.message.disablePrecompiles = false) :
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
    · simp [Except.map, Functor.map, Except.pure, pure, startFrame, *]
    · split <;> rename_i ran <;>
        simp only [skip, ite_true, ite_false, not_false_eq_true, and_self] at ran <;>
        simp [Except.map, Functor.map, Except.pure, pure, *]

/-- A message to a precompile ends in the frame that the precompile stops in, after a rollback.

The message has a target, and the transaction maps its code address to that precompile.

The frame starts from the entry state and substate, after the move of the value if there is one.

A failure rolls back the state of the caller. -/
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

/-- A frame that ends the message of a CALL to an address mapped to a precompile is its run.

The message moves no value, and the frame starts from the state and the substate of the caller. -/
private theorem callPrecompile_ends {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    (precompiles : ∀ caller message child, callee caller message child →
      RunsPrecompile caller message child)
    {asked to inputStart inputSize outputStart outputSize : U256} {calleeCode : ByteArray}
    {mapped : Address} {caller : Evm fork Nat} {msg : Message fork} {child : Evm fork Nat}
    (sends : CallSends .call message memory gas state substate asked to inputStart inputSize
      outputStart outputSize calleeCode none caller msg)
    (hcallee : callee caller msg child)
    (hmap : message.txEnv.precompiles (toAddressMasked to) = some mapped)
    (hadded : Precompiles.isPrecompile fork mapped.toU256.toNat = true) :
    child = rollbackOnError caller.state (precompileEnd fork mapped.toU256.toNat
      (startFrame msg (startState fork msg caller.state) caller.substate.child msg.gas)) := by
  obtain ⟨-, -, -, -, -, -, msgTarget, msgCodeAddress, -, -, -, msgValue, -, -, -, -, msgTx⟩ :=
    sends
  -- The message runs the precompile that the transaction maps `to` to, and moves no value.
  have precompile : precompileAddress fork msg = some mapped.toU256.toNat := by
    simp [precompileAddress, msgCodeAddress, routeAddr, msgTx, hmap, hadded]
  exact precompiles _ _ _ hcallee _ (by simp [msgTarget]) precompile _ _
    (.inl ⟨by simp [msgValue], rfl, rfl⟩)

/-- CALL with no value to an address that the transaction maps to a precompile, which succeeds.

It assumes each frame that ends a message meets the assumption on precompiles.

It assumes the transaction maps `to` to `mapped`, the address of a precompile at the fork.

With the default map, which sends each address to itself, `mapped` is `to`.

It assumes the precompile returns `output` on the input range, and the message holds its price.

It also takes what a CALL with no value takes, from Berlin.

Those are the callee's code, no delegation from Pectra, room in the depth and the base gas.

The caller pushes 1 and writes the start of `output` into the output range.

It gets back the gas that the price leaves.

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
    (hcode : state.getCode (state.getAccount (toAddressMasked to)).codeHash = .ok calleeCode)
    (hdel : .pectra ≤ fork → delegatedAddress calleeCode = none)
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    (hcold : decide (toAddressMasked to ∉ substate.accessedAddresses) = cold)
    (hgas : (callBaseCost fork cold) +
      (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost ≤
        gas)
    -- Assume the transaction maps `to` to the address of a precompile that the fork has.
    (hmap : message.txEnv.precompiles (toAddressMasked to) = some mapped)
    (hadded : Precompiles.isPrecompile fork mapped.toU256.toNat = true) :
    -- The growth of memory, the gas of the message and its data.
    let expand := extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]
    let call := messageCallGas fork 0 asked.toNat gas expand.cost (callBaseCost fork cold)
    let data := memoryReadBytes (memoryExtend memory expand.expandBy) inputStart.toNat
      inputSize.toNat
    let price := (Precompiles.price fork mapped.toU256.toNat data).getD 0
    -- Assume the precompile returns `output`, and the message holds its price.
    Precompiles.run fork mapped.toU256.toNat data call.subCall = some (.ok output) →
    price ≤ call.subCall →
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
          output after := by
  intro expand call data price ran paid
  subst hcold
  refine (callKindRoute (route := none) hfork hlt hbyte
    (ofByte_of_decode (op := .call) rfl (Fork.frontier_le _)) instruction_call
    messageInstruction_call hcode hdel hdepth
    (by simpa only [routeCost, Nat.add_zero] using hgas)).toUnder.consequence
    (fun _ h => h) ?_
  rintro after ⟨caller, msg, child, sends, hcallee, -, hat⟩
  refine ⟨caller, msg, sends, ?_⟩
  have ended := callPrecompile_ends precompiles sends hcallee hmap hadded
  obtain ⟨-, -, msgGas, -, -, -, -, -, -, msgDisabled, msgData, -⟩ := sends
  -- The precompile returns its output and charges its price, so the frame has no error.
  have stops : precompileEnd fork mapped.toU256.toNat
      (startFrame msg (startState fork msg caller.state) caller.substate.child msg.gas) =
      { startFrame msg (startState fork msg caller.state) caller.substate.child msg.gas with
        gas := msg.gas - price, output, running := false } := by
    -- The message carries the data and the gas of the call.
    have runs : Precompiles.run fork mapped.toU256.toNat msg.data msg.gas = some (.ok output) := by
      rw [msgData, msgGas]
      simpa only [routeCost, Nat.add_zero] using ran
    have room : ¬msg.gas < (Precompiles.price fork mapped.toU256.toNat msg.data).getD 0 := by
      rw [msgData, msgGas]
      simpa only [routeCost, Nat.add_zero, Nat.not_lt] using paid
    simp [runPrecompile, startFrame, msgDisabled, GasMeter.gasLeft, GasMeter.charge,
      runs, room, price, data]
    rw [msgData]
  -- The frame that ends the message is that frame, since it has no error to roll back.
  rw [stops] at ended
  subst ended
  simp only [rollbackOnError, startFrame, Option.isSome_none, Bool.false_eq_true, ite_false,
    Option.isNone_none, ite_true] at hat ⊢
  simp only [call, expand, price, data]
  rw [msgGas] at hat ⊢
  simpa only [routeCost, Nat.add_zero] using hat

/-- CALL with no value to an address that the transaction maps to a precompile, which fails.

It assumes each frame that ends a message meets the assumption on precompiles.

It assumes the transaction maps `to` to `mapped`, the address of a precompile at the fork.

It assumes the precompile fails on the input range, or its price exceeds the gas of the message.

It also takes what a CALL with no value takes, from Berlin.

Those are the callee's code, no delegation from Pectra, room in the depth and the base gas.

The caller pushes 0, writes nothing into the output range, and gets back no gas.

The frame of the precompile is rolled back to the state of the caller before the call ends. -/
theorem callPrecompile_fails (hfork : .berlin ≤ fork)
    {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    -- Assume each frame that ends a message meets the assumption on precompiles.
    (precompiles : ∀ caller message child, callee caller message child →
      RunsPrecompile caller message child)
    {asked to inputStart inputSize outputStart outputSize : U256} {rest : List U256}
    {cold : Bool} {calleeCode : ByteArray} {mapped : Address}
    (hlt : pc < code.size) (hbyte : code[pc] = 0xf1)
    (hcode : state.getCode (state.getAccount (toAddressMasked to)).codeHash = .ok calleeCode)
    (hdel : .pectra ≤ fork → delegatedAddress calleeCode = none)
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    (hcold : decide (toAddressMasked to ∉ substate.accessedAddresses) = cold)
    (hgas : (callBaseCost fork cold) +
      (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost ≤
        gas)
    -- Assume the transaction maps `to` to the address of a precompile that the fork has.
    (hmap : message.txEnv.precompiles (toAddressMasked to) = some mapped)
    (hadded : Precompiles.isPrecompile fork mapped.toU256.toNat = true) :
    -- The growth of memory, the gas of the message and its data.
    let expand := extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]
    let call := messageCallGas fork 0 asked.toNat gas expand.cost (callBaseCost fork cold)
    let data := memoryReadBytes (memoryExtend memory expand.expandBy) inputStart.toNat
      inputSize.toNat
    -- Assume the precompile fails, or returns an output with a price above the gas of the message.
    ((∃ e, Precompiles.run fork mapped.toU256.toNat data call.subCall = some (.error e)) ∨
      (∃ output, Precompiles.run fork mapped.toU256.toNat data call.subCall = some (.ok output) ∧
        call.subCall < (Precompiles.price fork mapped.toU256.toNat data).getD 0)) →
    HoareUnder fork callee
      (At code message pc
        (asked :: to :: 0 :: inputStart :: inputSize :: outputStart :: outputSize :: rest)
        memory gas state substate returnData)
      fun after => ∃ caller msg e, CallSends .call message memory gas state substate asked to
          inputStart inputSize outputStart outputSize calleeCode none caller msg ∧
        -- The frame of the precompile halts with an error, which leaves no gas and no output.
        --
        -- Its state is rolled back to that of the caller.
        let child : Evm fork Nat := rollbackOnError caller.state (exceptionalHalt
          (startFrame msg (startState fork msg caller.state) caller.substate.child msg.gas) e)
        At code message (pc + 1) (0 :: rest)
          (memoryWrite (memoryExtend memory expand.expandBy) outputStart.toNat .empty)
          (gas - (call.cost + expand.cost))
          (incorporateChild fork caller child).state (incorporateChild fork caller child).substate
          .empty after := by
  intro expand call data failed
  subst hcold
  refine (callKindRoute (route := none) hfork hlt hbyte
    (ofByte_of_decode (op := .call) rfl (Fork.frontier_le _)) instruction_call
    messageInstruction_call hcode hdel hdepth
    (by simpa only [routeCost, Nat.add_zero] using hgas)).toUnder.consequence
    (fun _ h => h) ?_
  rintro after ⟨caller, msg, child, sends, hcallee, -, hat⟩
  have ended := callPrecompile_ends precompiles sends hcallee hmap hadded
  have kept := sends
  obtain ⟨-, -, msgGas, -, -, -, -, -, -, msgDisabled, msgData, -⟩ := sends
  -- The message carries the data and the gas of the call.
  have fails : (∃ e, Precompiles.run fork mapped.toU256.toNat msg.data msg.gas = some (.error e)) ∨
      (∃ output, Precompiles.run fork mapped.toU256.toNat msg.data msg.gas = some (.ok output) ∧
        msg.gas < (Precompiles.price fork mapped.toU256.toNat msg.data).getD 0) := by
    rw [msgData, msgGas]
    simpa only [routeCost, Nat.add_zero] using failed
  -- Either way the frame halts exceptionally, which leaves no gas and no output.
  have halts : ∃ e, child = rollbackOnError caller.state (exceptionalHalt
      (startFrame msg (startState fork msg caller.state) caller.substate.child msg.gas) e) := by
    rw [ended]
    rcases fails with ⟨e, runs⟩ | ⟨output, runs, over⟩
    · exact ⟨.precompile mapped.toU256.toNat, by
        simp [runPrecompile, msgDisabled, startFrame, GasMeter.gasLeft, runs]⟩
    · exact ⟨.outOfGas, by simp [runPrecompile, msgDisabled, startFrame,
        GasMeter.gasLeft, GasMeter.charge, runs, over]⟩
  obtain ⟨e, rfl⟩ := halts
  refine ⟨caller, msg, e, kept, ?_⟩
  simp only [rollbackOnError, exceptionalHalt, Option.isSome_some, ite_true, Option.isNone_some,
    Bool.false_eq_true, ite_false, GasMeter.exhaust, GasMeter.rollback] at hat ⊢
  simp only [call, expand]
  rw [msgGas] at hat ⊢
  simpa [routeCost] using hat

end EthLib.Execution.Evm.Logic
