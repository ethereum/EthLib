module

public import EthLib.Execution.Proofs.Evm.Logic.Effect
import EthLib.Execution.Proofs.Evm.Precompiles.Table

/-!
# Proofs: a message that runs a precompile

A message whose code address the transaction maps to a precompile runs that precompile, not code.

It does so unless the message disables precompiles, as a delegation does.

The runner of the interpreter, with the one-counter gas meter, provably runs it so.

Two rules for CALL with no value read the result of a precompile from it.
-/

@[expose] public section

namespace EthLib.Execution.Evm.Logic

open EthLib.Base (Fork U256 Address toAddressMasked)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork}

/-- The frame that a message to the precompile at `address` stops in, from the frame it starts in.

With precompiles disabled, or no precompile there at the fork, it stops as it is.

From Hegotá, the check of the signer of ECRECOVER can fail, and then so does the message. -/
def precompileEnd {Meter : Type} [GasMeter Meter] (fork : Fork) (address : Nat)
    (evm : Evm fork Meter) : Except EvmError (Evm fork Meter) :=
  if evm.message.disablePrecompiles then .ok { evm with running := false }
  else (runPrecompile fork address evm).map (·.getD { evm with running := false })

/-- A message that disables precompiles stops as it is. -/
@[simp] theorem precompileEnd_of_disablePrecompiles {Meter : Type} [GasMeter Meter]
    {address : Nat} {evm : Evm fork Meter} (disabled : evm.message.disablePrecompiles = true) :
    precompileEnd fork address evm = .ok { evm with running := false } := by
  simp [precompileEnd, disabled]

/-- A message that runs precompiles stops as the precompile does, or as it is if there is none. -/
@[simp] theorem precompileEnd_of_not_disablePrecompiles {Meter : Type} [GasMeter Meter]
    {address : Nat} {evm : Evm fork Meter} (enabled : evm.message.disablePrecompiles = false) :
    precompileEnd fork address evm =
      (runPrecompile fork address evm).map (·.getD { evm with running := false }) := by
  simp [precompileEnd, enabled]

/-- A message to a precompile ends in the frame that the precompile stops in, from its entry frame.

The entry frame starts after the move of the value of the message, if it has one.

The frame that ends the message is rolled back on a failure.

Its code address is no protocol verifier, whose message runs no precompile. -/
theorem processMessage_map_val_precompile {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    {message : Message fork} {state entry : TransactionState} {substate entrySubstate : Substate}
    {meter : Meter} {held : GasMeter.gasHeld meter ≤ message.gas} {address : Nat}
    (entered : Entered fork message state substate entry entrySubstate)
    -- From Hegotá, a message to a protocol verifier runs no precompile, by EIP-8141.
    (plain : message.codeAddress.filter (isProtocolVerifier fork) = none)
    (precompile : precompileAddress fork message = some address) :
    (processMessage fork message state substate meter held).map Subtype.val =
      (precompileEnd fork address (startFrame message entry entrySubstate meter)).map
        (rollbackOnError state) := by
  -- The frame starts with the message itself, which decides whether precompiles run.
  have own : ∀ entry entrySubstate,
      (startFrame message entry entrySubstate meter).message = message := fun _ _ => rfl
  rw [processMessage, processMessageWith.eq_def]
  -- The value moves first, if there is one, and the frame starts from the entry state.
  rcases entered with ⟨skip, rfl, rfl⟩ | ⟨skip, moved, rfl⟩
  case' inl => simp only [skip, ite_false, pure_bind, plain, precompile]
  case' inr =>
    simp only [skip, ne_eq, not_false_eq_true, and_self, ite_true, moved, Except.mapError,
      liftExcept, pure_bind, plain, precompile]
  -- Then the precompile runs, unless the message disables precompiles.
  all_goals
    split
    · rename_i disabled
      simp [Except.map, Functor.map, Except.pure, pure, startFrame, precompileEnd, disabled]
    · rename_i enabled
      split <;> rename_i ran <;>
        simp only [skip, ite_true, ite_false, not_false_eq_true, and_self] at ran <;>
        simp [Except.map, Functor.map, Except.pure, pure, precompileEnd, own, enabled, ran,
          throw, throwThe, MonadExceptOf.throw]

/-- A message to a precompile ends where the precompile stops, rolled back on a failure.

The message has a target, and the transaction maps its code address to that precompile.

Its code address is no protocol verifier, whose message runs no precompile.

The frame starts from the entry state and substate, after the move of the value if there is one. -/
def RunsPrecompile (caller : Evm fork Nat) (message : Message fork) (child : Evm fork Nat) : Prop :=
  ∀ address, message.target.isSome →
    message.codeAddress.filter (isProtocolVerifier fork) = none →
    precompileAddress fork message = some address →
    ∀ entry entrySubstate,
      Entered fork message caller.state caller.substate.child entry entrySubstate →
      .ok child =
        (precompileEnd fork address (startFrame message entry entrySubstate message.gas)).map
          (rollbackOnError caller.state)

/-- The runner of the interpreter, with the one-counter meter, meets the assumption on precompiles.

It does so at every bound.

A precompile sends no message, so no induction on the bound is needed. -/
theorem meets_runsPrecompile (bound : Nat) :
    Meets (RunsPrecompile (fork := fork)) (processRunner fork bound) := by
  refine ⟨fun caller message _ child ran address htarget plain precompile entry entrySubstate
    entered => ?_, (meets_process fork bound).aborts⟩
  obtain ⟨target, ht⟩ := Option.isSome_iff_exists.mp htarget
  simp only [processRunner, ht] at ran
  have h := processMessage_map_val_precompile
    (meter := GasMeter.start message.gas message.reservoir)
    (held := Nat.le_of_eq (LawfulGasMeter.gasHeld_start (Meter := Nat) _ _)) entered plain
    precompile
  rw [ran] at h
  exact h

variable {code : ByteArray} {message : Message fork} {pc : Nat} {memory : ByteArray} {gas : Nat}
  {state : TransactionState} {substate : Substate} {returnData : ByteArray}

/-- CALL with no value to an address that the transaction maps to a precompile, either outcome.

The frame that ends the message is where the precompile stops, rolled back on a failure.

It starts from the state of the caller and the child of its substate. -/
private theorem callPrecompile_route (hfork : .berlin ≤ fork)
    {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    (precompiles : ∀ caller message child, callee caller message child →
      RunsPrecompile caller message child)
    {asked to inputStart inputSize outputStart outputSize : U256} {rest : List U256}
    {calleeCode : ByteArray} {mapped : Address}
    (hlt : pc < code.size) (hbyte : code[pc] = 0xf1)
    (hcode : state.getCode (state.getAccount (toAddressMasked to)).codeHash = .ok calleeCode)
    (hdel : .pectra ≤ fork → delegatedAddress fork calleeCode = none)
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    (hgas : (callBaseCost fork (decide (toAddressMasked to ∉ substate.accessedAddresses))) +
      (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost ≤
        gas)
    (hmap : message.txEnv.precompiles (toAddressMasked to) = some mapped)
    (hadded : Precompiles.isPrecompile fork mapped.toU256.toNat = true)
    (hverifier : isProtocolVerifier fork (toAddressMasked to) = false)
    (hpure : message.txEnv.pure = false) :
    let expand := extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]
    let call := messageCallGas fork 0 asked.toNat gas expand.cost
      (callBaseCost fork (decide (toAddressMasked to ∉ substate.accessedAddresses)))
    HoareUnder fork callee
      (At code message pc
        (asked :: to :: 0 :: inputStart :: inputSize :: outputStart :: outputSize :: rest)
        memory gas state substate returnData)
      fun after => ∃ caller msg ended, CallSends .call message memory gas state substate asked to
          inputStart inputSize outputStart outputSize calleeCode none caller msg ∧
        precompileEnd fork mapped.toU256.toNat
          (startFrame msg (startState fork msg caller.state) caller.substate.child msg.gas) =
            .ok ended ∧
        let child := rollbackOnError caller.state ended
        At code message (pc + 1) ((if child.error.isNone then 1 else 0) :: rest)
          (memoryWrite (memoryExtend memory expand.expandBy) outputStart.toNat
            (child.output.extract 0 (min outputSize.toNat child.output.size)))
          (gas - (call.cost + expand.cost) + child.gas)
          (incorporateChild fork caller child).state (incorporateChild fork caller child).substate
          child.output after := by
  intro expand call
  refine (callKindRoute (route := none) hfork hlt hbyte
    (ofByte_of_decode (op := .call) rfl (Fork.frontier_le _)) instruction_call
    messageInstruction_call hcode hdel hdepth
    (by simpa only [routeCost, Nat.add_zero] using hgas) (by simp)
    (fun h => absurd (h.symm.trans hpure) Bool.noConfusion)).toUnder.consequence
    (fun _ h => h) ?_
  rintro after ⟨caller, msg, child, sends, hcallee, -, hat⟩
  obtain ⟨-, -, -, -, -, -, msgTarget, msgCodeAddress, -, -, -, msgValue, -, -, -, -, msgTx⟩ :=
    id sends
  -- The message runs the precompile that the transaction maps `to` to, and moves no value.
  have precompile : precompileAddress fork msg = some mapped.toU256.toNat :=
    precompileAddress_of_precompiles (code := toAddressMasked to)
      (by simp [msgCodeAddress, routeAddr])
      (by rw [msgTx]; exact hmap) hadded
  -- The code address is no protocol verifier, so the message runs the precompile.
  have plain : msg.codeAddress.filter (isProtocolVerifier fork) = none := by
    simp [msgCodeAddress, routeAddr, hverifier]
  have ended := precompiles _ _ _ hcallee _ (by simp [msgTarget]) plain precompile _ _
    (.inl ⟨by simp [msgValue], rfl, rfl⟩)
  -- The precompile ends with no error of the message, since the runner returned a frame.
  cases hend : precompileEnd fork mapped.toU256.toNat
      (startFrame msg (startState fork msg caller.state) caller.substate.child msg.gas) with
  | error e => rw [hend] at ended; cases ended
  | ok stopped =>
    rw [hend] at ended
    cases ended
    exact ⟨caller, msg, stopped, sends, hend, by simpa only [routeCost, Nat.add_zero] using hat⟩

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
    (hdel : .pectra ≤ fork → delegatedAddress fork calleeCode = none)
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
    (hadded : Precompiles.isPrecompile fork mapped.toU256.toNat = true)
    -- From Hegotá, `to` is no protocol verifier, whose call halts, by EIP-8141.
    (hverifier : isProtocolVerifier fork (toAddressMasked to) = false)
    -- A pure frame halts on CALL, by EIP-8141.
    (hpure : message.txEnv.pure = false)
    -- From Hegotá, ECRECOVER also checks the code of the signer, by EIP-8151, so it is not that.
    (hsigner : .hegota ≤ fork → mapped.toU256.toNat ≠ 0x01) :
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
          output after := by
  intro expand call data price ran
  subst hcold
  refine (callPrecompile_route hfork precompiles hlt hbyte hcode hdel hdepth hgas hmap
    hadded hverifier hpure).consequence (fun _ h => h) ?_
  rintro after ⟨caller, msg, ended, sends, hend, hat⟩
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
      .ok { startFrame msg (startState fork msg caller.state) caller.substate.child msg.gas with
        gas := msg.gas - price, output, running := false } := by
    rw [show price = (Precompiles.price fork mapped.toU256.toNat msg.data).getD 0 by
      rw [msgData]]
    have plainSigner : ¬(fork ≥ .hegota ∧ mapped.toU256.toNat = 0x01) :=
      fun ⟨h, e⟩ => hsigner h e
    simp [precompileEnd, runPrecompile, startFrame, msgDisabled, GasMeter.gasLeft, GasMeter.charge,
      runs, room, plainSigner, Except.map]
  rw [stops] at hend
  cases hend
  simp only [rollbackOnError, startFrame, Option.isSome_none, Bool.false_eq_true,
    ite_false, Option.isNone_none, ite_true] at hat ⊢
  rw [msgGas] at hat ⊢
  exact hat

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
    (hdel : .pectra ≤ fork → delegatedAddress fork calleeCode = none)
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
    (hadded : Precompiles.isPrecompile fork mapped.toU256.toNat = true)
    -- From Hegotá, `to` is no protocol verifier, whose call halts, by EIP-8141.
    (hverifier : isProtocolVerifier fork (toAddressMasked to) = false)
    -- A pure frame halts on CALL, by EIP-8141.
    (hpure : message.txEnv.pure = false) :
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
  refine (callPrecompile_route hfork precompiles hlt hbyte hcode hdel hdepth hgas hmap
    hadded hverifier hpure).consequence (fun _ h => h) ?_
  rintro after ⟨caller, msg, ended, sends, hend, hat⟩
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
      .ok (exceptionalHalt
        (startFrame msg (startState fork msg caller.state) caller.substate.child msg.gas)
        (.precompile mapped.toU256.toNat)) := by
    simp [precompileEnd, runPrecompile, msgDisabled, startFrame, GasMeter.gasLeft, runs,
      Except.map]
  rw [halts] at hend
  cases hend
  simp only [rollbackOnError, exceptionalHalt, Option.isSome_some, ite_true,
    Option.isNone_some, Bool.false_eq_true, ite_false, GasMeter.exhaust, GasMeter.rollback]
    at hat ⊢
  simp only [call, expand]
  simpa using hat

end EthLib.Execution.Evm.Logic
