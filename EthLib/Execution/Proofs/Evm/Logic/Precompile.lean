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
    -- The message, the state and substate before it, and those it enters.
    {message : Message fork} {state entry : TransactionState} {substate entrySubstate : Substate}
    -- A meter that holds at most the gas of the message, and the address of the precompile.
    {meter : Meter} {held : GasMeter.gasHeld meter ≤ message.gas} {address : Nat}
    -- The entry frame starts after the move of the value of the message, if it has one.
    (entered : Entered fork message state substate entry entrySubstate)
    -- From Hegotá, a message to a protocol verifier runs no precompile, by EIP-8141.
    (plain : message.codeAddress.filter (isProtocolVerifier fork) = none)
    -- The message calls the precompile at `address`.
    (precompile : precompileAddress fork message = some address) :
    -- The message ends where the precompile stops, rolled back on a failure.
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

/-- A call with no value of its own to a precompile, for each kind of call and either outcome. -/
private theorem callKindPrecompile_route
    -- The fork is Berlin or later.
    (hfork : .berlin ≤ fork)
    -- Take the kind of call, the byte at `pc` and its opcode.
    {kind : CallKind} {byte : UInt8} {op : Op}
    -- Take the assumption on the frames that end messages.
    {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    -- Assume each frame that ends a message meets the assumption on precompiles.
    (precompiles : ∀ caller message child, callee caller message child →
      RunsPrecompile caller message child)
    -- Take the operands of the call and the rest of the stack.
    {asked to inputStart inputSize outputStart outputSize : U256} {rest : List U256}
    -- Take the code of `to` and the address of the precompile that `to` maps to.
    {calleeCode : ByteArray} {mapped : Address}
    -- The counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at `pc` is `byte`.
    (hbyte : code[pc] = byte)
    -- That byte decodes to `op` at this fork.
    (decoded : Op.ofByte fork byte = some op)
    -- The opcode has no plain instruction, since it is one that may send a message.
    (hnone : instruction (Meter := Nat) fork op = none)
    -- It runs the step of a call of kind `kind`: CALL, CALLCODE, DELEGATECALL or STATICCALL.
    (hrun : messageInstruction (Meter := Nat) fork op = some (callStep kind))
    -- The state holds the code of `to`.
    (hcode : state.getCode (state.getAccount (toAddressMasked to)).codeHash = .ok calleeCode)
    -- From Pectra, that code is no delegation of EIP-7702.
    (hdel : .pectra ≤ fork → delegatedAddress fork calleeCode = none)
    -- The depth leaves room for one more frame.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The gas covers the access to `to` and the growth of memory.
    (hgas : (callBaseCost fork (AccessKind.of (toAddressMasked to) substate.accessedAddresses)) +
      (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost ≤
        gas)
    -- The transaction maps `to` to `mapped`, which the default map makes the address of `to`.
    (hmap : message.txEnv.precompiles (toAddressMasked to) = some mapped)
    -- The fork has a precompile at `mapped`.
    (hadded : Precompiles.isPrecompile fork mapped.toU256.toNat = true)
    (hverifier : isProtocolVerifier fork (toAddressMasked to) = false)
    (hpure : message.txEnv.pure = false) :
    -- Name the growth of memory and the gas of the message.
    let expand := extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]
    let call := messageCallGas fork 0 asked.toNat gas expand.cost
      (callBaseCost fork (AccessKind.of (toAddressMasked to) substate.accessedAddresses))
    -- Under the assumption on the frames that end messages, the triple holds.
    HoareUnder fork callee
      -- CALL and CALLCODE pop a value, here 0, and DELEGATECALL and STATICCALL pop none.
      (At code message pc (asked :: to :: ((if kind.sendsValue then [0] else []) ++
          inputStart :: inputSize :: outputStart :: outputSize :: rest))
        memory gas state substate returnData)
      -- It reaches a frame `after`, from a caller that sends the message of the call.
      fun after => ∃ caller msg ended, CallSends kind message memory gas state substate asked to
          inputStart inputSize outputStart outputSize calleeCode none caller msg ∧
        precompileEnd fork mapped.toU256.toNat
          -- That frame starts from the state of the caller and the child of its substate.
          (startFrame msg (startState fork msg caller.state) caller.substate.child msg.gas) =
            .ok ended ∧
        -- The frame that ends the message is where the precompile stops, rolled back on a failure.
        let child := rollbackOnError caller.state ended
        -- The frame `after` is at `pc + 1`, with 1 pushed when the precompile has no error, else 0.
        At code message (pc + 1) ((if child.error.isNone then 1 else 0) :: rest)
          -- Memory grows, and the output range holds the start of the output of the precompile.
          (memoryWrite (memoryExtend memory expand.expandBy) outputStart.toNat
            (child.output.extract 0 (min outputSize.toNat child.output.size)))
          -- The caller gets back the gas that the frame of the precompile leaves.
          (gas - (call.cost + expand.cost) + child.gas)
          -- It takes in the state and the substate of the frame of the precompile.
          (incorporateChild fork caller child).state (incorporateChild fork caller child).substate
          -- Its return data is the output of the precompile.
          child.output after := by
  intro expand call
  refine (callKindRoute (route := none) hfork hlt hbyte decoded hnone hrun hcode hdel hdepth
    (by simpa only [routeCost, Nat.add_zero] using hgas) (by simp)
    (fun h => absurd (h.symm.trans hpure) Bool.noConfusion)).toUnder.consequence
    (fun _ h => h) ?_
  rintro after ⟨caller, msg, child, sends, hcallee, -, hat⟩
  obtain ⟨-, -, -, -, -, -, msgTarget, msgCodeAddress, -, -, -, msgValue, msgTransfers, -, -, -,
    msgTx⟩ :=
    id sends
  -- The message runs the precompile that the transaction maps `to` to.
  have precompile : precompileAddress fork msg = some mapped.toU256.toNat :=
    precompileAddress_of_precompiles (code := toAddressMasked to)
      (by simp [msgCodeAddress, routeAddr])
      (by rw [msgTx]; exact hmap) hadded
  -- The code address is no protocol verifier, so the message runs the precompile.
  have plain : msg.codeAddress.filter (isProtocolVerifier fork) = none := by
    simp [msgCodeAddress, routeAddr, hverifier]
  have ended := precompiles _ _ _ hcallee _ (by simp [msgTarget]) plain precompile _ _
    (.inl ⟨by
      simp [msgValue, msgTransfers]
      exact fun h h' => absurd h' h, rfl, rfl⟩)
  -- The precompile ends with no error of the message, since the runner returned a frame.
  cases hend : precompileEnd fork mapped.toU256.toNat
      (startFrame msg (startState fork msg caller.state) caller.substate.child msg.gas) with
  | error e => rw [hend] at ended; cases ended
  | ok stopped =>
    rw [hend] at ended
    cases ended
    exact ⟨caller, msg, stopped, sends, hend, by simpa only [routeCost, Nat.add_zero] using hat⟩

/-- A precompile that succeeds on the data and gas of its message stops with its output. -/
private theorem precompileEnd_startFrame_ok {msg : Message fork} {entry : TransactionState}
    -- The substate it enters, the address of the precompile and its output.
    {entrySubstate : Substate} {address : Nat} {output : ByteArray}
    -- The message runs precompiles.
    (enabled : msg.disablePrecompiles = false)
    -- From Hegotá, ECRECOVER also checks the code of the signer, by EIP-8151, so it is not that.
    (hsigner : .hegota ≤ fork → address ≠ 0x01)
    -- The precompile returns `output` on the data and the gas of the message.
    (runs : Precompiles.run fork address msg.calldata msg.gas = some (.ok output)) :
    -- The frame stops with that output, and its gas loses the price of the precompile.
    precompileEnd fork address (startFrame msg entry entrySubstate msg.gas) =
      .ok { startFrame msg entry entrySubstate msg.gas with
        gas := msg.gas - (Precompiles.price fork address msg.calldata).getD 0, output,
        running := false } := by
  -- The gas covers the price, since a precompile with less gas fails.
  have room : ¬msg.gas < (Precompiles.price fork address msg.calldata).getD 0 := by
    obtain ⟨cost, hcost, enough⟩ := Precompiles.run_ok_price runs
    simpa [hcost] using enough
  have plainSigner : ¬(fork ≥ .hegota ∧ address = 0x01) := fun ⟨h, e⟩ => hsigner h e
  simp [precompileEnd, runPrecompile, startFrame, enabled, GasMeter.gasLeft, GasMeter.charge, runs,
    room, plainSigner, Except.map]

/-- A precompile that fails on the data and gas of its message halts its frame exceptionally. -/
private theorem precompileEnd_startFrame_error {msg : Message fork} {entry : TransactionState}
    {entrySubstate : Substate} {address : Nat} {e : Precompiles.PrecompileError}
    (enabled : msg.disablePrecompiles = false)
    (runs : Precompiles.run fork address msg.calldata msg.gas = some (.error e)) :
    precompileEnd fork address (startFrame msg entry entrySubstate msg.gas) =
      .ok (exceptionalHalt (startFrame msg entry entrySubstate msg.gas) (.precompile address)) := by
  simp [precompileEnd, runPrecompile, enabled, startFrame, GasMeter.gasLeft, runs, Except.map]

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

/-- A call that sends no value of its own to an address mapped to a precompile, which succeeds. -/
theorem callKindPrecompile
    -- The fork is Berlin or later.
    (hfork : .berlin ≤ fork)
    -- Take the kind of call, the byte at `pc` and its opcode.
    {kind : CallKind} {byte : UInt8} {op : Op}
    -- Take the assumption on the frames that end messages.
    {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    -- Assume each frame that ends a message meets the assumption on precompiles.
    (precompiles : ∀ caller message child, callee caller message child →
      RunsPrecompile caller message child)
    -- Take the operands of the call and the rest of the stack.
    {asked to inputStart inputSize outputStart outputSize : U256} {rest : List U256}
    -- Take whether `to` is cold, its code, the precompile it maps to, and the output.
    {access : AccessKind} {calleeCode : ByteArray} {mapped : Address} {output : ByteArray}
    -- The counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at `pc` is `byte`.
    (hbyte : code[pc] = byte)
    -- That byte decodes to `op` at this fork.
    (decoded : Op.ofByte fork byte = some op)
    -- The opcode has no plain instruction, since it is one that may send a message.
    (hnone : instruction (Meter := Nat) fork op = none)
    -- It runs the step of a call of kind `kind`: CALL, CALLCODE, DELEGATECALL or STATICCALL.
    (hrun : messageInstruction (Meter := Nat) fork op = some (callStep kind))
    -- The state holds the code of `to`.
    (hcode : state.getCode (state.getAccount (toAddressMasked to)).codeHash = .ok calleeCode)
    -- From Pectra, that code is no delegation of EIP-7702.
    (hdel : .pectra ≤ fork → delegatedAddress fork calleeCode = none)
    -- The depth leaves room for one more frame.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The access to `to` is cold exactly when `to` is not yet an accessed address.
    (haccess : AccessKind.of (toAddressMasked to) substate.accessedAddresses = access)
    -- The gas covers the access to `to` and the growth of memory.
    (hgas : (callBaseCost fork access) +
      (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost ≤
        gas)
    -- The transaction maps `to` to `mapped`, which the default map makes the address of `to`.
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
    let call := messageCallGas fork 0 asked.toNat gas expand.cost (callBaseCost fork access)
    let data := memoryReadBytes (memoryExtend memory expand.expandBy) inputStart.toNat
      inputSize.toNat
    let price := (Precompiles.price fork mapped.toU256.toNat data).getD 0
    -- Assume the precompile returns `output` with the gas of the message.
    Precompiles.run fork mapped.toU256.toNat data call.subCall = some (.ok output) →
    -- Under the assumption on the frames that end messages, the triple holds.
    HoareUnder fork callee
      -- CALL and CALLCODE pop a value, here 0, and DELEGATECALL and STATICCALL pop none.
      (At code message pc (asked :: to :: ((if kind.sendsValue then [0] else []) ++
          inputStart :: inputSize :: outputStart :: outputSize :: rest))
        memory gas state substate returnData)
      -- It reaches a frame `after`, from a caller that sends the message of the call.
      fun after => ∃ caller msg, CallSends kind message memory gas state substate asked to
          inputStart inputSize outputStart outputSize calleeCode none caller msg ∧
        -- The frame of the precompile stops with its output and the gas its price leaves.
        let child : Evm fork Nat :=
          { startFrame msg (startState fork msg caller.state) caller.substate.child msg.gas with
            gas := msg.gas - price, output, running := false }
        -- The frame `after` is at `pc + 1` with 1 pushed, even if `output` means no (P256VERIFY).
        At code message (pc + 1) (1 :: rest)
          -- Memory grows, and the output range holds the start of `output`.
          (memoryWrite (memoryExtend memory expand.expandBy) outputStart.toNat
            (output.extract 0 (min outputSize.toNat output.size)))
          -- The caller gets back the gas that the price leaves.
          (gas - (call.cost + expand.cost) + (call.subCall - price))
          -- It takes in the state and the substate of the frame of the precompile.
          (incorporateChild fork caller child).state (incorporateChild fork caller child).substate
          -- Its return data is `output`.
          output after := by
  intro expand call data price ran
  subst haccess
  refine (callKindPrecompile_route hfork precompiles hlt hbyte decoded hnone hrun hcode hdel hdepth
    hgas hmap hadded hverifier hpure).consequence (fun _ h => h) ?_
  rintro after ⟨caller, msg, ended, sends, hend, hat⟩
  refine ⟨caller, msg, sends, ?_⟩
  obtain ⟨-, -, msgGas, -, -, -, -, -, -, msgDisabled, msgData, -⟩ := sends
  simp only [routeCost, Nat.add_zero] at msgGas
  -- The message carries the data and the gas of the call.
  have runs :
      Precompiles.run fork mapped.toU256.toNat msg.calldata msg.gas = some (.ok output) := by
    rw [msgData, msgGas]
    exact ran
  -- So the precompile charges its price, and the frame has no error to roll back.
  have stops : precompileEnd fork mapped.toU256.toNat
      (startFrame msg (startState fork msg caller.state) caller.substate.child msg.gas) =
      .ok { startFrame msg (startState fork msg caller.state) caller.substate.child msg.gas with
        gas := msg.gas - price, output, running := false } := by
    rw [show price = (Precompiles.price fork mapped.toU256.toNat msg.calldata).getD 0 by
      rw [msgData]]
    exact precompileEnd_startFrame_ok msgDisabled hsigner runs
  rw [stops] at hend
  cases hend
  simp only [rollbackOnError, startFrame, Option.isSome_none, Bool.false_eq_true,
    ite_false, Option.isNone_none, ite_true] at hat ⊢
  rw [msgGas] at hat ⊢
  exact hat

/-- A call that sends no value of its own to an address mapped to a precompile, which fails. -/
theorem callKindPrecompile_fails
    -- The fork is Berlin or later.
    (hfork : .berlin ≤ fork)
    -- Take the kind of call, the byte at `pc` and its opcode.
    {kind : CallKind} {byte : UInt8} {op : Op}
    -- Take the assumption on the frames that end messages.
    {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    -- Assume each frame that ends a message meets the assumption on precompiles.
    (precompiles : ∀ caller message child, callee caller message child →
      RunsPrecompile caller message child)
    -- Take the operands of the call and the rest of the stack.
    {asked to inputStart inputSize outputStart outputSize : U256} {rest : List U256}
    -- Take whether `to` is cold, its code and the precompile it maps to.
    {access : AccessKind} {calleeCode : ByteArray} {mapped : Address}
    -- The counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at `pc` is `byte`.
    (hbyte : code[pc] = byte)
    -- That byte decodes to `op` at this fork.
    (decoded : Op.ofByte fork byte = some op)
    -- The opcode has no plain instruction, since it is one that may send a message.
    (hnone : instruction (Meter := Nat) fork op = none)
    -- It runs the step of a call of kind `kind`: CALL, CALLCODE, DELEGATECALL or STATICCALL.
    (hrun : messageInstruction (Meter := Nat) fork op = some (callStep kind))
    -- The state holds the code of `to`.
    (hcode : state.getCode (state.getAccount (toAddressMasked to)).codeHash = .ok calleeCode)
    -- From Pectra, that code is no delegation of EIP-7702.
    (hdel : .pectra ≤ fork → delegatedAddress fork calleeCode = none)
    -- The depth leaves room for one more frame.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The access to `to` is cold exactly when `to` is not yet an accessed address.
    (haccess : AccessKind.of (toAddressMasked to) substate.accessedAddresses = access)
    -- The gas covers the access to `to` and the growth of memory.
    (hgas : (callBaseCost fork access) +
      (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost ≤
        gas)
    -- The transaction maps `to` to `mapped`, which the default map makes the address of `to`.
    (hmap : message.txEnv.precompiles (toAddressMasked to) = some mapped)
    -- The fork has a precompile at `mapped`.
    (hadded : Precompiles.isPrecompile fork mapped.toU256.toNat = true)
    -- From Hegotá, `to` is no protocol verifier, whose call halts, by EIP-8141.
    (hverifier : isProtocolVerifier fork (toAddressMasked to) = false)
    -- A pure frame halts on CALL, by EIP-8141.
    (hpure : message.txEnv.pure = false) :
    -- The growth of memory, the gas of the message and its data.
    let expand := extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]
    let call := messageCallGas fork 0 asked.toNat gas expand.cost (callBaseCost fork access)
    let data := memoryReadBytes (memoryExtend memory expand.expandBy) inputStart.toNat
      inputSize.toNat
    -- Assume the precompile fails with the gas of the message.
    ((∃ e, Precompiles.run fork mapped.toU256.toNat data call.subCall = some (.error e)) ∨
      -- Or its price is above that gas.
      call.subCall < (Precompiles.price fork mapped.toU256.toNat data).getD 0) →
    -- Under the assumption on the frames that end messages, the triple holds.
    HoareUnder fork callee
      -- CALL and CALLCODE pop a value, here 0, and DELEGATECALL and STATICCALL pop none.
      (At code message pc (asked :: to :: ((if kind.sendsValue then [0] else []) ++
          inputStart :: inputSize :: outputStart :: outputSize :: rest))
        memory gas state substate returnData)
      -- It reaches a frame `after`, from a caller that sends the message of the call.
      fun after => ∃ caller msg, CallSends kind message memory gas state substate asked to
          inputStart inputSize outputStart outputSize calleeCode none caller msg ∧
        -- The frame of the precompile halts with its error, which leaves no gas and no output.
        let child : Evm fork Nat := rollbackOnError caller.state (exceptionalHalt
          (startFrame msg (startState fork msg caller.state) caller.substate.child msg.gas)
          (.precompile mapped.toU256.toNat))
        -- The frame `after` is at `pc + 1`, with 0 pushed.
        At code message (pc + 1) (0 :: rest)
          -- Memory grows, and nothing is written into the output range.
          (memoryWrite (memoryExtend memory expand.expandBy) outputStart.toNat .empty)
          -- The caller gets back no gas.
          (gas - (call.cost + expand.cost))
          -- It takes in that frame, whose state is rolled back to that of the caller.
          (incorporateChild fork caller child).state (incorporateChild fork caller child).substate
          -- Its return data is empty.
          .empty after := by
  intro expand call data failed
  subst haccess
  -- A price above the gas makes the precompile fail.
  obtain ⟨e, ran⟩ := exists_run_eq_error hadded failed
  refine (callKindPrecompile_route hfork precompiles hlt hbyte decoded hnone hrun hcode hdel hdepth
    hgas hmap hadded hverifier hpure).consequence (fun _ h => h) ?_
  rintro after ⟨caller, msg, ended, sends, hend, hat⟩
  refine ⟨caller, msg, sends, ?_⟩
  obtain ⟨-, -, msgGas, -, -, -, -, -, -, msgDisabled, msgData, -⟩ := sends
  simp only [routeCost, Nat.add_zero] at msgGas
  -- The message carries the data and the gas of the call, so the precompile fails on it.
  have runs : Precompiles.run fork mapped.toU256.toNat msg.calldata msg.gas = some (.error e) := by
    rw [msgData, msgGas]
    exact ran
  -- The frame halts exceptionally, which leaves no gas and no output.
  rw [precompileEnd_startFrame_error msgDisabled runs] at hend
  cases hend
  simp only [rollbackOnError, exceptionalHalt, Option.isSome_some, ite_true,
    Option.isNone_some, Bool.false_eq_true, ite_false, GasMeter.exhaust, GasMeter.rollback]
    at hat ⊢
  simp only [call, expand]
  simpa using hat

/-- CALL with no value to an address that the transaction maps to a precompile, which succeeds. -/
theorem callPrecompile
    -- The fork is Berlin or later.
    (hfork : .berlin ≤ fork)
    -- Take the assumption on the frames that end messages.
    {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    -- Assume each frame that ends a message meets the assumption on precompiles.
    (precompiles : ∀ caller message child, callee caller message child →
      RunsPrecompile caller message child)
    -- Take the operands of the call and the rest of the stack.
    {asked to inputStart inputSize outputStart outputSize : U256} {rest : List U256}
    -- Take whether `to` is cold, its code, the precompile it maps to, and the output.
    {access : AccessKind} {calleeCode : ByteArray} {mapped : Address} {output : ByteArray}
    -- The counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at `pc` is CALL.
    (hbyte : code[pc] = 0xf1)
    -- The state holds the code of `to`.
    (hcode : state.getCode (state.getAccount (toAddressMasked to)).codeHash = .ok calleeCode)
    -- From Pectra, that code is no delegation of EIP-7702.
    (hdel : .pectra ≤ fork → delegatedAddress fork calleeCode = none)
    -- The depth leaves room for one more frame.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The access to `to` is cold exactly when `to` is not yet an accessed address.
    (haccess : AccessKind.of (toAddressMasked to) substate.accessedAddresses = access)
    -- The gas covers the access to `to` and the growth of memory.
    (hgas : (callBaseCost fork access) +
      (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost ≤
        gas)
    -- The transaction maps `to` to `mapped`, which the default map makes the address of `to`.
    (hmap : message.txEnv.precompiles (toAddressMasked to) = some mapped)
    -- The fork has a precompile at `mapped`.
    (hadded : Precompiles.isPrecompile fork mapped.toU256.toNat = true)
    -- From Hegotá, `to` is no protocol verifier, whose call halts, by EIP-8141.
    (hverifier : isProtocolVerifier fork (toAddressMasked to) = false)
    -- A pure frame halts on CALL, by EIP-8141.
    (hpure : message.txEnv.pure = false)
    -- From Hegotá, ECRECOVER also checks the code of the signer, by EIP-8151, so it is not that.
    (hsigner : .hegota ≤ fork → mapped.toU256.toNat ≠ 0x01) :
    -- Name the growth of memory, the gas of the message, its data and the price of the precompile.
    let expand := extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]
    let call := messageCallGas fork 0 asked.toNat gas expand.cost (callBaseCost fork access)
    let data := memoryReadBytes (memoryExtend memory expand.expandBy) inputStart.toNat
      inputSize.toNat
    let price := (Precompiles.price fork mapped.toU256.toNat data).getD 0
    -- Assume the precompile returns `output` with the gas of the message.
    Precompiles.run fork mapped.toU256.toNat data call.subCall = some (.ok output) →
    -- Under the assumption on the frames that end messages, the triple holds.
    HoareUnder fork callee
      -- The frame is at `pc` with the operands of CALL, a value of 0, on the stack.
      (At code message pc
        (asked :: to :: 0 :: inputStart :: inputSize :: outputStart :: outputSize :: rest)
        memory gas state substate returnData)
      -- It reaches a frame `after`, from a caller that sends the message of the call.
      fun after => ∃ caller msg, CallSends .call message memory gas state substate asked to
          inputStart inputSize outputStart outputSize calleeCode none caller msg ∧
        -- The frame of the precompile stops with its output and the gas its price leaves.
        let child : Evm fork Nat :=
          { startFrame msg (startState fork msg caller.state) caller.substate.child msg.gas with
            gas := msg.gas - price, output, running := false }
        -- The frame `after` is at `pc + 1` with 1 pushed, even if `output` means no (P256VERIFY).
        At code message (pc + 1) (1 :: rest)
          -- Memory grows, and the output range holds the start of `output`.
          (memoryWrite (memoryExtend memory expand.expandBy) outputStart.toNat
            (output.extract 0 (min outputSize.toNat output.size)))
          -- The caller gets back the gas that the price leaves.
          (gas - (call.cost + expand.cost) + (call.subCall - price))
          -- It takes in the state and the substate of the frame of the precompile.
          (incorporateChild fork caller child).state (incorporateChild fork caller child).substate
          -- Its return data is `output`.
          output after :=
  callKindPrecompile (kind := .call) hfork precompiles hlt hbyte
    (ofByte_of_decode (op := .call) rfl (Fork.frontier_le _)) instruction_call
    messageInstruction_call hcode hdel hdepth haccess hgas hmap hadded hverifier hpure hsigner

/-- CALL with no value to an address that the transaction maps to a precompile, which fails. -/
theorem callPrecompile_fails
    -- The fork is Berlin or later.
    (hfork : .berlin ≤ fork)
    -- Take the assumption on the frames that end messages.
    {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    -- Assume each frame that ends a message meets the assumption on precompiles.
    (precompiles : ∀ caller message child, callee caller message child →
      RunsPrecompile caller message child)
    -- Take the operands of the call and the rest of the stack.
    {asked to inputStart inputSize outputStart outputSize : U256} {rest : List U256}
    -- Take whether `to` is cold, its code and the precompile it maps to.
    {access : AccessKind} {calleeCode : ByteArray} {mapped : Address}
    -- The counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at `pc` is CALL.
    (hbyte : code[pc] = 0xf1)
    -- The state holds the code of `to`.
    (hcode : state.getCode (state.getAccount (toAddressMasked to)).codeHash = .ok calleeCode)
    -- From Pectra, that code is no delegation of EIP-7702.
    (hdel : .pectra ≤ fork → delegatedAddress fork calleeCode = none)
    -- The depth leaves room for one more frame.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The access to `to` is cold exactly when `to` is not yet an accessed address.
    (haccess : AccessKind.of (toAddressMasked to) substate.accessedAddresses = access)
    -- The gas covers the access to `to` and the growth of memory.
    (hgas : (callBaseCost fork access) +
      (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost ≤
        gas)
    -- The transaction maps `to` to `mapped`, which the default map makes the address of `to`.
    (hmap : message.txEnv.precompiles (toAddressMasked to) = some mapped)
    -- The fork has a precompile at `mapped`.
    (hadded : Precompiles.isPrecompile fork mapped.toU256.toNat = true)
    -- From Hegotá, `to` is no protocol verifier, whose call halts, by EIP-8141.
    (hverifier : isProtocolVerifier fork (toAddressMasked to) = false)
    -- A pure frame halts on CALL, by EIP-8141.
    (hpure : message.txEnv.pure = false) :
    -- The growth of memory, the gas of the message and its data.
    let expand := extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]
    let call := messageCallGas fork 0 asked.toNat gas expand.cost (callBaseCost fork access)
    let data := memoryReadBytes (memoryExtend memory expand.expandBy) inputStart.toNat
      inputSize.toNat
    -- Assume the precompile fails with the gas of the message.
    ((∃ e, Precompiles.run fork mapped.toU256.toNat data call.subCall = some (.error e)) ∨
      -- Or its price is above that gas.
      call.subCall < (Precompiles.price fork mapped.toU256.toNat data).getD 0) →
    -- Under the assumption on the frames that end messages, the triple holds.
    HoareUnder fork callee
      -- The frame is at `pc` with the operands of CALL, a value of 0, on the stack.
      (At code message pc
        (asked :: to :: 0 :: inputStart :: inputSize :: outputStart :: outputSize :: rest)
        memory gas state substate returnData)
      -- It reaches a frame `after`, from a caller that sends the message of the call.
      fun after => ∃ caller msg, CallSends .call message memory gas state substate asked to
          inputStart inputSize outputStart outputSize calleeCode none caller msg ∧
        -- The frame of the precompile halts with its error, which leaves no gas and no output.
        let child : Evm fork Nat := rollbackOnError caller.state (exceptionalHalt
          (startFrame msg (startState fork msg caller.state) caller.substate.child msg.gas)
          (.precompile mapped.toU256.toNat))
        -- The frame `after` is at `pc + 1`, with 0 pushed.
        At code message (pc + 1) (0 :: rest)
          -- Memory grows, and nothing is written into the output range.
          (memoryWrite (memoryExtend memory expand.expandBy) outputStart.toNat .empty)
          -- The caller gets back no gas.
          (gas - (call.cost + expand.cost))
          -- It takes in that frame, whose state is rolled back to that of the caller.
          (incorporateChild fork caller child).state (incorporateChild fork caller child).substate
          -- Its return data is empty.
          .empty after :=
  callKindPrecompile_fails (kind := .call) hfork precompiles hlt hbyte
    (ofByte_of_decode (op := .call) rfl (Fork.frontier_le _)) instruction_call
    messageInstruction_call hcode hdel hdepth haccess hgas hmap hadded hverifier hpure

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

/-- CALL with a value that is not 0 to an address mapped to a precompile, for either outcome. -/
private theorem callValuePrecompile_route
    -- The fork is Berlin or later.
    (hfork : .berlin ≤ fork)
    -- Take the assumption on the frames that end messages.
    {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    -- Assume each frame that ends a message meets the assumption on precompiles.
    (precompiles : ∀ caller message child, callee caller message child →
      RunsPrecompile caller message child)
    -- Take the operands of the call and the rest of the stack.
    {asked to v inputStart inputSize outputStart outputSize : U256} {rest : List U256}
    -- Take whether `to` is cold, its code and the precompile it maps to.
    {access : AccessKind} {calleeCode : ByteArray} {mapped : Address}
    -- The counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at `pc` is CALL.
    (hbyte : code[pc] = 0xf1)
    -- The value is not 0.
    (hv : v ≠ 0)
    -- The frame may change the state.
    (hstatic : message.isStatic = false)
    -- The current account holds at least `v`.
    (hbal : v ≤ (state.getAccount message.currentTarget).balance)
    -- Assume the balance of `to` has room for `v` when `to` is another account, so `v` can move.
    (hfit : message.currentTarget ≠ toAddressMasked to →
      (state.getAccount (toAddressMasked to)).balance.toNat + v.toNat < 2 ^ 256)
    -- The state holds the code of `to`.
    (hcode : state.getCode (state.getAccount (toAddressMasked to)).codeHash = .ok calleeCode)
    -- From Pectra, that code is no delegation of EIP-7702.
    (hdel : .pectra ≤ fork → delegatedAddress fork calleeCode = none)
    -- The depth leaves room for one more frame.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The access to `to` is cold exactly when `to` is not yet an accessed address.
    (haccess : AccessKind.of (toAddressMasked to) substate.accessedAddresses = access)
    -- The gas covers the access, the value, a new account and the growth of memory.
    (hgas : (callBaseCost fork access +
            callNewAccountGas fork state (toAddressMasked to) v + callValueCost fork v) +
      (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost ≤
        gas)
    -- The transaction maps `to` to `mapped`, which the default map makes the address of `to`.
    (hmap : message.txEnv.precompiles (toAddressMasked to) = some mapped)
    -- The fork has a precompile at `mapped`.
    (hadded : Precompiles.isPrecompile fork mapped.toU256.toNat = true)
    -- From Hegotá, `to` is no protocol verifier, whose call halts, by EIP-8141.
    (hverifier : isProtocolVerifier fork (toAddressMasked to) = false)
    -- A pure frame halts on a call to an address that is no allowed precompile, by EIP-8141.
    (hpure : message.txEnv.pure = false) :
    -- `expand` and `call` are the growth of memory and the gas of the message.
    let expand := extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]
    let call := messageCallGas fork v asked.toNat gas expand.cost
      (callBaseCost fork access + callNewAccountGas fork state (toAddressMasked to) v +
        callValueCost fork v)
    -- Under the assumption on the frames that end messages, the triple holds.
    HoareUnder fork callee
      -- The frame is at `pc` with the operands of CALL, the value `v`, on the stack.
      (At code message pc
        (asked :: to :: v :: inputStart :: inputSize :: outputStart :: outputSize :: rest)
        memory gas state substate returnData)
      -- It reaches a frame `after`, with a caller, a message and the state that it enters.
      fun after => ∃ caller msg entry entrySubstate ended,
        -- The caller has recorded the reads of `to` and of the current account.
        (caller.state = (state.recordAccountRead (toAddressMasked to)).recordAccountRead
            message.currentTarget ∧
          -- It has accessed `to`.
          caller.substate = { substate with
            accessedAddresses := substate.accessedAddresses.insert (toAddressMasked to) } ∧
          -- The message has the gas of the call.
          msg.gas = call.subCall ∧
          -- It goes from the current account to `to`.
          msg.caller = message.currentTarget ∧ msg.currentTarget = toAddressMasked to ∧
          -- Its target and its code address are `to`.
          msg.target = some (toAddressMasked to) ∧ msg.codeAddress = some (toAddressMasked to) ∧
          -- It runs the code of `to`.
          msg.code = calleeCode ∧
          -- Its data is the input range of memory.
          msg.calldata = memoryReadBytes (memoryExtend memory expand.expandBy) inputStart.toNat
            inputSize.toNat ∧
          -- It carries the value `v`, and its flag to transfer the value is set.
          msg.value = v ∧ msg.shouldTransferValue = true ∧
          -- It runs one frame deeper.
          msg.depth = message.depth + 1 ∧
          -- It may change the state, and runs precompiles.
          msg.isStatic = false ∧ msg.disablePrecompiles = false ∧
          -- It is no CALLCODE.
          msg.isCallCode = false ∧
          -- It keeps the environment of the transaction.
          msg.txEnv = message.txEnv) ∧
        -- The frame of the precompile starts after the move of `v` to the address of `to`.
        Entered fork msg caller.state caller.substate.child entry entrySubstate ∧
        -- The precompile stops in `ended`, since the runner returned a frame.
        precompileEnd fork mapped.toU256.toNat (startFrame msg entry entrySubstate msg.gas) =
          .ok ended ∧
        -- The frame that ends the message is where the precompile stops, rolled back on a failure.
        let child := rollbackOnError caller.state ended
        -- The frame `after` is at `pc + 1`, with 1 pushed when the precompile has no error, else 0.
        At code message (pc + 1) ((if child.error.isNone then 1 else 0) :: rest)
          -- Memory grows, and the output range holds the start of the output of the precompile.
          (memoryWrite (memoryExtend memory expand.expandBy) outputStart.toNat
            (child.output.extract 0 (min outputSize.toNat child.output.size)))
          -- The caller gets back the gas that the frame of the precompile leaves.
          (gas - (call.cost + expand.cost) + child.gas)
          -- It takes in the state and the substate of the frame of the precompile.
          (incorporateChild fork caller child).state (incorporateChild fork caller child).substate
          -- Its return data is the output of the precompile.
          child.output after := by
  intro expand call
  refine (callValue hfork hlt hbyte hv hstatic hbal hcode hdel hdepth haccess hgas
    hpure).consequence (fun _ h => h) ?_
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
  -- The code address is no protocol verifier, so the message runs the precompile.
  have plain : msg.codeAddress.filter (isProtocolVerifier fork) = none := by
    simp [hmca, hverifier]
  have ended := precompiles _ _ _ hcallee _ (by simp [hmtg]) plain precompile _ _ entered
  -- The precompile ends with no error of the message, since the runner returned a frame.
  cases hend : precompileEnd fork mapped.toU256.toNat
      (startFrame msg entry _ msg.gas) with
  | error e => rw [hend] at ended; cases ended
  | ok stopped =>
    rw [hend] at ended
    cases ended
    exact ⟨caller, msg, entry, _, stopped, ⟨hcs, hcss, hmg, hmc, hmt, hmtg, hmca, hmcode, hmd, hmv,
      hmtr, hmdep, hmst, hmdis, hmcc, hmtx⟩, entered, hend, hat⟩

/-- CALL with a value that is not 0 to an address mapped to a precompile, which succeeds. -/
theorem callValuePrecompile
    -- The fork is Berlin or later.
    (hfork : .berlin ≤ fork)
    -- Take the assumption on the frames that end messages.
    {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    -- Assume each frame that ends a message meets the assumption on precompiles.
    (precompiles : ∀ caller message child, callee caller message child →
      RunsPrecompile caller message child)
    -- Take the operands of the call and the rest of the stack.
    {asked to v inputStart inputSize outputStart outputSize : U256} {rest : List U256}
    -- Take whether `to` is cold, its code, the precompile it maps to, and the output.
    {access : AccessKind} {calleeCode : ByteArray} {mapped : Address} {output : ByteArray}
    -- The counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at `pc` is CALL.
    (hbyte : code[pc] = 0xf1)
    -- The value is not 0.
    (hv : v ≠ 0)
    -- The frame may change the state.
    (hstatic : message.isStatic = false)
    -- The current account holds at least `v`.
    (hbal : v ≤ (state.getAccount message.currentTarget).balance)
    -- Assume the balance of `to` has room for `v` when `to` is another account, so `v` can move.
    (hfit : message.currentTarget ≠ toAddressMasked to →
      (state.getAccount (toAddressMasked to)).balance.toNat + v.toNat < 2 ^ 256)
    -- The state holds the code of `to`.
    (hcode : state.getCode (state.getAccount (toAddressMasked to)).codeHash = .ok calleeCode)
    -- From Pectra, that code is no delegation of EIP-7702.
    (hdel : .pectra ≤ fork → delegatedAddress fork calleeCode = none)
    -- The depth leaves room for one more frame.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The access to `to` is cold exactly when `to` is not yet an accessed address.
    (haccess : AccessKind.of (toAddressMasked to) substate.accessedAddresses = access)
    -- The gas covers the access, the value, a new account and the growth of memory.
    (hgas : (callBaseCost fork access +
            callNewAccountGas fork state (toAddressMasked to) v + callValueCost fork v) +
      (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost ≤
        gas)
    -- The transaction maps `to` to `mapped`, which the default map makes the address of `to`.
    (hmap : message.txEnv.precompiles (toAddressMasked to) = some mapped)
    -- The fork has a precompile at `mapped`.
    (hadded : Precompiles.isPrecompile fork mapped.toU256.toNat = true)
    -- From Hegotá, `to` is no protocol verifier, whose call halts, by EIP-8141.
    (hverifier : isProtocolVerifier fork (toAddressMasked to) = false)
    -- A pure frame halts on a call to an address that is no allowed precompile, by EIP-8141.
    (hpure : message.txEnv.pure = false)
    -- From Hegotá, ECRECOVER also checks the code of the signer, by EIP-8151, so it is not that.
    (hsigner : .hegota ≤ fork → mapped.toU256.toNat ≠ 0x01) :
    -- `expand`, `call`, `data` and `price` are memory growth, call gas, data and precompile price.
    let expand := extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]
    let call := messageCallGas fork v asked.toNat gas expand.cost
      (callBaseCost fork access + callNewAccountGas fork state (toAddressMasked to) v +
        callValueCost fork v)
    let data := memoryReadBytes (memoryExtend memory expand.expandBy) inputStart.toNat
      inputSize.toNat
    let price := (Precompiles.price fork mapped.toU256.toNat data).getD 0
    -- Assume the precompile returns `output` with the gas of the message, stipend included.
    Precompiles.run fork mapped.toU256.toNat data call.subCall = some (.ok output) →
    -- Under the assumption on the frames that end messages, the triple holds.
    HoareUnder fork callee
      -- The frame is at `pc` with the operands of CALL, the value `v`, on the stack.
      (At code message pc
        (asked :: to :: v :: inputStart :: inputSize :: outputStart :: outputSize :: rest)
        memory gas state substate returnData)
      -- It reaches a frame `after`, with a caller, a message and the state that it enters.
      fun after => ∃ caller msg entry entrySubstate,
        -- The caller has recorded the reads of `to` and of the current account.
        (caller.state = (state.recordAccountRead (toAddressMasked to)).recordAccountRead
            message.currentTarget ∧
          -- It has accessed `to`.
          caller.substate = { substate with
            accessedAddresses := substate.accessedAddresses.insert (toAddressMasked to) } ∧
          -- The message has the gas of the call.
          msg.gas = call.subCall ∧
          -- It goes from the current account to `to`.
          msg.caller = message.currentTarget ∧ msg.currentTarget = toAddressMasked to ∧
          -- Its target and its code address are `to`.
          msg.target = some (toAddressMasked to) ∧ msg.codeAddress = some (toAddressMasked to) ∧
          -- It runs the code of `to`, on the input range of memory.
          msg.code = calleeCode ∧ msg.calldata = data ∧
          -- It carries the value `v`, and its flag to transfer the value is set.
          msg.value = v ∧ msg.shouldTransferValue = true ∧
          -- It runs one frame deeper.
          msg.depth = message.depth + 1 ∧
          -- It may change the state, and runs precompiles.
          msg.isStatic = false ∧ msg.disablePrecompiles = false ∧
          -- It is no CALLCODE.
          msg.isCallCode = false ∧
          -- It keeps the environment of the transaction.
          msg.txEnv = message.txEnv) ∧
        -- The frame starts after `v` moves; from Glamsterdam a move to another account logs it.
        Entered fork msg caller.state caller.substate.child entry entrySubstate ∧
        -- The frame of the precompile stops with its output and the gas its price leaves.
        let child : Evm fork Nat :=
          { startFrame msg entry entrySubstate msg.gas with
            gas := msg.gas - price, output, running := false }
        -- The frame `after` is at `pc + 1`, with 1 pushed.
        At code message (pc + 1) (1 :: rest)
          -- Memory grows, and the output range holds the start of `output`.
          (memoryWrite (memoryExtend memory expand.expandBy) outputStart.toNat
            (output.extract 0 (min outputSize.toNat output.size)))
          -- The caller gets back the gas that the price leaves.
          (gas - (call.cost + expand.cost) + (call.subCall - price))
          -- It takes in the state and the substate of the frame of the precompile.
          (incorporateChild fork caller child).state (incorporateChild fork caller child).substate
          -- Its return data is `output`.
          output after := by
  intro expand call data price ran
  refine (callValuePrecompile_route hfork precompiles hlt hbyte hv hstatic hbal hfit hcode hdel
    hdepth haccess hgas hmap hadded hverifier hpure).consequence (fun _ h => h) ?_
  rintro after ⟨caller, msg, entry, entrySubstate, ended, sends, entered, hend, hat⟩
  refine ⟨caller, msg, entry, entrySubstate, sends, entered, ?_⟩
  obtain ⟨-, -, hmg, -, -, -, -, -, hmd, -, -, -, -, hmdis, -, -⟩ := sends
  -- The message carries the data and the gas of the call.
  have runs :
      Precompiles.run fork mapped.toU256.toNat msg.calldata msg.gas = some (.ok output) := by
    rw [hmd, hmg]
    exact ran
  -- So the precompile charges its price, and the frame has no error to roll back.
  rw [precompileEnd_startFrame_ok hmdis hsigner runs] at hend
  cases hend
  rw [hmd] at hat
  simp only [rollbackOnError, startFrame, Option.isSome_none, Bool.false_eq_true,
    ite_false, Option.isNone_none, ite_true] at hat ⊢
  rw [hmg] at hat ⊢
  exact hat

/-- CALL with a value that is not 0 to an address mapped to a precompile, which fails. -/
theorem callValuePrecompile_fails
    -- The fork is Berlin or later.
    (hfork : .berlin ≤ fork)
    -- Take the assumption on the frames that end messages.
    {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    -- Assume each frame that ends a message meets the assumption on precompiles.
    (precompiles : ∀ caller message child, callee caller message child →
      RunsPrecompile caller message child)
    -- Take the operands of the call and the rest of the stack.
    {asked to v inputStart inputSize outputStart outputSize : U256} {rest : List U256}
    -- Take whether `to` is cold, its code and the precompile it maps to.
    {access : AccessKind} {calleeCode : ByteArray} {mapped : Address}
    -- The counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at `pc` is CALL.
    (hbyte : code[pc] = 0xf1)
    -- The value is not 0.
    (hv : v ≠ 0)
    -- The frame may change the state.
    (hstatic : message.isStatic = false)
    -- The current account holds at least `v`.
    (hbal : v ≤ (state.getAccount message.currentTarget).balance)
    -- Assume the balance of `to` has room for `v` when `to` is another account, so `v` can move.
    (hfit : message.currentTarget ≠ toAddressMasked to →
      (state.getAccount (toAddressMasked to)).balance.toNat + v.toNat < 2 ^ 256)
    -- The state holds the code of `to`.
    (hcode : state.getCode (state.getAccount (toAddressMasked to)).codeHash = .ok calleeCode)
    -- From Pectra, that code is no delegation of EIP-7702.
    (hdel : .pectra ≤ fork → delegatedAddress fork calleeCode = none)
    -- The depth leaves room for one more frame.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The access to `to` is cold exactly when `to` is not yet an accessed address.
    (haccess : AccessKind.of (toAddressMasked to) substate.accessedAddresses = access)
    -- The gas covers the access, the value, a new account and the growth of memory.
    (hgas : (callBaseCost fork access +
            callNewAccountGas fork state (toAddressMasked to) v + callValueCost fork v) +
      (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost ≤
        gas)
    -- The transaction maps `to` to `mapped`, which the default map makes the address of `to`.
    (hmap : message.txEnv.precompiles (toAddressMasked to) = some mapped)
    -- The fork has a precompile at `mapped`.
    (hadded : Precompiles.isPrecompile fork mapped.toU256.toNat = true)
    -- From Hegotá, `to` is no protocol verifier, whose call halts, by EIP-8141.
    (hverifier : isProtocolVerifier fork (toAddressMasked to) = false)
    -- A pure frame halts on a call to an address that is no allowed precompile, by EIP-8141.
    (hpure : message.txEnv.pure = false) :
    -- `expand`, `call` and `data` are the growth of memory, the gas of the message and its data.
    let expand := extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]
    let call := messageCallGas fork v asked.toNat gas expand.cost
      (callBaseCost fork access + callNewAccountGas fork state (toAddressMasked to) v +
        callValueCost fork v)
    let data := memoryReadBytes (memoryExtend memory expand.expandBy) inputStart.toNat
      inputSize.toNat
    -- Assume the precompile fails with the gas of the message.
    ((∃ e, Precompiles.run fork mapped.toU256.toNat data call.subCall = some (.error e)) ∨
      -- Or its price is above that gas.
      call.subCall < (Precompiles.price fork mapped.toU256.toNat data).getD 0) →
    -- Under the assumption on the frames that end messages, the triple holds.
    HoareUnder fork callee
      -- The frame is at `pc` with the operands of CALL, the value `v`, on the stack.
      (At code message pc
        (asked :: to :: v :: inputStart :: inputSize :: outputStart :: outputSize :: rest)
        memory gas state substate returnData)
      -- It reaches a frame `after`, with a caller, a message and the state that it enters.
      fun after => ∃ caller msg entry entrySubstate,
        -- The caller has recorded the reads of `to` and of the current account.
        (caller.state = (state.recordAccountRead (toAddressMasked to)).recordAccountRead
            message.currentTarget ∧
          -- It has accessed `to`.
          caller.substate = { substate with
            accessedAddresses := substate.accessedAddresses.insert (toAddressMasked to) } ∧
          -- The message has the gas of the call.
          msg.gas = call.subCall ∧
          -- It goes from the current account to `to`.
          msg.caller = message.currentTarget ∧ msg.currentTarget = toAddressMasked to ∧
          -- Its target and its code address are `to`.
          msg.target = some (toAddressMasked to) ∧ msg.codeAddress = some (toAddressMasked to) ∧
          -- It runs the code of `to`, on the input range of memory.
          msg.code = calleeCode ∧ msg.calldata = data ∧
          -- It carries the value `v`, and its flag to transfer the value is set.
          msg.value = v ∧ msg.shouldTransferValue = true ∧
          -- It runs one frame deeper.
          msg.depth = message.depth + 1 ∧
          -- It may change the state, and runs precompiles.
          msg.isStatic = false ∧ msg.disablePrecompiles = false ∧
          -- It is no CALLCODE.
          msg.isCallCode = false ∧
          -- It keeps the environment of the transaction.
          msg.txEnv = message.txEnv) ∧
        -- The frame of the precompile starts after the move of `v` to the address of `to`.
        Entered fork msg caller.state caller.substate.child entry entrySubstate ∧
        -- The frame of the precompile halts with its error, which leaves no gas and no output.
        let child : Evm fork Nat := rollbackOnError caller.state (exceptionalHalt
          (startFrame msg entry entrySubstate msg.gas) (.precompile mapped.toU256.toNat))
        -- The frame `after` is at `pc + 1`, with 0 pushed.
        At code message (pc + 1) (0 :: rest)
          -- Memory grows, and nothing is written into the output range.
          (memoryWrite (memoryExtend memory expand.expandBy) outputStart.toNat .empty)
          -- The caller gets back no gas.
          (gas - (call.cost + expand.cost))
          -- It takes in that frame, whose state is rolled back, the moved value included.
          (incorporateChild fork caller child).state (incorporateChild fork caller child).substate
          -- Its return data is empty.
          .empty after := by
  intro expand call data failed
  -- A price above the gas makes the precompile fail.
  obtain ⟨e, ran⟩ := exists_run_eq_error hadded failed
  refine (callValuePrecompile_route hfork precompiles hlt hbyte hv hstatic hbal hfit hcode hdel
    hdepth haccess hgas hmap hadded hverifier hpure).consequence (fun _ h => h) ?_
  rintro after ⟨caller, msg, entry, entrySubstate, ended, sends, entered, hend, hat⟩
  refine ⟨caller, msg, entry, entrySubstate, sends, entered, ?_⟩
  obtain ⟨-, -, hmg, -, -, -, -, -, hmd, -, -, -, -, hmdis, -, -⟩ := sends
  -- The message carries the data and the gas of the call, so the precompile fails on it.
  have runs : Precompiles.run fork mapped.toU256.toNat msg.calldata msg.gas = some (.error e) := by
    rw [hmd, hmg]
    exact ran
  -- The frame halts exceptionally, which leaves no gas and no output.
  rw [precompileEnd_startFrame_error hmdis runs] at hend
  cases hend
  simp only [rollbackOnError, exceptionalHalt, Option.isSome_some, ite_true,
    Option.isNone_some, Bool.false_eq_true, ite_false, GasMeter.exhaust, GasMeter.rollback]
    at hat ⊢
  simp only [call, expand]
  simpa using hat

/-! ## CALLCODE with a value -/

/-- CALLCODE with a value that is not 0 to a mapped precompile, for either outcome. -/
private theorem callcodeValuePrecompile_route
    -- The fork is Berlin or later.
    (hfork : .berlin ≤ fork)
    -- Take the assumption on the frames that end messages.
    {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    -- Assume each frame that ends a message meets the assumption on precompiles.
    (precompiles : ∀ caller message child, callee caller message child →
      RunsPrecompile caller message child)
    -- Take the operands of the call and the rest of the stack.
    {asked to v inputStart inputSize outputStart outputSize : U256} {rest : List U256}
    -- Take whether `to` is cold, its code and the precompile it maps to.
    {access : AccessKind} {calleeCode : ByteArray} {mapped : Address}
    -- The counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at `pc` is CALLCODE.
    (hbyte : code[pc] = 0xf2)
    -- The value is not 0, and the frame may be static.
    (hv : v ≠ 0)
    -- The current account holds at least `v`.
    (hbal : v ≤ (state.getAccount message.currentTarget).balance)
    -- The state holds the code of `to`.
    (hcode : state.getCode (state.getAccount (toAddressMasked to)).codeHash = .ok calleeCode)
    -- From Pectra, that code is no delegation of EIP-7702.
    (hdel : .pectra ≤ fork → delegatedAddress fork calleeCode = none)
    -- The depth leaves room for one more frame.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The access to `to` is cold exactly when `to` is not yet an accessed address.
    (haccess : AccessKind.of (toAddressMasked to) substate.accessedAddresses = access)
    -- The gas covers the access, the value and the growth of memory.
    (hgas : (callBaseCost fork access + callValueCost fork v) +
      (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost ≤
        gas)
    -- The transaction maps `to` to `mapped`, which the default map makes the address of `to`.
    (hmap : message.txEnv.precompiles (toAddressMasked to) = some mapped)
    -- The fork has a precompile at `mapped`.
    (hadded : Precompiles.isPrecompile fork mapped.toU256.toNat = true)
    -- From Hegotá, `to` is no protocol verifier, whose call halts, by EIP-8141.
    (hverifier : isProtocolVerifier fork (toAddressMasked to) = false)
    -- A pure frame halts on a call to an address that is no allowed precompile, by EIP-8141.
    (hpure : message.txEnv.pure = false) :
    -- `expand` and `call` are the growth of memory and the gas of the message.
    let expand := extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]
    let call := messageCallGas fork v asked.toNat gas expand.cost
      (callBaseCost fork access + callValueCost fork v)
    -- Under the assumption on the frames that end messages, the triple holds.
    HoareUnder fork callee
      -- The frame is at `pc` with the operands of CALLCODE, the value `v`, on the stack.
      (At code message pc
        (asked :: to :: v :: inputStart :: inputSize :: outputStart :: outputSize :: rest)
        memory gas state substate returnData)
      -- It reaches a frame `after`, with a caller, a message and the state that it enters.
      fun after => ∃ caller msg entry entrySubstate ended,
        -- The caller has recorded the reads of `to` and of the current account.
        (caller.state = (state.recordAccountRead (toAddressMasked to)).recordAccountRead
            message.currentTarget ∧
          -- It has accessed `to`.
          caller.substate = { substate with
            accessedAddresses := substate.accessedAddresses.insert (toAddressMasked to) } ∧
          -- The message has the gas of the call.
          msg.gas = call.subCall ∧
          -- It goes from the current account to itself.
          msg.caller = message.currentTarget ∧ msg.currentTarget = message.currentTarget ∧
          -- Its target is the current account.
          msg.target = some message.currentTarget ∧
          -- Its code address is `to`, and it runs the code of `to`.
          msg.codeAddress = some (toAddressMasked to) ∧ msg.code = calleeCode ∧
          -- Its data is the input range of memory.
          msg.calldata = memoryReadBytes (memoryExtend memory expand.expandBy) inputStart.toNat
            inputSize.toNat ∧
          -- It carries the value `v`, and its flag to transfer the value is set.
          msg.value = v ∧ msg.shouldTransferValue = true ∧
          -- It runs one frame deeper.
          msg.depth = message.depth + 1 ∧
          -- It is static when the frame is, and runs precompiles.
          msg.isStatic = message.isStatic ∧ msg.disablePrecompiles = false ∧
          -- It is CALLCODE, and keeps the environment of the transaction.
          msg.isCallCode = true ∧ msg.txEnv = message.txEnv) ∧
        -- The frame of the precompile starts after `v` moves from the current account to itself.
        Entered fork msg caller.state caller.substate.child entry entrySubstate ∧
        -- The precompile stops in `ended`, since the runner returned a frame.
        precompileEnd fork mapped.toU256.toNat (startFrame msg entry entrySubstate msg.gas) =
          .ok ended ∧
        -- The frame that ends the message is where the precompile stops, rolled back on a failure.
        let child := rollbackOnError caller.state ended
        -- The frame `after` is at `pc + 1`, with 1 pushed when the precompile has no error, else 0.
        At code message (pc + 1) ((if child.error.isNone then 1 else 0) :: rest)
          -- Memory grows, and the output range holds the start of the output of the precompile.
          (memoryWrite (memoryExtend memory expand.expandBy) outputStart.toNat
            (child.output.extract 0 (min outputSize.toNat child.output.size)))
          -- The caller gets back the gas that the frame of the precompile leaves.
          (gas - (call.cost + expand.cost) + child.gas)
          -- It takes in the state and the substate of the frame of the precompile.
          (incorporateChild fork caller child).state (incorporateChild fork caller child).substate
          -- Its return data is the output of the precompile.
          child.output after := by
  intro expand call
  refine (callcodeValue hfork hlt hbyte hbal hcode hdel hdepth haccess hgas hpure).consequence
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
  -- The code address is no protocol verifier, so the message runs the precompile.
  have plain : msg.codeAddress.filter (isProtocolVerifier fork) = none := by
    simp [hmca, hverifier]
  have ended := precompiles _ _ _ hcallee _ (by simp [hmtg]) plain precompile _ _ entered
  -- The precompile ends with no error of the message, since the runner returned a frame.
  cases hend : precompileEnd fork mapped.toU256.toNat
      (startFrame msg entry _ msg.gas) with
  | error e => rw [hend] at ended; cases ended
  | ok stopped =>
    rw [hend] at ended
    cases ended
    exact ⟨caller, msg, entry, _, stopped, ⟨hcs, hcss, hmg, hmc, hmt, hmtg, hmca, hmcode, hmd, hmv,
      hmtr, hmdep, hmst, hmdis, hmcc, hmtx⟩, entered, hend, hat⟩

/-- CALLCODE with a value that is not 0 to an address mapped to a precompile, which succeeds. -/
theorem callcodeValuePrecompile
    -- The fork is Berlin or later.
    (hfork : .berlin ≤ fork)
    -- Take the assumption on the frames that end messages.
    {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    -- Assume each frame that ends a message meets the assumption on precompiles.
    (precompiles : ∀ caller message child, callee caller message child →
      RunsPrecompile caller message child)
    -- Take the operands of the call and the rest of the stack.
    {asked to v inputStart inputSize outputStart outputSize : U256} {rest : List U256}
    -- Take whether `to` is cold, its code, the precompile it maps to, and the output.
    {access : AccessKind} {calleeCode : ByteArray} {mapped : Address} {output : ByteArray}
    -- The counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at `pc` is CALLCODE.
    (hbyte : code[pc] = 0xf2)
    -- The value is not 0, and the frame may be static.
    (hv : v ≠ 0)
    -- The current account holds at least `v`.
    (hbal : v ≤ (state.getAccount message.currentTarget).balance)
    -- The state holds the code of `to`.
    (hcode : state.getCode (state.getAccount (toAddressMasked to)).codeHash = .ok calleeCode)
    -- From Pectra, that code is no delegation of EIP-7702.
    (hdel : .pectra ≤ fork → delegatedAddress fork calleeCode = none)
    -- The depth leaves room for one more frame.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The access to `to` is cold exactly when `to` is not yet an accessed address.
    (haccess : AccessKind.of (toAddressMasked to) substate.accessedAddresses = access)
    -- The gas covers the access, the value and the growth of memory.
    (hgas : (callBaseCost fork access + callValueCost fork v) +
      (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost ≤
        gas)
    -- The transaction maps `to` to `mapped`, which the default map makes the address of `to`.
    (hmap : message.txEnv.precompiles (toAddressMasked to) = some mapped)
    -- The fork has a precompile at `mapped`.
    (hadded : Precompiles.isPrecompile fork mapped.toU256.toNat = true)
    -- From Hegotá, `to` is no protocol verifier, whose call halts, by EIP-8141.
    (hverifier : isProtocolVerifier fork (toAddressMasked to) = false)
    -- A pure frame halts on a call to an address that is no allowed precompile, by EIP-8141.
    (hpure : message.txEnv.pure = false)
    -- From Hegotá, ECRECOVER also checks the code of the signer, by EIP-8151, so it is not that.
    (hsigner : .hegota ≤ fork → mapped.toU256.toNat ≠ 0x01) :
    -- `expand`, `call`, `data` and `price` are memory growth, call gas, data and precompile price.
    let expand := extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]
    let call := messageCallGas fork v asked.toNat gas expand.cost
      (callBaseCost fork access + callValueCost fork v)
    let data := memoryReadBytes (memoryExtend memory expand.expandBy) inputStart.toNat
      inputSize.toNat
    let price := (Precompiles.price fork mapped.toU256.toNat data).getD 0
    -- Assume the precompile returns `output` with the gas of the message, stipend included.
    Precompiles.run fork mapped.toU256.toNat data call.subCall = some (.ok output) →
    -- Under the assumption on the frames that end messages, the triple holds.
    HoareUnder fork callee
      -- The frame is at `pc` with the operands of CALLCODE, the value `v`, on the stack.
      (At code message pc
        (asked :: to :: v :: inputStart :: inputSize :: outputStart :: outputSize :: rest)
        memory gas state substate returnData)
      -- It reaches a frame `after`, with a caller, a message and the state that it enters.
      fun after => ∃ caller msg entry entrySubstate,
        -- The caller has recorded the reads of `to` and of the current account.
        (caller.state = (state.recordAccountRead (toAddressMasked to)).recordAccountRead
            message.currentTarget ∧
          -- It has accessed `to`.
          caller.substate = { substate with
            accessedAddresses := substate.accessedAddresses.insert (toAddressMasked to) } ∧
          -- The message has the gas of the call.
          msg.gas = call.subCall ∧
          -- It goes from the current account to itself.
          msg.caller = message.currentTarget ∧ msg.currentTarget = message.currentTarget ∧
          -- Its target is the current account.
          msg.target = some message.currentTarget ∧
          -- Its code address is `to`, and it runs the code of `to`.
          msg.codeAddress = some (toAddressMasked to) ∧ msg.code = calleeCode ∧
          -- Its data is the input range of memory.
          msg.calldata = data ∧
          -- It carries the value `v`, and its flag to transfer the value is set.
          msg.value = v ∧ msg.shouldTransferValue = true ∧
          -- It runs one frame deeper.
          msg.depth = message.depth + 1 ∧
          -- It is static when the frame is, and runs precompiles.
          msg.isStatic = message.isStatic ∧ msg.disablePrecompiles = false ∧
          -- It is CALLCODE, and keeps the environment of the transaction.
          msg.isCallCode = true ∧ msg.txEnv = message.txEnv) ∧
        -- The frame of the precompile starts after `v` moves from the current account to itself.
        Entered fork msg caller.state caller.substate.child entry entrySubstate ∧
        -- The frame of the precompile stops with its output and the gas its price leaves.
        let child : Evm fork Nat :=
          { startFrame msg entry entrySubstate msg.gas with
            gas := msg.gas - price, output, running := false }
        -- The frame `after` is at `pc + 1`, with 1 pushed.
        At code message (pc + 1) (1 :: rest)
          -- Memory grows, and the output range holds the start of `output`.
          (memoryWrite (memoryExtend memory expand.expandBy) outputStart.toNat
            (output.extract 0 (min outputSize.toNat output.size)))
          -- The caller gets back the gas that the price leaves.
          (gas - (call.cost + expand.cost) + (call.subCall - price))
          -- It takes in the state and the substate of the frame of the precompile.
          (incorporateChild fork caller child).state (incorporateChild fork caller child).substate
          -- Its return data is `output`.
          output after := by
  intro expand call data price ran
  refine (callcodeValuePrecompile_route hfork precompiles hlt hbyte hv hbal hcode hdel hdepth
    haccess hgas hmap hadded hverifier hpure).consequence (fun _ h => h) ?_
  rintro after ⟨caller, msg, entry, entrySubstate, ended, sends, entered, hend, hat⟩
  refine ⟨caller, msg, entry, entrySubstate, sends, entered, ?_⟩
  obtain ⟨-, -, hmg, -, -, -, -, -, hmd, -, -, -, -, hmdis, -, -⟩ := sends
  -- The message carries the data and the gas of the call.
  have runs :
      Precompiles.run fork mapped.toU256.toNat msg.calldata msg.gas = some (.ok output) := by
    rw [hmd, hmg]
    exact ran
  -- So the precompile charges its price, and the frame has no error to roll back.
  rw [precompileEnd_startFrame_ok hmdis hsigner runs] at hend
  cases hend
  rw [hmd] at hat
  simp only [rollbackOnError, startFrame, Option.isSome_none, Bool.false_eq_true,
    ite_false, Option.isNone_none, ite_true] at hat ⊢
  rw [hmg] at hat ⊢
  exact hat

/-- CALLCODE with a value that is not 0 to an address mapped to a precompile, which fails. -/
theorem callcodeValuePrecompile_fails
    -- The fork is Berlin or later.
    (hfork : .berlin ≤ fork)
    -- Take the assumption on the frames that end messages.
    {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    -- Assume each frame that ends a message meets the assumption on precompiles.
    (precompiles : ∀ caller message child, callee caller message child →
      RunsPrecompile caller message child)
    -- Take the operands of the call and the rest of the stack.
    {asked to v inputStart inputSize outputStart outputSize : U256} {rest : List U256}
    -- Take whether `to` is cold, its code and the precompile it maps to.
    {access : AccessKind} {calleeCode : ByteArray} {mapped : Address}
    -- The counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at `pc` is CALLCODE.
    (hbyte : code[pc] = 0xf2)
    -- The value is not 0, and the frame may be static.
    (hv : v ≠ 0)
    -- The current account holds at least `v`.
    (hbal : v ≤ (state.getAccount message.currentTarget).balance)
    -- The state holds the code of `to`.
    (hcode : state.getCode (state.getAccount (toAddressMasked to)).codeHash = .ok calleeCode)
    -- From Pectra, that code is no delegation of EIP-7702.
    (hdel : .pectra ≤ fork → delegatedAddress fork calleeCode = none)
    -- The depth leaves room for one more frame.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The access to `to` is cold exactly when `to` is not yet an accessed address.
    (haccess : AccessKind.of (toAddressMasked to) substate.accessedAddresses = access)
    -- The gas covers the access, the value and the growth of memory.
    (hgas : (callBaseCost fork access + callValueCost fork v) +
      (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost ≤
        gas)
    -- The transaction maps `to` to `mapped`, which the default map makes the address of `to`.
    (hmap : message.txEnv.precompiles (toAddressMasked to) = some mapped)
    -- The fork has a precompile at `mapped`.
    (hadded : Precompiles.isPrecompile fork mapped.toU256.toNat = true)
    -- From Hegotá, `to` is no protocol verifier, whose call halts, by EIP-8141.
    (hverifier : isProtocolVerifier fork (toAddressMasked to) = false)
    -- A pure frame halts on a call to an address that is no allowed precompile, by EIP-8141.
    (hpure : message.txEnv.pure = false) :
    -- `expand`, `call` and `data` are the growth of memory, the gas of the message and its data.
    let expand := extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]
    let call := messageCallGas fork v asked.toNat gas expand.cost
      (callBaseCost fork access + callValueCost fork v)
    let data := memoryReadBytes (memoryExtend memory expand.expandBy) inputStart.toNat
      inputSize.toNat
    -- Assume the precompile fails with the gas of the message.
    ((∃ e, Precompiles.run fork mapped.toU256.toNat data call.subCall = some (.error e)) ∨
      -- Or its price is above that gas.
      call.subCall < (Precompiles.price fork mapped.toU256.toNat data).getD 0) →
    -- Under the assumption on the frames that end messages, the triple holds.
    HoareUnder fork callee
      -- The frame is at `pc` with the operands of CALLCODE, the value `v`, on the stack.
      (At code message pc
        (asked :: to :: v :: inputStart :: inputSize :: outputStart :: outputSize :: rest)
        memory gas state substate returnData)
      -- It reaches a frame `after`, with a caller, a message and the state that it enters.
      fun after => ∃ caller msg entry entrySubstate,
        -- The caller has recorded the reads of `to` and of the current account.
        (caller.state = (state.recordAccountRead (toAddressMasked to)).recordAccountRead
            message.currentTarget ∧
          -- It has accessed `to`.
          caller.substate = { substate with
            accessedAddresses := substate.accessedAddresses.insert (toAddressMasked to) } ∧
          -- The message has the gas of the call.
          msg.gas = call.subCall ∧
          -- It goes from the current account to itself.
          msg.caller = message.currentTarget ∧ msg.currentTarget = message.currentTarget ∧
          -- Its target is the current account.
          msg.target = some message.currentTarget ∧
          -- Its code address is `to`, and it runs the code of `to`.
          msg.codeAddress = some (toAddressMasked to) ∧ msg.code = calleeCode ∧
          -- Its data is the input range of memory.
          msg.calldata = data ∧
          -- It carries the value `v`, and its flag to transfer the value is set.
          msg.value = v ∧ msg.shouldTransferValue = true ∧
          -- It runs one frame deeper.
          msg.depth = message.depth + 1 ∧
          -- It is static when the frame is, and runs precompiles.
          msg.isStatic = message.isStatic ∧ msg.disablePrecompiles = false ∧
          -- It is CALLCODE, and keeps the environment of the transaction.
          msg.isCallCode = true ∧ msg.txEnv = message.txEnv) ∧
        -- The frame of the precompile starts after `v` moves from the current account to itself.
        Entered fork msg caller.state caller.substate.child entry entrySubstate ∧
        -- The frame of the precompile halts with its error, which leaves no gas and no output.
        let child : Evm fork Nat := rollbackOnError caller.state (exceptionalHalt
          (startFrame msg entry entrySubstate msg.gas) (.precompile mapped.toU256.toNat))
        -- The frame `after` is at `pc + 1`, with 0 pushed.
        At code message (pc + 1) (0 :: rest)
          -- Memory grows, and nothing is written into the output range.
          (memoryWrite (memoryExtend memory expand.expandBy) outputStart.toNat .empty)
          -- The caller gets back no gas.
          (gas - (call.cost + expand.cost))
          -- It takes in that frame, whose state is rolled back to that of the caller.
          (incorporateChild fork caller child).state (incorporateChild fork caller child).substate
          -- Its return data is empty.
          .empty after := by
  intro expand call data failed
  -- A price above the gas makes the precompile fail.
  obtain ⟨e, ran⟩ := exists_run_eq_error hadded failed
  refine (callcodeValuePrecompile_route hfork precompiles hlt hbyte hv hbal hcode hdel hdepth
    haccess hgas hmap hadded hverifier hpure).consequence (fun _ h => h) ?_
  rintro after ⟨caller, msg, entry, entrySubstate, ended, sends, entered, hend, hat⟩
  refine ⟨caller, msg, entry, entrySubstate, sends, entered, ?_⟩
  obtain ⟨-, -, hmg, -, -, -, -, -, hmd, -, -, -, -, hmdis, -, -⟩ := sends
  -- The message carries the data and the gas of the call, so the precompile fails on it.
  have runs : Precompiles.run fork mapped.toU256.toNat msg.calldata msg.gas = some (.error e) := by
    rw [hmd, hmg]
    exact ran
  -- The frame halts exceptionally, which leaves no gas and no output.
  rw [precompileEnd_startFrame_error hmdis runs] at hend
  cases hend
  simp only [rollbackOnError, exceptionalHalt, Option.isSome_some, ite_true,
    Option.isNone_some, Bool.false_eq_true, ite_false, GasMeter.exhaust, GasMeter.rollback]
    at hat ⊢
  simp only [call, expand]
  simpa using hat

end EthLib.Execution.Evm.Logic
