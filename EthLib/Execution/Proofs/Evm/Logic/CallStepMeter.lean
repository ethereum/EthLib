module

public import EthLib.Execution.Proofs.Evm.Logic.CallSteps

/-!
# Proofs: the step of GAS and of a call under any gas meter

GAS fails, or pushes the gas left once it has paid.

A call that sends no value of its own, along a route, fails, sends no message, or sends one.

Both hold for every meter of gas, so they cover the state gas of Glamsterdam too.
-/

@[expose] public section

namespace EthLib.Execution.Evm.Logic

open EthLib.Base (Fork U256 Address toAddressMasked)
open GasCosts
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-! ## GAS -/

/-- The step of GAS fails, or pays its price and pushes the gas left after it. -/
theorem step_gas_cases {evm : Evm fork Meter}
    -- The program counter is inside the code, at the byte of GAS.
    (hlt : evm.pc < evm.code.size) (hbyte : evm.code[evm.pc] = 0x5a) :
    -- The step fails, or halts the frame with an error.
    StepFails (step fork evm) ∨
      -- Otherwise the meter pays the price of GAS, which gives the meter `meter`.
      ∃ meter, GasMeter.charge evm.gas OPCODE_GAS = .ok meter ∧
        -- The stack gains the gas left of that meter on top.
        ∃ stack : Stack, stack.val = .ofNat 256 (GasMeter.gasLeft meter) :: evm.stack.val ∧
          -- The frame goes on at the next byte, with that meter and that stack.
          step fork evm = .ok (.next { evm with pc := evm.pc + 1, gas := meter, stack }) := by
  -- The byte decodes to GAS at every fork, and GAS runs as an instruction that reads the frame.
  have hdec : Op.ofByte fork evm.code[evm.pc] = some .gas := by
    rw [hbyte]
    exact ofByte_of_decode rfl (Nat.zero_le _)
  have hrun : instruction (Meter := Meter) fork .gas =
      some (readFrame OPCODE_GAS fun evm => .ofNat 256 (GasMeter.gasLeft evm.gas)) := by
    simp [instruction, stackOnlyStep, controlFlowStep, HOrElse.hOrElse, OrElse.orElse,
      Option.orElse]
  rw [step_of_instruction hlt hdec hrun (fun _ => rfl)]
  -- The charge fails, or gives the meter `meter`.
  cases hc : GasMeter.charge evm.gas OPCODE_GAS with
  | error e =>
    refine .inl (.inl ⟨e, ?_⟩)
    simp [readFrame, chargeGas, hc, bind, Except.bind, Functor.map, Except.map]
  | ok meter =>
    -- The push fails on a full stack, or gives the stack with the gas left on top.
    by_cases full : evm.stack.val.length = STACK_LIMIT
    · refine .inl (.inl ⟨.stackOverflow, ?_⟩)
      simp [readFrame, chargeGas, hc, bind, Except.bind, pure, Except.pure, Functor.map,
        Except.map, pushWord, Stack.push, full]
    · have hle : evm.stack.val.length + 1 ≤ STACK_LIMIT := by
        have := evm.stack.property
        omega
      refine .inr ⟨meter, rfl, ⟨_ :: evm.stack.val, by simpa using hle⟩, rfl, ?_⟩
      simp [readFrame, chargeGas, hc, bind, Except.bind, pure, Except.pure, Functor.map,
        Except.map, pushWord, Stack.push, full, advance]

/-! ## A call along a route -/

/-- The frame `after` of a call from `evm` that sends no message, at the greatest depth.

The call is to `to` along the route `route`, with the ranges `(i, isz)` and `(o, osz)`.

It leaves `rest` below its operands, and the meter as a meter of its kind sets it. -/
def CallSkipped (evm : Evm fork Meter) (to i isz o osz : U256) (rest : List U256)
    (route : Route) (after : Evm fork Meter) : Prop :=
  -- The code, its jump destinations and the message stay.
  after.code = evm.code ∧ after.validJumpDestinations = evm.validJumpDestinations ∧
    after.message = evm.message ∧
    -- The frame goes on to the next opcode.
    after.pc = evm.pc + 1 ∧
    -- It pushes 0 in place of the operands.
    after.stack.val = 0 :: rest ∧
    -- Memory grows to cover the input and the output ranges.
    after.memory = memoryExtend evm.memory
      (extendMemory evm.memory.size [(i, isz), (o, osz)]).expandBy ∧
    -- The frame keeps its running flag.
    after.running = evm.running ∧
    -- It keeps its error.
    after.error = evm.error ∧
    -- It keeps its output.
    after.output = evm.output ∧
    -- The return data is empty.
    after.returnData = .empty ∧
    -- The state records the reads of `to`, of the delegate, and of the current account.
    after.state = (routeState (evm.state.recordAccountRead (toAddressMasked to)) route
      ).recordAccountRead evm.message.currentTarget ∧
    -- The substate has accessed `to` and the delegate.
    after.substate = routeSub { evm.substate with
      accessedAddresses := evm.substate.accessedAddresses.insert (toAddressMasked to) } route

/-- The frame `caller` and the message `msg` of a call from `evm` that sends no value of its own.

The call is of kind `kind`, to `to`, along the route `route` to the code `calleeCode`.

It asks for `asked` gas, with the input and output ranges `(i, isz)` and `(o, osz)`.

For CALL from Glamsterdam, it leaves the meter after the payment and the gas of the message open.
-/
def CallSendsAny (kind : CallKind) (evm : Evm fork Meter) (asked to i isz o osz : U256)
    (calleeCode : ByteArray) (route : Route) (caller : Evm fork Meter) (msg : Message fork) :
    Prop :=
  -- The caller has recorded the reads of `to`, of the delegate, and of its own account.
  caller.state = (routeState (evm.state.recordAccountRead (toAddressMasked to)) route
      ).recordAccountRead evm.message.currentTarget ∧
    -- It has accessed `to` and the delegate.
    caller.substate = routeSub { evm.substate with
      accessedAddresses := evm.substate.accessedAddresses.insert (toAddressMasked to) } route ∧
    -- DELEGATECALL keeps the sender of the current message.
    msg.caller = (if kind = .delegatecall then evm.message.caller
      else evm.message.currentTarget) ∧
    -- CALL and STATICCALL run on `to`, and CALLCODE and DELEGATECALL on the current account.
    msg.currentTarget = (if kind = .call ∨ kind = .staticcall then toAddressMasked to
      else evm.message.currentTarget) ∧
    msg.target = some (if kind = .call ∨ kind = .staticcall then toAddressMasked to
      else evm.message.currentTarget) ∧
    -- The message runs the code of the route, with the address of the route as its code address.
    msg.codeAddress = some (routeAddr (toAddressMasked to) route) ∧
    -- It runs no precompile when the route is a delegate.
    msg.code = routeCode calleeCode route ∧ msg.disablePrecompiles = route.isSome ∧
    -- The calldata is the input range, read from memory grown for both ranges.
    msg.calldata = memoryReadBytes (memoryExtend evm.memory
      (extendMemory evm.memory.size [(i, isz), (o, osz)]).expandBy) i.toNat isz.toNat ∧
    -- DELEGATECALL also keeps the value of the current message, and moves no value.
    msg.value = (if kind = .delegatecall then evm.message.value else 0) ∧
    msg.shouldTransferValue = (kind != .delegatecall) ∧
    -- Only CALLCODE marks the message as a call of code.
    msg.isCallCode = (kind == .callcode) ∧
    -- The message is one deeper, and static for STATICCALL or when the frame is.
    msg.depth = evm.message.depth + 1 ∧
    msg.isStatic = (kind == .staticcall || evm.message.isStatic) ∧
    -- It keeps the block and the transaction of the current message.
    msg.blockEnv = evm.message.blockEnv ∧ msg.txEnv = evm.message.txEnv ∧
    -- The payment leaves a meter `paid`, which the caller holds with its reservoir passed on.
    ∃ paid, caller.gas = GasMeter.drain paid ∧
      -- The message takes the reservoir of that meter.
      msg.reservoir = GasMeter.reservoir paid ∧
      -- Except for CALL from Glamsterdam, the payment and the gas of the message are as below.
      (¬(fork ≥ .glamsterdam ∧ kind = .call) →
        -- One charge pays the price of the call and the growth of memory, which gives `paid`.
        GasMeter.charge evm.gas ((messageCallGas fork 0 asked.toNat (GasMeter.gasLeft evm.gas)
          (extendMemory evm.memory.size [(i, isz), (o, osz)]).cost
          (callBaseCost fork (AccessKind.of (toAddressMasked to) evm.substate.accessedAddresses) +
            routeCost fork (evm.substate.accessedAddresses.insert (toAddressMasked to))
              route)).cost + (extendMemory evm.memory.size [(i, isz), (o, osz)]).cost) =
          .ok paid ∧
        -- The message gets the gas it asks for, within the cap of all but one 64th.
        --
        -- The cap applies to the gas left after the access, the route and memory.
        msg.gas = (messageCallGas fork 0 asked.toNat (GasMeter.gasLeft evm.gas)
          (extendMemory evm.memory.size [(i, isz), (o, osz)]).cost
          (callBaseCost fork (AccessKind.of (toAddressMasked to) evm.substate.accessedAddresses) +
            routeCost fork (evm.substate.accessedAddresses.insert (toAddressMasked to))
              route)).subCall)

/-- The frame `after` of a call from `evm` once it resumes from the frame `child` of its message.

The call has the ranges `(i, isz)` and `(o, osz)`, and leaves `rest` below its operands.

The frame `caller` waits for the message. -/
def CallResumed (evm : Evm fork Meter) (i isz o osz : U256) (rest : List U256)
    (caller child after : Evm fork Meter) : Prop :=
  -- The code, its jump destinations and the message stay.
  after.code = evm.code ∧ after.validJumpDestinations = evm.validJumpDestinations ∧
    after.message = evm.message ∧
    -- The frame goes on to the next opcode.
    after.pc = evm.pc + 1 ∧
    -- It pushes 1 for a child with no error, else 0.
    after.stack.val = (if child.error.isNone then 1 else 0) :: rest ∧
    -- Memory grows for both ranges, then holds the start of the output at `o`.
    --
    -- It writes as many bytes as both the output and the range hold.
    after.memory = memoryWrite (memoryExtend evm.memory
      (extendMemory evm.memory.size [(i, isz), (o, osz)]).expandBy) o.toNat
      (child.output.extract 0 (min osz.toNat child.output.size)) ∧
    -- The meter of the caller absorbs that of the child, with a refill of 0 after a failure.
    after.gas = (if child.error.isNone then GasMeter.absorb caller.gas child.gas true
      else GasMeter.refill (GasMeter.absorb caller.gas child.gas false) 0) ∧
    -- The frame keeps its running flag.
    after.running = evm.running ∧
    -- It keeps its error.
    after.error = evm.error ∧
    -- It keeps its output.
    after.output = evm.output ∧
    -- The state and the substate are those of the caller once it takes in the child.
    after.state = (incorporateChild fork caller child).state ∧
    after.substate = (incorporateChild fork caller child).substate ∧
    -- The return data is the output of the child.
    after.returnData = child.output

/-- A charge of gas changes only the meter of the frame. -/
private theorem chargeGas_frame {e after : Evm fork Meter} {amount : Nat}
    (h : chargeGas e amount = .ok after) : after = { e with gas := after.gas } := by
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  cases h
  rfl

/-- A charge of state gas changes only the meter of the frame. -/
private theorem chargeStateGas_frame {e after : Evm fork Meter} {amount : Nat}
    (h : chargeStateGas e amount = .ok after) : after = { e with gas := after.gas } := by
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  cases h
  rfl

/-- The payment of a call changes only the meter of the frame, and one charge pays it. -/
private theorem payCall_frame {kind : CallKind} {call : CallOperands}
    -- The prices, the gas that the callee gets, and the frames before and after.
    {memoryCost extraGas newAccount subCall : Nat} {e after : Evm fork Meter}
    -- The payment succeeds, with the gas `subCall` for the callee and the frame `after`.
    (h : payCall kind call memoryCost extraGas newAccount e = .ok (subCall, after)) :
    -- The frame after differs from the frame before only in its meter.
    after = { e with gas := after.gas } ∧
      -- Except for CALL from Glamsterdam, one charge pays the call and memory.
      (¬(fork ≥ .glamsterdam ∧ kind = .call) →
        GasMeter.charge e.gas ((messageCallGas fork call.value call.gas.toNat
          (GasMeter.gasLeft e.gas) memoryCost extraGas).cost + memoryCost) = .ok after.gas ∧
        -- The callee then gets the gas it asks for, within the cap.
        subCall = (messageCallGas fork call.value call.gas.toNat (GasMeter.gasLeft e.gas)
          memoryCost extraGas).subCall) := by
  rcases payCall_steps h with ⟨hk, e1, e2, h1, h2, h3, -⟩ | ⟨hk, h1, rfl⟩
  · refine ⟨?_, fun hn => absurd hk hn⟩
    rw [chargeGas_frame h3, chargeStateGas_frame h2, chargeGas_frame h1]
  · refine ⟨chargeGas_frame h1, fun _ => ⟨?_, rfl⟩⟩
    obtain ⟨m, hm, h⟩ := Base.bind_ok_iff.mp h1
    cases h
    exact hm

/-- A call with no value creates no account, so it pays no state gas for one. -/
private theorem callNewAccountStateGas_of_zero {kind : CallKind} {state : TransactionState}
    {asked to i isz o osz : U256} :
    callNewAccountStateGas fork kind state
      { gas := asked, address := toAddressMasked to, value := 0, inputStart := i, inputSize := isz,
        outputStart := o, outputSize := osz } = 0 := by
  simp [callNewAccountStateGas]

/-- From Berlin, the extra price of a call with no value is its access and that of its route. -/
private theorem callExtraGas_of_zero (hfork : .berlin ≤ fork) {kind : CallKind}
    {state : TransactionState} {asked to i isz o osz : U256} {access : AccessKind}
    {callee : Callee} :
    callExtraGas fork kind state
      { gas := asked, address := toAddressMasked to, value := 0, inputStart := i, inputSize := isz,
        outputStart := o, outputSize := osz } access callee =
      callBaseCost fork access + callee.accessCost := by
  have hsd : Fork.spuriousDragon ≤ fork := Nat.le_trans (by decide) hfork
  simp [callExtraGas, callNewAccountExecutionGas, callNewAccountCost, callValueCost, hsd]

/-- A rest of a step that fails still fails once it keeps the reads of the frame. -/
theorem StepFails.keepReads {x : Evm fork Meter} {r : Except EvmError (StepResult fork Meter)}
    (h : StepFails r) : StepFails (Evm.keepReads x .next r) := by
  rcases h with ⟨e, rfl⟩ | ⟨b, rfl, hb⟩
  -- An error that aborts stays an error, and any other halts the frame.
  · by_cases h : e.aborts = true
    · exact .inl ⟨e, by simp [Evm.keepReads, h]⟩
    · exact .inr ⟨exceptionalHalt x e, by simp [Evm.keepReads, h], rfl,
        by simp [exceptionalHalt]⟩
  -- A frame that halted stays as it is.
  · exact .inr ⟨b, rfl, hb⟩

/-- Under any meter, a call with no value of its own, along a route, fails or skips or sends.

On a failure, it gives no frame. -/
theorem callStep_cases_of_routes
    -- The fork is Berlin or later, so the access of EIP-2929 is priced.
    (hfork : .berlin ≤ fork)
    -- The kind of call, the frame, the operands, the code of the callee and its route.
    {kind : CallKind} {evm : Evm fork Meter} {g a i isz o osz : U256} {rest : List U256}
    {calleeCode : ByteArray} {route : Route}
    -- CALL and CALLCODE pop a value, here 0, and DELEGATECALL and STATICCALL pop none.
    (hst : evm.stack.val =
      g :: a :: ((if kind.sendsValue then [0] else []) ++ i :: isz :: o :: osz :: rest))
    -- The account at the address holds the code `calleeCode`.
    (hcode : evm.state.getCode (evm.state.getAccount (toAddressMasked a)).codeHash =
      .ok calleeCode)
    -- The call to an account with that code follows `route`.
    (hroute : Routes fork evm.state calleeCode route)
    -- A route with a delegate does not target a protocol verifier, which EIP-8141 never delegates.
    (hverifier : route.isSome → isProtocolVerifier fork (toAddressMasked a) = false) :
    -- The step fails, or halts the frame with an error.
    StepFails (callStep kind evm) ∨
      -- Or one more frame would pass the depth limit, and the frame goes on with no message.
      (STACK_DEPTH_LIMIT < evm.message.depth + 1 ∧
        ∃ after, callStep kind evm = .ok (.next after) ∧
          CallSkipped evm a i isz o osz rest route after) ∨
      -- Or the depth allows a message, and the step sends it from a waiting frame `caller`.
      (evm.message.depth + 1 ≤ STACK_DEPTH_LIMIT ∧
        ∃ caller msg resume, callStep kind evm = .ok (.child caller msg resume) ∧
          -- The caller and the message are those of a call along the route.
          CallSendsAny kind evm g a i isz o osz calleeCode route caller msg ∧
          -- The frame resumes, as a frame `after`, from every frame `child` that ends the message.
          ∀ child, ∃ after, resume child = .ok after ∧
            CallResumed evm i isz o osz rest caller child after) := by
  -- The pops leave `rest`, and give the operands with a value of 0.
  obtain ⟨stack, hstack, hpop⟩ : ∃ stack : Stack, stack.val = rest ∧
      popCallOperands kind evm =
        .ok (⟨g, toAddressMasked a, 0, i, isz, o, osz⟩, { evm with stack }) := by
    rcases evm with ⟨pc, ⟨l, hl⟩, memory, code, valid, gas, running, message, output, returnData,
      state, substate, error⟩
    simp only at hst
    subst hst
    cases kind <;> exact ⟨_, rfl, rfl⟩
  -- The stack once the operands are popped has room for the flag.
  have hlen : stack.val.length < STACK_LIMIT := by
    have := evm.stack.property
    rw [hst] at this
    rw [hstack]
    cases kind <;> simp [CallKind.sendsValue] at this <;> omega
  -- The step `R` pops, accesses the address, and checks the gas before the read of the code.
  generalize hR : callStep kind evm = R
  simp only [callStep_eq, hpop, bind, Except.bind, ne_eq, not_true_eq_false, and_false, ite_false,
    accessAddress, ge_iff_le, hfork, ite_true, callValueCost, recordAccountRead,
    Nat.add_zero] at hR
  -- In a pure frame, a call to a callee that is not pure fails the step (EIP-8141).
  split at hR
  · subst hR
    exact .inl (.inl ⟨_, rfl⟩)
  split at hR
  -- From Glamsterdam, gas short of the access and memory fails the step.
  · subst hR
    exact .inl (.inl ⟨_, rfl⟩)
  -- The read of the code follows the route.
  rw [accessDelegation_of_routes_meter (evm := { evm with
      stack, state := evm.state.recordAccountRead (toAddressMasked a)
      substate := { evm.substate with
        accessedAddresses := evm.substate.accessedAddresses.insert (toAddressMasked a) } })
    (by simpa using hcode) hroute.recordAccountRead hverifier] at hR
  split at hR
  -- From Glamsterdam, gas short of the route halts the frame with its reads.
  · subst hR
    exact .inl (StepFails.keepReads (.inl ⟨_, rfl⟩))
  rename_i hdel
  split at hdel
  · cases hdel
  cases hdel
  simp only at hR
  -- The payment fails, or gives the gas of the message and the frame after.
  split at hR
  · subst hR
    exact .inl (StepFails.keepReads (StepFails.keepReads (.inl ⟨_, rfl⟩)))
  rename_i v hpay
  obtain ⟨subCall, paid⟩ := v
  -- The payment changes only the meter.
  --
  -- It grants the capped gas, except for CALL from Glamsterdam.
  have hpaid := payCall_frame hpay
  simp only [callNewAccountStateGas_of_zero, callExtraGas_of_zero hfork] at hR hpaid
  obtain ⟨hshape, hsub⟩ := hpaid
  generalize paid.gas = meter at hshape
  subst hshape
  -- With no value, the call passes the static check and the check of the balance.
  simp only [finishCall, finishCallUsing, ne_eq, not_true_eq_false, and_false, ite_false,
    genericCall] at hR
  have hne : stack.val.length ≠ STACK_LIMIT := Nat.ne_of_lt hlen
  split at hR
  · rename_i hbal
    exact absurd hbal BitVec.not_lt_zero
  split at hR
  -- One more frame would pass the depth limit, so the frame pushes 0 and goes on.
  · rename_i hdeep
    simp only [skipCall, pushWord, Stack.push, hne, ↓reduceDIte, refillStateGas, callerFrame,
      recordAccountRead, bind, Except.bind, pure, Except.pure, Functor.map, Except.map,
      keepReads] at hR hdeep
    subst hR
    refine .inr (.inl ⟨hdeep, _, rfl, ?_⟩)
    exact ⟨rfl, rfl, rfl, rfl, by simp only [advance, hstack], rfl, rfl, rfl, rfl, rfl, rfl,
      rfl⟩
  -- Otherwise the step sends the message, and the frame resumes from the frame that ends it.
  · rename_i hdepth
    simp only [keepReads] at hR
    subst hR
    simp only [callerFrame, recordAccountRead, gt_iff_lt, Nat.not_lt] at hdepth
    refine .inr (.inr ⟨hdepth, _, _, _, rfl, ?_, fun child => ?_⟩)
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        meter, rfl, rfl, hsub⟩
    -- The caller pushes the flag, takes in the child, and writes the start of its output.
    by_cases hc : child.error.isNone = true <;>
      refine ⟨_, by simp [resumeCall, incorporateChild_eq, hc, refillStateGas, pushWord, Stack.push,
        hne, bind, Except.bind, pure, Except.pure, callerFrame, recordAccountRead]; rfl, ?_⟩ <;>
      simp [CallResumed, advance, hc, incorporateChild_eq, callerFrame, recordAccountRead, hstack]

end EthLib.Execution.Evm.Logic
