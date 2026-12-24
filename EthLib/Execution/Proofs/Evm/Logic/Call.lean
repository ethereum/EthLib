module

public import EthLib.Execution.Proofs.Evm.Logic.Route

/-!
# Proofs: rules for the calls

CALL sends a message to the account at an address, which runs the code of that account.

The rules hold at every fork from Berlin, and count gas with one counter.

From Glamsterdam, that counter also pays the state gas of a new account.

From Glamsterdam the protocol counts gas with the meter of EIP-8037.

For checked code, a rule here carries to that meter when the assumption under that meter gives this one.

The rules under a specification of the callee code carry, with the gas of the callee left open.

Sources: EIP-150, EIP-161, EIP-2929, EIP-7702, EIP-8037 and EIP-8038.

Out of scope: CREATE.
-/

@[expose] public section

namespace EthLib.Execution.Evm.Logic

open EthLib.Base (Fork U256 toAddressMasked)
open GasCosts
open EthLib.Execution.State (TransactionState)

variable {fork : Fork}

/-- The step of a call that sends no value of its own sends a message, with its input as data. -/
theorem callStep_child
    -- The fork is Berlin or later, so the access of EIP-2929 is priced.
    (hfork : .berlin ≤ fork)
    -- The kind of the call is CALL, CALLCODE, DELEGATECALL or STATICCALL.
    {kind : CallKind}
    -- Take a frame, its operands, the rest of its stack and the code of the callee.
    {evm : Evm fork Nat} {g a i isz o osz : U256} {rest : List U256} {calleeCode : ByteArray}
    -- CALL and CALLCODE pop a value, here 0, and DELEGATECALL and STATICCALL pop none.
    (hst : evm.stack.val =
      g :: a :: ((if kind.sendsValue then [0] else []) ++ i :: isz :: o :: osz :: rest))
    -- The code of the callee is in the state.
    (hcode : evm.state.getCode (evm.state.getAccount (toAddressMasked a)).codeHash = .ok calleeCode)
    -- From Pectra, that code is no delegation of EIP-7702.
    (hdel : .pectra ≤ fork → delegatedAddress fork calleeCode = none)
    -- The depth of the frame must leave room for one more frame.
    (hdepth : evm.message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The frame has the gas for the access and the growth of memory.
    (hgas : callBaseCost fork (AccessKind.of (toAddressMasked a) evm.substate.accessedAddresses) +
      (extendMemory evm.memory.size [(i, isz), (o, osz)]).cost ≤ evm.gas)
    -- A pure frame calls only an allowed precompile, by EIP-8141, or the step halts.
    (hpure : evm.message.txEnv.pure = true → pureCallee fork (toAddressMasked a) = true) :
    -- The frame pops the operands.
    ∃ stack : Stack, stack.val = rest ∧
      -- Memory grows to cover the input and the output ranges.
      let growth := extendMemory evm.memory.size [(i, isz), (o, osz)]
      -- The callee joins the accessed addresses of EIP-2929.
      let accessed := evm.substate.accessedAddresses.insert (toAddressMasked a)
      -- The call asks for `g` gas, sends no value, and has the access as its extra price.
      let callGas := messageCallGas fork 0 g.toNat evm.gas growth.cost
        (callBaseCost fork (AccessKind.of (toAddressMasked a) evm.substate.accessedAddresses))
      -- The calling frame is the one that every call builds once it has paid.
      let caller := callerFrame
        { evm with
          stack
          -- The frame pays the access, the growth of memory and the gas that it passes on.
          gas := evm.gas - (callGas.cost + growth.cost)
          -- It accesses the address and records its read.
          state := evm.state.recordAccountRead (toAddressMasked a)
          substate := { evm.substate with accessedAddresses := accessed } }
        growth.expandBy
      -- The step succeeds and sends a message from the calling frame.
      callStep kind evm = .ok (.child caller
        -- The message runs the code of the address, and gets no reservoir.
        (callMessage kind ⟨g, toAddressMasked a, 0, i, isz, o, osz⟩
          ⟨toAddressMasked a, calleeCode, false, 0⟩ callGas.subCall 0 caller)
        -- The caller resumes with the output range, and refills no state gas.
        (resumeCall fork caller 0 o osz)) := by
  obtain ⟨stack, hstack, h⟩ := callStep_child_of_routes (route := none) hfork hst hcode hdel hdepth
    (by simpa only [routeCost, Nat.add_zero] using hgas) (by simp) hpure
  exact ⟨stack, hstack, h⟩

/-- The step of CALL with no value sends a message to the address, with its input as data. -/
theorem callStep_call
    -- The fork is Berlin or later, so the access of EIP-2929 is priced.
    (hfork : .berlin ≤ fork)
    -- Take a frame, its operands, the rest of its stack and the code of the callee.
    {evm : Evm fork Nat} {g a i isz o osz : U256} {rest : List U256} {calleeCode : ByteArray}
    -- The stack holds the gas, the address, the value 0, the input range and the output range.
    (hst : evm.stack.val = g :: a :: 0 :: i :: isz :: o :: osz :: rest)
    -- The code of the callee is in the state.
    (hcode : evm.state.getCode (evm.state.getAccount (toAddressMasked a)).codeHash = .ok calleeCode)
    -- From Pectra, that code is no delegation of EIP-7702.
    (hdel : .pectra ≤ fork → delegatedAddress fork calleeCode = none)
    -- The depth of the frame must leave room for one more frame.
    (hdepth : evm.message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The frame has the gas for the access and the growth of memory.
    (hgas : callBaseCost fork (AccessKind.of (toAddressMasked a) evm.substate.accessedAddresses) +
      (extendMemory evm.memory.size [(i, isz), (o, osz)]).cost ≤ evm.gas)
    -- A pure frame calls only an allowed precompile, by EIP-8141, or the step halts.
    (hpure : evm.message.txEnv.pure = true → pureCallee fork (toAddressMasked a) = true) :
    -- The frame pops the operands.
    ∃ stack : Stack, stack.val = rest ∧
      -- Memory grows to cover the input and the output ranges.
      let growth := extendMemory evm.memory.size [(i, isz), (o, osz)]
      -- The callee joins the accessed addresses of EIP-2929.
      let accessed := evm.substate.accessedAddresses.insert (toAddressMasked a)
      -- The call asks for `g` gas, sends no value, and has the access as its extra price.
      let callGas := messageCallGas fork 0 g.toNat evm.gas growth.cost
        (callBaseCost fork (AccessKind.of (toAddressMasked a) evm.substate.accessedAddresses))
      -- The calling frame is the one that every call builds once it has paid.
      let caller := callerFrame
        { evm with
          stack
          -- The frame pays the access, the growth of memory and the gas that it passes on.
          gas := evm.gas - (callGas.cost + growth.cost)
          -- It accesses the address and records its read.
          state := evm.state.recordAccountRead (toAddressMasked a)
          substate := { evm.substate with accessedAddresses := accessed } }
        growth.expandBy
      -- The step succeeds and sends a message from the calling frame.
      callStep .call evm = .ok (.child caller
        -- The message runs the code of the address, and gets no reservoir.
        (callMessage .call ⟨g, toAddressMasked a, 0, i, isz, o, osz⟩
          ⟨toAddressMasked a, calleeCode, false, 0⟩ callGas.subCall 0 caller)
        -- The caller resumes with the output range, and refills no state gas.
        (resumeCall fork caller 0 o osz)) :=
  callStep_child (kind := .call) hfork hst hcode hdel hdepth hgas hpure

/-- The step of STATICCALL sends a static message to the address, with its input as data. -/
theorem callStep_staticcall
    -- The fork is Berlin or later, so the access of EIP-2929 is priced.
    (hfork : .berlin ≤ fork)
    -- Take a frame, its operands, the rest of its stack and the code of the callee.
    {evm : Evm fork Nat} {g a i isz o osz : U256} {rest : List U256} {calleeCode : ByteArray}
    -- The stack holds the gas, the address, the input range and the output range.
    (hst : evm.stack.val = g :: a :: i :: isz :: o :: osz :: rest)
    -- The code of the callee is in the state.
    (hcode : evm.state.getCode (evm.state.getAccount (toAddressMasked a)).codeHash = .ok calleeCode)
    -- From Pectra, that code is no delegation of EIP-7702.
    (hdel : .pectra ≤ fork → delegatedAddress fork calleeCode = none)
    -- The depth of the frame must leave room for one more frame.
    (hdepth : evm.message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The frame has the gas for the access and the growth of memory.
    (hgas : callBaseCost fork (AccessKind.of (toAddressMasked a) evm.substate.accessedAddresses) +
      (extendMemory evm.memory.size [(i, isz), (o, osz)]).cost ≤ evm.gas)
    -- A pure frame calls only an allowed precompile, by EIP-8141, or the step halts.
    (hpure : evm.message.txEnv.pure = true → pureCallee fork (toAddressMasked a) = true) :
    -- The frame pops the operands.
    ∃ stack : Stack, stack.val = rest ∧
      -- Memory grows to cover the input and the output ranges.
      let growth := extendMemory evm.memory.size [(i, isz), (o, osz)]
      -- The callee joins the accessed addresses of EIP-2929.
      let accessed := evm.substate.accessedAddresses.insert (toAddressMasked a)
      -- The call asks for `g` gas, sends no value, and has the access as its extra price.
      let callGas := messageCallGas fork 0 g.toNat evm.gas growth.cost
        (callBaseCost fork (AccessKind.of (toAddressMasked a) evm.substate.accessedAddresses))
      -- The calling frame is the one that every call builds once it has paid.
      let caller := callerFrame
        { evm with
          stack
          -- The frame pays the access, the growth of memory and the gas that it passes on.
          gas := evm.gas - (callGas.cost + growth.cost)
          -- It accesses the address and records its read.
          state := evm.state.recordAccountRead (toAddressMasked a)
          substate := { evm.substate with accessedAddresses := accessed } }
        growth.expandBy
      -- The step succeeds and sends a message from the calling frame.
      callStep .staticcall evm = .ok (.child caller
        -- The message runs the code of the address, and gets no reservoir.
        (callMessage .staticcall ⟨g, toAddressMasked a, 0, i, isz, o, osz⟩
          ⟨toAddressMasked a, calleeCode, false, 0⟩ callGas.subCall 0 caller)
        -- The caller resumes with the output range, and refills no state gas.
        (resumeCall fork caller 0 o osz)) :=
  callStep_child (kind := .staticcall) hfork hst hcode hdel hdepth hgas hpure

/-- One counter refills no state gas, so the caller resumes the same, whatever that state gas.

From Glamsterdam, EIP-8037 refills it; one counter does not model that. -/
theorem resumeCall_newAccount (caller : Evm fork Nat) (newAccount : Nat) (o osz : U256) :
    resumeCall fork caller newAccount o osz = resumeCall fork caller 0 o osz := by
  funext child
  simp only [resumeCall, refillStateGas, GasMeter.refill]

/-- The price that CALL with a value `v` pays for the account of `to`, with one counter of gas.

Before Glamsterdam, from Spurious Dragon, it is 25000 when `v` is not 0 and `to` is dead (EIP-161).

From Glamsterdam, it is the state gas of a new account under the same condition, by EIP-8037.

The step pays the two prices apart; this is the sum that one counter pays. -/
abbrev callNewAccountGas (fork : Fork) (state : State.TransactionState) (to : Base.Address)
    (v : U256) : Nat :=
  callNewAccountCost fork state to v +
    callNewAccountStateGas fork .call state ⟨0, to, v, 0, 0, 0, 0⟩

/-- Before Glamsterdam, CALL pays for a new account in execution gas only. -/
theorem callNewAccountGas_of_lt (hglam : fork < .glamsterdam) (state : State.TransactionState)
    (to : Base.Address) (v : U256) :
    callNewAccountGas fork state to v = callNewAccountCost fork state to v := by
  have hng : ¬fork ≥ .glamsterdam := Nat.not_le_of_lt hglam
  simp [callNewAccountGas, callNewAccountStateGas, hng]

/-- The step of CALL with value sends a message with that value along a route. -/
theorem callStep_value_of_routes
    -- The fork is Berlin or later, so the access of EIP-2929 is priced.
    (hfork : .berlin ≤ fork)
    -- Take a frame, its operands, the rest of its stack, the code of the callee and its route.
    {evm : Evm fork Nat} {g a v i isz o osz : U256} {rest : List U256} {calleeCode : ByteArray}
    {route : Route}
    -- The stack holds the gas, the address, the value, the input range and the output range.
    (hst : evm.stack.val = g :: a :: v :: i :: isz :: o :: osz :: rest)
    -- The value is not 0.
    (hv : v ≠ 0)
    -- The frame is not static, so it may change the state.
    (hstatic : evm.message.isStatic = false)
    -- The current account holds at least the value.
    (hbal : v ≤ (evm.state.getAccount evm.message.currentTarget).balance)
    -- The account at the address holds the code `calleeCode`.
    (hcode : evm.state.getCode (evm.state.getAccount (toAddressMasked a)).codeHash = .ok calleeCode)
    -- The call to an account with that code follows `route`.
    (hroute : Routes fork evm.state calleeCode route)
    -- The depth of the frame must leave room for one more frame.
    (hdepth : evm.message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The gas covers the access, the route, any new account, the price of the value and memory.
    (hgas : (callBaseCost fork (AccessKind.of (toAddressMasked a) evm.substate.accessedAddresses) +
          routeCost fork (evm.substate.accessedAddresses.insert (toAddressMasked a)) route +
          callNewAccountGas fork evm.state (toAddressMasked a) v + callValueCost fork v) +
      (extendMemory evm.memory.size [(i, isz), (o, osz)]).cost ≤ evm.gas)
    -- From Hegotá, a call to a protocol verifier follows no delegation, by EIP-8141.
    (hverifier : route.isSome → isProtocolVerifier fork (toAddressMasked a) = false)
    -- A pure frame calls only an allowed precompile, by EIP-8141, or the step halts.
    (hpure : evm.message.txEnv.pure = true → pureCallee fork (toAddressMasked a) = true) :
    -- The frame pops the operands.
    ∃ stack : Stack, stack.val = rest ∧
      -- Memory grows to cover the input and the output ranges.
      let growth := extendMemory evm.memory.size [(i, isz), (o, osz)]
      -- The callee joins the accessed addresses of EIP-2929.
      let accessed := evm.substate.accessedAddresses.insert (toAddressMasked a)
      -- The route costs `dc`, once the address is accessed.
      let dc := routeCost fork accessed route
      -- The call asks for `g` gas, sends the value `v`, and adds the route to the extra price.
      let callGas := messageCallGas fork v g.toNat evm.gas growth.cost
        (callBaseCost fork (AccessKind.of (toAddressMasked a) evm.substate.accessedAddresses) + dc +
          callNewAccountGas fork evm.state (toAddressMasked a) v + callValueCost fork v)
      -- The calling frame is the one that every call builds once it has paid.
      let caller := callerFrame
        { evm with
          stack
          -- The frame pays the extra price, the growth of memory and the gas that it passes on.
          gas := evm.gas - (callGas.cost + growth.cost)
          -- It records the read of the address, and follows the route.
          state := routeState (evm.state.recordAccountRead (toAddressMasked a)) route
          -- It accesses the address, and the delegate of the route if any.
          substate := routeSub { evm.substate with accessedAddresses := accessed } route }
        growth.expandBy
      -- The step succeeds and sends a message from the calling frame.
      callStep .call evm = .ok (.child caller
        -- The message runs the code of the route, with the value `v`, and gets no reservoir.
        (callMessage .call
          { gas := g, address := toAddressMasked a, value := v, inputStart := i, inputSize := isz,
            outputStart := o, outputSize := osz }
          { codeAddress := routeAddr (toAddressMasked a) route, code := routeCode calleeCode route,
            delegated := route.isSome, accessCost := dc }
          callGas.subCall 0 caller)
        -- The caller resumes with the output range, and refills no state gas.
        (resumeCall fork caller 0 o osz)) := by
  rcases evm with ⟨pc, ⟨l, hl⟩, memory, code, valid, gas, running, message, output, returnData,
    state, substate, error⟩
  simp only at hst
  subst hst
  simp only at hcode hroute hgas hdepth hstatic hbal hpure ⊢
  have himpure : ¬(message.txEnv.pure = true ∧ pureCallee fork (toAddressMasked a) = false) :=
    fun ⟨hp, hc⟩ => by simp [hpure hp] at hc
  -- The call reads the address, then follows the route to the code that it runs.
  have hacc := fun known (e : Evm fork Nat)
      (hs : e.state = state.recordAccountRead (toAddressMasked a)) =>
    accessDelegation_of_routes (known := known) (by rw [hs]; simpa using hcode)
      (by rw [hs]; exact hroute.recordAccountRead) hverifier
  have htw : Fork.tangerineWhistle ≤ fork := Nat.le_trans (by decide) hfork
  have hv' : ¬v = 0#256 := hv
  have hbal' : ¬(state.getAccount message.currentTarget).balance < v := by
    simpa [BitVec.lt_def, BitVec.le_def] using hbal
  generalize hD : routeCost fork (substate.accessedAddresses.insert (toAddressMasked a)) route =
    D at hgas ⊢
  by_cases hng : fork ≥ .glamsterdam
  · have hC : callValueCost fork v = ACCOUNT_WRITE + CALL_STIPEND := by
      simp [callValueCost, hv', hng]
    generalize hB : callBaseCost fork
      (AccessKind.of (toAddressMasked a) substate.accessedAddresses) = B
      at hgas ⊢
    generalize hN : (if state.isAccountAlive (toAddressMasked a) = false then NEW_ACCOUNT_STATE_GAS
      else 0) = N
    generalize hM : (extendMemory memory.size [(i, isz), (o, osz)]).cost = M at hgas ⊢
    have hgas' : B + D + N + (ACCOUNT_WRITE + CALL_STIPEND) + M ≤ gas := by
      rw [← hN]
      simp [callNewAccountGas, callNewAccountCost, callNewAccountStateGas, hC, hv', hng] at hgas
      omega
    have h1 : ¬gas < B + (ACCOUNT_WRITE + CALL_STIPEND) + M := by omega
    have hk : ¬gas < B + (ACCOUNT_WRITE + CALL_STIPEND) + M + D := by omega
    have h2 : ¬gas < B + D + (ACCOUNT_WRITE + CALL_STIPEND) + M := by omega
    have h3 : ¬gas - (B + D + (ACCOUNT_WRITE + CALL_STIPEND) + M) < N := by omega
    have h4 : ¬gas - (B + D + (ACCOUNT_WRITE + CALL_STIPEND) + M) - N < min g.toNat
        (maxMessageCallGas (gas - (B + D + (ACCOUNT_WRITE + CALL_STIPEND) + M) - N)) := by
      have := maxMessageCallGas_le (gas - (B + D + (ACCOUNT_WRITE + CALL_STIPEND) + M) - N)
      omega
    have hL : gas - M - (B + D + N + (ACCOUNT_WRITE + CALL_STIPEND)) =
        gas - (B + D + (ACCOUNT_WRITE + CALL_STIPEND) + M) - N := by
      omega
    have hG : gas - (min g.toNat
          (maxMessageCallGas (gas - (B + D + (ACCOUNT_WRITE + CALL_STIPEND) + M) - N)) +
        (B + D + N + (ACCOUNT_WRITE + CALL_STIPEND)) + M) =
        gas - (B + D + (ACCOUNT_WRITE + CALL_STIPEND) + M) - N - min g.toNat
          (maxMessageCallGas (gas - (B + D + (ACCOUNT_WRITE + CALL_STIPEND) + M) - N)) := by
      omega
    simp [callStep_eq, popCallOperands, popCallValue, CallKind.sendsValue, popWord, Stack.pop, bind,
      Except.bind, pure, Except.pure, accessAddress, hfork, checkGas, hng, hacc, hD, himpure,
      recordAccountRead, htw,
      callExtraGas, callNewAccountExecutionGas, callNewAccountGas,
      callNewAccountCost,
      callNewAccountStateGas, hC, hv',
      payCall_eq, messageCallGas, messageCallGasUsing, chargeGas, chargeStateGas,
      GasMeter.charge, GasMeter.chargeState,
      finishCall, finishCallUsing, genericCall, keepReads, GasMeter.gasLeft, GasMeter.reservoir,
      Nat.not_lt.mpr hdepth, hstatic, hbal', hB, hN, hM, h1, hk, h2, h3, h4, hgas', hL, hG,
      resumeCall_newAccount]
    simp at hl
    omega
  · simp only [callNewAccountGas_of_lt (Nat.lt_of_not_le hng)] at hgas ⊢
    have hsd : Fork.spuriousDragon ≤ fork := Nat.le_trans (by decide) hfork
    generalize hE : callBaseCost fork
      (AccessKind.of (toAddressMasked a) substate.accessedAddresses) +
      D + (if state.isAccountAlive (toAddressMasked a) = true then 0 else NEW_ACCOUNT) +
      CALL_VALUE = E
    generalize hM : (extendMemory memory.size [(i, isz), (o, osz)]).cost = M at hgas ⊢
    have hgas' : E + M ≤ gas := by
      rw [← hE]
      simpa [callNewAccountCost, callValueCost, hv', hng, hsd] using hgas
    have hmin : min g.toNat (maxMessageCallGas (gas - M - E)) + E + M ≤ gas := by
      have : maxMessageCallGas (gas - M - E) ≤ gas - M - E := Nat.sub_le _ _
      omega
    simp [callStep_eq, popCallOperands, popCallValue, CallKind.sendsValue, popWord, Stack.pop, bind,
      Except.bind, pure, Except.pure, accessAddress, hfork, checkGas, hng, hacc, hD, himpure,
      recordAccountRead, htw, hsd,
      callExtraGas, callNewAccountExecutionGas,
      callNewAccountCost, callNewAccountStateGas,
      callValueCost, hv',
      payCall_eq, messageCallGas, messageCallGasUsing, chargeGas, GasMeter.charge,
      finishCall, finishCallUsing,
      genericCall, keepReads,
      GasMeter.gasLeft, GasMeter.reservoir, Nat.not_lt.mpr hdepth, hstatic, hE, hM,
      hgas', Nat.not_lt.mpr hmin, hbal']
    simp at hl
    omega

/-- The step of CALL with value sends a message with that value, with its input as data. -/
theorem callStep_value
    -- The fork is Berlin or later, so the access of EIP-2929 is priced.
    (hfork : .berlin ≤ fork)
    -- Take a frame, its operands, the rest of its stack and the code of the callee.
    {evm : Evm fork Nat} {g a v i isz o osz : U256} {rest : List U256} {calleeCode : ByteArray}
    -- The stack holds the gas, the address, the value, the input range and the output range.
    (hst : evm.stack.val = g :: a :: v :: i :: isz :: o :: osz :: rest)
    -- The value is not 0.
    (hv : v ≠ 0)
    -- The frame is not static, so it may change the state.
    (hstatic : evm.message.isStatic = false)
    -- The current account holds at least the value.
    (hbal : v ≤ (evm.state.getAccount evm.message.currentTarget).balance)
    -- The code of the callee is in the state.
    (hcode : evm.state.getCode (evm.state.getAccount (toAddressMasked a)).codeHash = .ok calleeCode)
    -- From Pectra, that code is no delegation of EIP-7702.
    (hdel : .pectra ≤ fork → delegatedAddress fork calleeCode = none)
    -- The depth of the frame must leave room for one more frame.
    (hdepth : evm.message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The gas covers the access, the price of the value, any new account and the growth of memory.
    (hgas : (callBaseCost fork (AccessKind.of (toAddressMasked a) evm.substate.accessedAddresses) +
          callNewAccountGas fork evm.state (toAddressMasked a) v + callValueCost fork v) +
      (extendMemory evm.memory.size [(i, isz), (o, osz)]).cost ≤ evm.gas)
    -- A pure frame calls only an allowed precompile, by EIP-8141, or the step halts.
    (hpure : evm.message.txEnv.pure = true → pureCallee fork (toAddressMasked a) = true) :
    -- The frame pops the operands.
    ∃ stack : Stack, stack.val = rest ∧
      -- Memory grows to cover the input and the output ranges.
      let growth := extendMemory evm.memory.size [(i, isz), (o, osz)]
      -- The callee joins the accessed addresses of EIP-2929.
      let accessed := evm.substate.accessedAddresses.insert (toAddressMasked a)
      -- The call asks for `g` gas, sends the value `v`, and has the extra price above.
      let callGas := messageCallGas fork v g.toNat evm.gas growth.cost
        (callBaseCost fork (AccessKind.of (toAddressMasked a) evm.substate.accessedAddresses) +
          callNewAccountGas fork evm.state (toAddressMasked a) v + callValueCost fork v)
      -- The calling frame is the one that every call builds once it has paid.
      let caller := callerFrame
        { evm with
          stack
          -- The frame pays the extra price, the growth of memory and the gas that it passes on.
          gas := evm.gas - (callGas.cost + growth.cost)
          -- It accesses the address and records its read.
          state := evm.state.recordAccountRead (toAddressMasked a)
          substate := { evm.substate with accessedAddresses := accessed } }
        growth.expandBy
      -- The step succeeds and sends a message from the calling frame.
      callStep .call evm = .ok (.child caller
        -- The message gets the gas it passes on, which adds the stipend of 2300, and no reservoir.
        (callMessage .call ⟨g, toAddressMasked a, v, i, isz, o, osz⟩
          ⟨toAddressMasked a, calleeCode, false, 0⟩ callGas.subCall 0 caller)
        -- The caller resumes with the output range, and refills no state gas.
        (resumeCall fork caller 0 o osz)) := by
  obtain ⟨stack, hstack, h⟩ := callStep_value_of_routes (route := none) hfork hst hv hstatic hbal
    hcode hdel hdepth (by simpa only [routeCost, Nat.add_zero] using hgas) (by simp) hpure
  exact ⟨stack, hstack, h⟩

/-- From Berlin, CALL with a value along a route that the balance or depth limit stops pushes 0. -/
theorem callStep_value_skip_of_routes
    -- The fork is Berlin or later, so the access of EIP-2929 is priced.
    (hfork : .berlin ≤ fork)
    -- Take a frame, its operands, the rest of its stack, the code of the callee and its route.
    {evm : Evm fork Nat} {g a v i isz o osz : U256} {rest : List U256} {calleeCode : ByteArray}
    {route : Route}
    -- The stack holds the gas, the address, the value, the input range and the output range.
    (hst : evm.stack.val = g :: a :: v :: i :: isz :: o :: osz :: rest)
    -- The value is not 0.
    (hv : v ≠ 0)
    -- The frame is not static, so it may change the state.
    (hstatic : evm.message.isStatic = false)
    -- The current account holds less than the value, or one more frame would pass the depth limit.
    (hskip : (evm.state.getAccount evm.message.currentTarget).balance < v ∨
      STACK_DEPTH_LIMIT < evm.message.depth + 1)
    -- The account at the address holds the code `calleeCode`.
    (hcode : evm.state.getCode (evm.state.getAccount (toAddressMasked a)).codeHash = .ok calleeCode)
    -- The call to an account with that code follows `route`.
    (hroute : Routes fork evm.state calleeCode route)
    -- The gas covers the access, the route, any new account, the price of the value and memory.
    (hgas : (callBaseCost fork (AccessKind.of (toAddressMasked a) evm.substate.accessedAddresses) +
          routeCost fork (evm.substate.accessedAddresses.insert (toAddressMasked a)) route +
          callNewAccountGas fork evm.state (toAddressMasked a) v + callValueCost fork v) +
      (extendMemory evm.memory.size [(i, isz), (o, osz)]).cost ≤ evm.gas)
    -- From Hegotá, a call to a protocol verifier follows no delegation, by EIP-8141.
    (hverifier : route.isSome → isProtocolVerifier fork (toAddressMasked a) = false)
    -- A pure frame calls only an allowed precompile, by EIP-8141, or the step halts.
    (hpure : evm.message.txEnv.pure = true → pureCallee fork (toAddressMasked a) = true) :
    -- Memory grows to cover the input and the output ranges.
    let growth := extendMemory evm.memory.size [(i, isz), (o, osz)]
    -- The callee joins the accessed addresses of EIP-2929.
    let accessed := evm.substate.accessedAddresses.insert (toAddressMasked a)
    -- The call would ask for `g` gas and send `v`, and its extra price adds the route.
    let callGas := messageCallGas fork v g.toNat evm.gas growth.cost
      (callBaseCost fork (AccessKind.of (toAddressMasked a) evm.substate.accessedAddresses) +
        routeCost fork accessed route + callNewAccountGas fork evm.state (toAddressMasked a) v +
        callValueCost fork v)
    -- The step succeeds and the frame goes on with a state `after`.
    ∃ after, callStep .call evm = .ok (.next after) ∧
      -- The code, its jump destinations and the message stay.
      after.code = evm.code ∧
      after.validJumpDestinations = evm.validJumpDestinations ∧
      after.message = evm.message ∧
      -- The counter moves to the next instruction.
      after.pc = evm.pc + 1 ∧
      -- The seven operands are replaced by 0, since no message is sent.
      after.stack.val = 0 :: rest ∧
      -- Memory grows to cover the input and the output ranges.
      after.memory = memoryExtend evm.memory growth.expandBy ∧
      -- It pays the call and memory, gets back what it would pass on and the stipend, no state gas.
      after.gas = evm.gas - (callGas.cost + growth.cost) + callGas.subCall ∧
      -- The frame keeps its running flag, its error and its output.
      after.running = evm.running ∧
      after.error = evm.error ∧
      after.output = evm.output ∧
      -- The return data is empty.
      after.returnData = .empty ∧
      -- The state records reads of the callee, of the delegate if any, and of the current account.
      after.state =
        (routeState (evm.state.recordAccountRead (toAddressMasked a)) route).recordAccountRead
          evm.message.currentTarget ∧
      -- The callee, and the delegate if any, join the accessed addresses of EIP-2929.
      after.substate = routeSub { evm.substate with accessedAddresses := accessed } route := by
  rcases evm with ⟨pc, ⟨l, hl⟩, memory, code, valid, gas, running, message, output, returnData,
    state, substate, error⟩
  simp only at hst
  subst hst
  simp only at hcode hroute hgas hstatic hskip hpure ⊢
  have himpure : ¬(message.txEnv.pure = true ∧ pureCallee fork (toAddressMasked a) = false) :=
    fun ⟨hp, hc⟩ => by simp [hpure hp] at hc
  -- The call reads the address, then follows the route to the code that it runs.
  have hacc := fun known (e : Evm fork Nat)
      (hs : e.state = state.recordAccountRead (toAddressMasked a)) =>
    accessDelegation_of_routes (known := known) (by rw [hs]; simpa using hcode)
      (by rw [hs]; exact hroute.recordAccountRead) hverifier
  have htw : Fork.tangerineWhistle ≤ fork := Nat.le_trans (by decide) hfork
  have hv' : ¬v = 0#256 := hv
  have hlen : rest.length ≠ STACK_LIMIT := by simp at hl; omega
  generalize hD : routeCost fork (substate.accessedAddresses.insert (toAddressMasked a)) route =
    D at hgas ⊢
  by_cases hng : fork ≥ .glamsterdam
  · have hC : callValueCost fork v = ACCOUNT_WRITE + CALL_STIPEND := by
      simp [callValueCost, hv', hng]
    generalize hB : callBaseCost fork
      (AccessKind.of (toAddressMasked a) substate.accessedAddresses) = B
      at hgas ⊢
    generalize hN : (if state.isAccountAlive (toAddressMasked a) = false then NEW_ACCOUNT_STATE_GAS
      else 0) = N
    generalize hM : (extendMemory memory.size [(i, isz), (o, osz)]).cost = M at hgas ⊢
    have hgas' : B + D + N + (ACCOUNT_WRITE + CALL_STIPEND) + M ≤ gas := by
      rw [← hN]
      simp [callNewAccountGas, callNewAccountCost, callNewAccountStateGas, hC, hv', hng] at hgas
      omega
    have h1 : ¬gas < B + (ACCOUNT_WRITE + CALL_STIPEND) + M := by omega
    have hk : ¬gas < B + (ACCOUNT_WRITE + CALL_STIPEND) + M + D := by omega
    have h2 : ¬gas < B + D + (ACCOUNT_WRITE + CALL_STIPEND) + M := by omega
    have h3 : ¬gas - (B + D + (ACCOUNT_WRITE + CALL_STIPEND) + M) < N := by omega
    have h4 : ¬gas - (B + D + (ACCOUNT_WRITE + CALL_STIPEND) + M) - N < min g.toNat
        (maxMessageCallGas (gas - (B + D + (ACCOUNT_WRITE + CALL_STIPEND) + M) - N)) := by
      have := maxMessageCallGas_le (gas - (B + D + (ACCOUNT_WRITE + CALL_STIPEND) + M) - N)
      omega
    have hL : gas - M - (B + D + N + (ACCOUNT_WRITE + CALL_STIPEND)) =
        gas - (B + D + (ACCOUNT_WRITE + CALL_STIPEND) + M) - N := by
      omega
    have hG : gas - (min g.toNat
          (maxMessageCallGas (gas - (B + D + (ACCOUNT_WRITE + CALL_STIPEND) + M) - N)) +
        (B + D + N + (ACCOUNT_WRITE + CALL_STIPEND)) + M) =
        gas - (B + D + (ACCOUNT_WRITE + CALL_STIPEND) + M) - N - min g.toNat
          (maxMessageCallGas (gas - (B + D + (ACCOUNT_WRITE + CALL_STIPEND) + M) - N)) := by
      omega
    simp [callStep_eq, popCallOperands, popCallValue, CallKind.sendsValue, popWord, Stack.pop, bind,
      Except.bind, pure, Except.pure, accessAddress, hfork, checkGas, hng, hacc, hD, himpure,
      recordAccountRead, htw,
      callExtraGas, callNewAccountExecutionGas, callNewAccountGas,
      callNewAccountCost,
      callNewAccountStateGas, hC, hv',
      payCall_eq, messageCallGas, messageCallGasUsing, chargeGas, chargeStateGas,
      GasMeter.charge, GasMeter.chargeState,
      keepReads, GasMeter.gasLeft, hstatic, hB, hN, hM, h1, hk, h2, h3, h4, hgas', hL, hG]
    rw [finishCall_eq_skip (by simp [hstatic]) (by simpa using hskip)]
    simp [skipCall, refillStateGas, callerFrame, recordAccountRead, GasMeter.refill,
      GasMeter.credit, GasMeter.drain, pushWord, Stack.push, hlen, advance, Functor.map, Except.map,
      bind, Except.bind, pure, Except.pure]
  · simp only [callNewAccountGas_of_lt (Nat.lt_of_not_le hng)] at hgas ⊢
    have hsd : Fork.spuriousDragon ≤ fork := Nat.le_trans (by decide) hfork
    generalize hE : callBaseCost fork
      (AccessKind.of (toAddressMasked a) substate.accessedAddresses) +
      D + (if state.isAccountAlive (toAddressMasked a) = true then 0 else NEW_ACCOUNT) +
      CALL_VALUE = E
    generalize hM : (extendMemory memory.size [(i, isz), (o, osz)]).cost = M at hgas ⊢
    have hgas' : E + M ≤ gas := by
      rw [← hE]
      simpa [callNewAccountCost, callValueCost, hv', hng, hsd] using hgas
    have hmin : min g.toNat (maxMessageCallGas (gas - M - E)) + E + M ≤ gas := by
      have : maxMessageCallGas (gas - M - E) ≤ gas - M - E := Nat.sub_le _ _
      omega
    simp [callStep_eq, popCallOperands, popCallValue, CallKind.sendsValue, popWord, Stack.pop, bind,
      Except.bind, pure, Except.pure, accessAddress, hfork, checkGas, hng, hacc, hD, himpure,
      recordAccountRead, htw, hsd,
      callExtraGas, callNewAccountExecutionGas,
      callNewAccountCost, callNewAccountStateGas,
      callValueCost, hv',
      payCall_eq, messageCallGas, messageCallGasUsing, chargeGas, GasMeter.charge,
      keepReads, GasMeter.gasLeft, hstatic, hE, hM, hgas', Nat.not_lt.mpr hmin]
    rw [finishCall_eq_skip (by simp [hstatic]) (by simpa using hskip)]
    simp [skipCall, refillStateGas, callerFrame, recordAccountRead, GasMeter.refill,
      GasMeter.credit, GasMeter.drain, pushWord, Stack.push, hlen, advance, Functor.map, Except.map,
      bind, Except.bind, pure, Except.pure]

/-- The step of CALL with a value that a low balance or the depth limit stops sends no message. -/
theorem callStep_value_skip
    -- The fork is Berlin or later, so the access of EIP-2929 is priced.
    (hfork : .berlin ≤ fork)
    -- Take a frame, its operands, the rest of its stack and the code of the callee.
    {evm : Evm fork Nat} {g a v i isz o osz : U256} {rest : List U256} {calleeCode : ByteArray}
    -- The stack holds the gas, the address, the value, the input range and the output range.
    (hst : evm.stack.val = g :: a :: v :: i :: isz :: o :: osz :: rest)
    -- The value is not 0.
    (hv : v ≠ 0)
    -- The frame is not static, so it may change the state.
    (hstatic : evm.message.isStatic = false)
    -- The current account holds less than the value, or one more frame would pass the depth limit.
    (hskip : (evm.state.getAccount evm.message.currentTarget).balance < v ∨
      STACK_DEPTH_LIMIT < evm.message.depth + 1)
    -- The code of the callee is in the state.
    (hcode : evm.state.getCode (evm.state.getAccount (toAddressMasked a)).codeHash = .ok calleeCode)
    -- From Pectra, that code is no delegation of EIP-7702.
    (hdel : .pectra ≤ fork → delegatedAddress fork calleeCode = none)
    -- The frame has the gas for the extra price of a call with value and the growth of memory.
    (hgas : (callBaseCost fork (AccessKind.of (toAddressMasked a) evm.substate.accessedAddresses) +
          callNewAccountGas fork evm.state (toAddressMasked a) v + callValueCost fork v) +
      (extendMemory evm.memory.size [(i, isz), (o, osz)]).cost ≤ evm.gas)
    -- A pure frame calls only an allowed precompile, by EIP-8141, or the step halts.
    (hpure : evm.message.txEnv.pure = true → pureCallee fork (toAddressMasked a) = true) :
    -- The step succeeds and the frame goes on with a state `after`.
    ∃ after, callStep .call evm = .ok (.next after) ∧
      -- The code, its jump destinations and the message stay.
      after.code = evm.code ∧
      after.validJumpDestinations = evm.validJumpDestinations ∧
      after.message = evm.message ∧
      -- The counter moves to the next instruction.
      after.pc = evm.pc + 1 ∧
      -- The seven operands are replaced by 0, since no message is sent.
      after.stack.val = 0 :: rest ∧
      -- Memory grows to cover the input and the output ranges.
      after.memory = memoryExtend evm.memory
        (extendMemory evm.memory.size [(i, isz), (o, osz)]).expandBy ∧
      -- The frame pays the extra price, the gas it would pass on and the growth of memory.
      after.gas = evm.gas - ((messageCallGas fork v g.toNat evm.gas
          (extendMemory evm.memory.size [(i, isz), (o, osz)]).cost
          (callBaseCost fork (AccessKind.of (toAddressMasked a) evm.substate.accessedAddresses) +
            callNewAccountGas fork evm.state (toAddressMasked a) v + callValueCost fork v)).cost +
        (extendMemory evm.memory.size [(i, isz), (o, osz)]).cost) +
        -- It gets back the gas it would pass on and the stipend of 2300, but no state gas.
        (messageCallGas fork v g.toNat evm.gas
          (extendMemory evm.memory.size [(i, isz), (o, osz)]).cost
          (callBaseCost fork (AccessKind.of (toAddressMasked a) evm.substate.accessedAddresses) +
            callNewAccountGas fork evm.state (toAddressMasked a) v +
            callValueCost fork v)).subCall ∧
      -- The frame keeps its running flag, its error and its output.
      after.running = evm.running ∧
      after.error = evm.error ∧
      after.output = evm.output ∧
      -- The return data is empty.
      after.returnData = .empty ∧
      -- The state records reads of the callee and of the current account.
      after.state = (evm.state.recordAccountRead (toAddressMasked a)).recordAccountRead
        evm.message.currentTarget ∧
      -- The callee joins the accessed addresses of EIP-2929.
      after.substate = { evm.substate with
        accessedAddresses := evm.substate.accessedAddresses.insert (toAddressMasked a) } := by
  simpa only [routeCost, routeState, routeSub, Nat.add_zero] using
    callStep_value_skip_of_routes (route := none) hfork hst hv hstatic hskip hcode hdel
      (by simpa only [routeCost, Nat.add_zero] using hgas) (by simp) hpure

/-- The step of CALLCODE with any value, 0 included, sends a message along a route. -/
theorem callStep_callcode_value_of_routes
    -- The fork is Berlin or later, so the access of EIP-2929 is priced.
    (hfork : .berlin ≤ fork)
    -- Take a frame, its operands, the rest of its stack, the code of the callee and its route.
    {evm : Evm fork Nat} {g a v i isz o osz : U256} {rest : List U256} {calleeCode : ByteArray}
    {route : Route}
    -- The stack holds the gas, the address, the value, the input range and the output range.
    (hst : evm.stack.val = g :: a :: v :: i :: isz :: o :: osz :: rest)
    -- The current account holds at least the value, and the frame may be static.
    (hbal : v ≤ (evm.state.getAccount evm.message.currentTarget).balance)
    -- The account at the address holds the code `calleeCode`.
    (hcode : evm.state.getCode (evm.state.getAccount (toAddressMasked a)).codeHash = .ok calleeCode)
    -- The call to an account with that code follows `route`.
    (hroute : Routes fork evm.state calleeCode route)
    -- The depth of the frame must leave room for one more frame.
    (hdepth : evm.message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The gas covers the access, the route, the price of the value and memory, but no new account.
    (hgas : (callBaseCost fork (AccessKind.of (toAddressMasked a) evm.substate.accessedAddresses) +
          routeCost fork (evm.substate.accessedAddresses.insert (toAddressMasked a)) route +
          callValueCost fork v) +
      (extendMemory evm.memory.size [(i, isz), (o, osz)]).cost ≤ evm.gas)
    -- From Hegotá, a call to a protocol verifier follows no delegation, by EIP-8141.
    (hverifier : route.isSome → isProtocolVerifier fork (toAddressMasked a) = false)
    -- A pure frame calls only an allowed precompile, by EIP-8141, or the step halts.
    (hpure : evm.message.txEnv.pure = true → pureCallee fork (toAddressMasked a) = true) :
    -- The frame pops the operands.
    ∃ stack : Stack, stack.val = rest ∧
      -- Memory grows to cover the input and the output ranges.
      let growth := extendMemory evm.memory.size [(i, isz), (o, osz)]
      -- The callee joins the accessed addresses of EIP-2929.
      let accessed := evm.substate.accessedAddresses.insert (toAddressMasked a)
      -- The route costs `dc`, once the address is accessed.
      let dc := routeCost fork accessed route
      -- The call asks for `g` gas, sends the value `v`, and adds the route to the extra price.
      let callGas := messageCallGas fork v g.toNat evm.gas growth.cost
        (callBaseCost fork (AccessKind.of (toAddressMasked a) evm.substate.accessedAddresses) + dc +
          callValueCost fork v)
      -- The calling frame is the one that every call builds once it has paid.
      let caller := callerFrame
        { evm with
          stack
          -- The frame pays the extra price, the growth of memory and the gas that it passes on.
          gas := evm.gas - (callGas.cost + growth.cost)
          -- It records the read of the address, and follows the route.
          state := routeState (evm.state.recordAccountRead (toAddressMasked a)) route
          -- It accesses the address, and the delegate of the route if any.
          substate := routeSub { evm.substate with accessedAddresses := accessed } route }
        growth.expandBy
      -- The step succeeds and sends a message from the calling frame.
      callStep .callcode evm = .ok (.child caller
        -- The message runs the code of the route on and from the current account, with `v`.
        (callMessage .callcode
          { gas := g, address := toAddressMasked a, value := v, inputStart := i, inputSize := isz,
            outputStart := o, outputSize := osz }
          { codeAddress := routeAddr (toAddressMasked a) route, code := routeCode calleeCode route,
            delegated := route.isSome, accessCost := dc }
          callGas.subCall 0 caller)
        -- The caller resumes with the output range, and refills no state gas.
        (resumeCall fork caller 0 o osz)) := by
  rcases evm with ⟨pc, ⟨l, hl⟩, memory, code, valid, gas, running, message, output, returnData,
    state, substate, error⟩
  simp only at hst
  subst hst
  simp only at hcode hroute hgas hdepth hbal hpure ⊢
  have himpure : ¬(message.txEnv.pure = true ∧ pureCallee fork (toAddressMasked a) = false) :=
    fun ⟨hp, hc⟩ => by simp [hpure hp] at hc
  -- The call reads the address, then follows the route to the code that it runs.
  have hacc := fun known (e : Evm fork Nat)
      (hs : e.state = state.recordAccountRead (toAddressMasked a)) =>
    accessDelegation_of_routes (known := known) (by rw [hs]; simpa using hcode)
      (by rw [hs]; exact hroute.recordAccountRead) hverifier
  have htw : Fork.tangerineWhistle ≤ fork := Nat.le_trans (by decide) hfork
  have hbal' : ¬(state.getAccount message.currentTarget).balance < v := by
    simpa [BitVec.lt_def, BitVec.le_def] using hbal
  -- CALLCODE pays in one charge at every fork, as CALL does before Glamsterdam.
  generalize hB : callBaseCost fork (AccessKind.of (toAddressMasked a) substate.accessedAddresses) =
    B at hgas ⊢
  generalize hD : routeCost fork (substate.accessedAddresses.insert (toAddressMasked a)) route =
    D at hgas ⊢
  generalize hC : callValueCost fork v = C at hgas ⊢
  generalize hM : (extendMemory memory.size [(i, isz), (o, osz)]).cost = M at hgas ⊢
  have hk0 : ¬gas < B + C + M := by omega
  have hk : ¬gas < B + C + M + D := by omega
  have hle : B + D + C + M ≤ gas := by omega
  have hmin : min g.toNat (maxMessageCallGas (gas - M - (B + D + C))) + (B + D + C) + M ≤ gas := by
    have : maxMessageCallGas (gas - M - (B + D + C)) ≤ gas - M - (B + D + C) := Nat.sub_le _ _
    omega
  simp [callStep_eq, popCallOperands, popCallValue, CallKind.sendsValue, popWord, Stack.pop, bind,
    Except.bind, pure, Except.pure, accessAddress, hfork, checkGas, hacc, himpure,
    recordAccountRead, htw,
    callExtraGas, callNewAccountExecutionGas, callNewAccountStateGas,
    payCall_eq, messageCallGas, messageCallGasUsing, chargeGas, GasMeter.charge,
    finishCall, finishCallUsing, genericCall, keepReads,
    GasMeter.gasLeft, GasMeter.reservoir, Nat.not_lt.mpr hdepth, hB, hD, hC, hM, hk0, hk, hle,
    Nat.not_lt.mpr hmin, hbal']
  simp at hl
  omega

/-- The step of CALLCODE with any value, 0 included, sends a message to run the code of `a`. -/
theorem callStep_callcode_value
    -- The fork is Berlin or later, so the access of EIP-2929 is priced.
    (hfork : .berlin ≤ fork)
    -- Take a frame, its operands, the rest of its stack and the code of the callee.
    {evm : Evm fork Nat} {g a v i isz o osz : U256} {rest : List U256} {calleeCode : ByteArray}
    -- The stack holds the gas, the address, the value, the input range and the output range.
    (hst : evm.stack.val = g :: a :: v :: i :: isz :: o :: osz :: rest)
    -- The current account holds at least the value, and the frame may be static.
    (hbal : v ≤ (evm.state.getAccount evm.message.currentTarget).balance)
    -- The code of the callee is in the state.
    (hcode : evm.state.getCode (evm.state.getAccount (toAddressMasked a)).codeHash = .ok calleeCode)
    -- From Pectra, that code is no delegation of EIP-7702.
    (hdel : .pectra ≤ fork → delegatedAddress fork calleeCode = none)
    -- The depth of the frame must leave room for one more frame.
    (hdepth : evm.message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The gas covers the access, the price of the value and memory, but no new account.
    (hgas : (callBaseCost fork (AccessKind.of (toAddressMasked a) evm.substate.accessedAddresses) +
          callValueCost fork v) +
      (extendMemory evm.memory.size [(i, isz), (o, osz)]).cost ≤ evm.gas)
    -- A pure frame calls only an allowed precompile, by EIP-8141, or the step halts.
    (hpure : evm.message.txEnv.pure = true → pureCallee fork (toAddressMasked a) = true) :
    -- The frame pops the operands.
    ∃ stack : Stack, stack.val = rest ∧
      -- Memory grows to cover the input and the output ranges.
      let growth := extendMemory evm.memory.size [(i, isz), (o, osz)]
      -- The callee joins the accessed addresses of EIP-2929.
      let accessed := evm.substate.accessedAddresses.insert (toAddressMasked a)
      -- The call asks for `g` gas, sends the value `v`, and has the extra price above.
      let callGas := messageCallGas fork v g.toNat evm.gas growth.cost
        (callBaseCost fork (AccessKind.of (toAddressMasked a) evm.substate.accessedAddresses) +
          callValueCost fork v)
      -- The calling frame is the one that every call builds once it has paid.
      let caller := callerFrame
        { evm with
          stack
          -- The frame pays the extra price, the growth of memory and the gas that it passes on.
          gas := evm.gas - (callGas.cost + growth.cost)
          -- It accesses the address and records its read.
          state := evm.state.recordAccountRead (toAddressMasked a)
          substate := { evm.substate with accessedAddresses := accessed } }
        growth.expandBy
      -- The step succeeds and sends a message from the calling frame.
      callStep .callcode evm = .ok (.child caller
        -- The message runs on and from the current account, with `v` and no reservoir.
        (callMessage .callcode ⟨g, toAddressMasked a, v, i, isz, o, osz⟩
          ⟨toAddressMasked a, calleeCode, false, 0⟩ callGas.subCall 0 caller)
        -- The caller resumes with the output range, and refills no state gas.
        (resumeCall fork caller 0 o osz)) := by
  obtain ⟨stack, hstack, h⟩ := callStep_callcode_value_of_routes (route := none) hfork hst hbal
    hcode hdel hdepth (by simpa only [routeCost, Nat.add_zero] using hgas) (by simp) hpure
  exact ⟨stack, hstack, h⟩

/-- From Berlin, CALLCODE along a route that the balance or the depth limit stops pushes 0. -/
theorem callStep_callcode_value_skip_of_routes
    -- The fork is Berlin or later, so the access of EIP-2929 is priced.
    (hfork : .berlin ≤ fork)
    -- Take a frame, its operands, the rest of its stack, the code of the callee and its route.
    {evm : Evm fork Nat} {g a v i isz o osz : U256} {rest : List U256} {calleeCode : ByteArray}
    {route : Route}
    -- The stack holds the gas, the address, the value, the input range and the output range.
    (hst : evm.stack.val = g :: a :: v :: i :: isz :: o :: osz :: rest)
    -- The balance is below the value, or one more frame would pass the depth limit, static or not.
    (hskip : (evm.state.getAccount evm.message.currentTarget).balance < v ∨
      STACK_DEPTH_LIMIT < evm.message.depth + 1)
    -- The account at the address holds the code `calleeCode`.
    (hcode : evm.state.getCode (evm.state.getAccount (toAddressMasked a)).codeHash = .ok calleeCode)
    -- The call to an account with that code follows `route`.
    (hroute : Routes fork evm.state calleeCode route)
    -- The gas covers the access, the route, the price of the value and the growth of memory.
    (hgas : (callBaseCost fork (AccessKind.of (toAddressMasked a) evm.substate.accessedAddresses) +
          routeCost fork (evm.substate.accessedAddresses.insert (toAddressMasked a)) route +
          callValueCost fork v) +
      (extendMemory evm.memory.size [(i, isz), (o, osz)]).cost ≤ evm.gas)
    -- From Hegotá, a call to a protocol verifier follows no delegation, by EIP-8141.
    (hverifier : route.isSome → isProtocolVerifier fork (toAddressMasked a) = false)
    -- A pure frame calls only an allowed precompile, by EIP-8141, or the step halts.
    (hpure : evm.message.txEnv.pure = true → pureCallee fork (toAddressMasked a) = true) :
    -- Memory grows to cover the input and the output ranges.
    let growth := extendMemory evm.memory.size [(i, isz), (o, osz)]
    -- The callee joins the accessed addresses of EIP-2929.
    let accessed := evm.substate.accessedAddresses.insert (toAddressMasked a)
    -- The call would ask for `g` gas and send `v`, and its extra price adds the route.
    let callGas := messageCallGas fork v g.toNat evm.gas growth.cost
      (callBaseCost fork (AccessKind.of (toAddressMasked a) evm.substate.accessedAddresses) +
        routeCost fork accessed route + callValueCost fork v)
    -- The step succeeds and the frame goes on with a state `after`.
    ∃ after, callStep .callcode evm = .ok (.next after) ∧
      -- The code, its jump destinations and the message stay.
      after.code = evm.code ∧
      after.validJumpDestinations = evm.validJumpDestinations ∧
      after.message = evm.message ∧
      -- The counter moves to the next instruction.
      after.pc = evm.pc + 1 ∧
      -- The seven operands are replaced by 0, since no message is sent.
      after.stack.val = 0 :: rest ∧
      -- Memory grows to cover the input and the output ranges.
      after.memory = memoryExtend evm.memory growth.expandBy ∧
      -- It pays the call and memory, and gets back the gas it would pass on, with any stipend.
      after.gas = evm.gas - (callGas.cost + growth.cost) + callGas.subCall ∧
      -- The frame keeps its running flag, its error and its output.
      after.running = evm.running ∧
      after.error = evm.error ∧
      after.output = evm.output ∧
      -- The return data is empty.
      after.returnData = .empty ∧
      -- The state records reads of the callee, of the delegate if any, and of the current account.
      after.state =
        (routeState (evm.state.recordAccountRead (toAddressMasked a)) route).recordAccountRead
          evm.message.currentTarget ∧
      -- The callee, and the delegate if any, join the accessed addresses of EIP-2929.
      after.substate = routeSub { evm.substate with accessedAddresses := accessed } route := by
  rcases evm with ⟨pc, ⟨l, hl⟩, memory, code, valid, gas, running, message, output, returnData,
    state, substate, error⟩
  simp only at hst
  subst hst
  simp only at hcode hroute hgas hskip hpure ⊢
  have himpure : ¬(message.txEnv.pure = true ∧ pureCallee fork (toAddressMasked a) = false) :=
    fun ⟨hp, hc⟩ => by simp [hpure hp] at hc
  -- The call reads the address, then follows the route to the code that it runs.
  have hacc := fun known (e : Evm fork Nat)
      (hs : e.state = state.recordAccountRead (toAddressMasked a)) =>
    accessDelegation_of_routes (known := known) (by rw [hs]; simpa using hcode)
      (by rw [hs]; exact hroute.recordAccountRead) hverifier
  have htw : Fork.tangerineWhistle ≤ fork := Nat.le_trans (by decide) hfork
  have hlen : rest.length ≠ STACK_LIMIT := by simp at hl; omega
  -- CALLCODE pays in one charge at every fork, and refills no state gas, since it pays none.
  generalize hB : callBaseCost fork (AccessKind.of (toAddressMasked a) substate.accessedAddresses) =
    B at hgas ⊢
  generalize hD : routeCost fork (substate.accessedAddresses.insert (toAddressMasked a)) route =
    D at hgas ⊢
  generalize hC : callValueCost fork v = C at hgas ⊢
  generalize hM : (extendMemory memory.size [(i, isz), (o, osz)]).cost = M at hgas ⊢
  have hk0 : ¬gas < B + C + M := by omega
  have hk : ¬gas < B + C + M + D := by omega
  have hle : B + D + C + M ≤ gas := by omega
  have hmin : min g.toNat (maxMessageCallGas (gas - M - (B + D + C))) + (B + D + C) + M ≤ gas := by
    have : maxMessageCallGas (gas - M - (B + D + C)) ≤ gas - M - (B + D + C) := Nat.sub_le _ _
    omega
  simp [callStep_eq, popCallOperands, popCallValue, CallKind.sendsValue, popWord, Stack.pop, bind,
    Except.bind, pure, Except.pure, accessAddress, hfork, checkGas, hacc, himpure,
    recordAccountRead, htw,
    callExtraGas, callNewAccountExecutionGas, callNewAccountStateGas,
    payCall_eq, messageCallGas, messageCallGasUsing, chargeGas, GasMeter.charge,
    keepReads, GasMeter.gasLeft, hB, hD, hC, hM, hk0, hk, hle, Nat.not_lt.mpr hmin]
  rw [finishCall_eq_skip (by simp) (by simpa using hskip)]
  simp [skipCall, refillStateGas, callerFrame, recordAccountRead, GasMeter.refill, GasMeter.credit,
    GasMeter.drain, pushWord, Stack.push, hlen, advance, Functor.map, Except.map, bind,
    Except.bind, pure, Except.pure]

/-- The step of CALLCODE that a low balance or the depth limit stops sends no message. -/
theorem callStep_callcode_value_skip
    -- The fork is Berlin or later, so the access of EIP-2929 is priced.
    (hfork : .berlin ≤ fork)
    {evm : Evm fork Nat} {g a v i isz o osz : U256} {rest : List U256} {calleeCode : ByteArray}
    -- The stack holds the gas, the address, the value, the input range and the output range.
    (hst : evm.stack.val = g :: a :: v :: i :: isz :: o :: osz :: rest)
    -- The balance is below the value, or one more frame would pass the depth limit, static or not.
    (hskip : (evm.state.getAccount evm.message.currentTarget).balance < v ∨
      STACK_DEPTH_LIMIT < evm.message.depth + 1)
    -- The code of the callee is in the state.
    (hcode : evm.state.getCode (evm.state.getAccount (toAddressMasked a)).codeHash = .ok calleeCode)
    -- From Pectra, that code is no delegation of EIP-7702.
    (hdel : .pectra ≤ fork → delegatedAddress fork calleeCode = none)
    -- The frame has the gas for the access, the price of the value and the growth of memory.
    (hgas : (callBaseCost fork (AccessKind.of (toAddressMasked a) evm.substate.accessedAddresses) +
          callValueCost fork v) +
      (extendMemory evm.memory.size [(i, isz), (o, osz)]).cost ≤ evm.gas)
    -- A pure frame calls only an allowed precompile, by EIP-8141, or the step halts.
    (hpure : evm.message.txEnv.pure = true → pureCallee fork (toAddressMasked a) = true) :
    -- The step succeeds and the frame goes on with a state `after`.
    ∃ after, callStep .callcode evm = .ok (.next after) ∧
      -- The code, its jump destinations and the message stay.
      after.code = evm.code ∧
      after.validJumpDestinations = evm.validJumpDestinations ∧
      after.message = evm.message ∧
      -- The counter moves to the next instruction.
      after.pc = evm.pc + 1 ∧
      -- The seven operands are replaced by 0, since no message is sent.
      after.stack.val = 0 :: rest ∧
      -- Memory grows to cover the input and the output ranges.
      after.memory = memoryExtend evm.memory
        (extendMemory evm.memory.size [(i, isz), (o, osz)]).expandBy ∧
      -- It pays the call and memory, and gets back the gas it would pass on, with any stipend.
      after.gas = evm.gas - ((messageCallGas fork v g.toNat evm.gas
          (extendMemory evm.memory.size [(i, isz), (o, osz)]).cost
          (callBaseCost fork (AccessKind.of (toAddressMasked a) evm.substate.accessedAddresses) +
            callValueCost fork v)).cost +
        (extendMemory evm.memory.size [(i, isz), (o, osz)]).cost) +
        (messageCallGas fork v g.toNat evm.gas
          (extendMemory evm.memory.size [(i, isz), (o, osz)]).cost
          (callBaseCost fork (AccessKind.of (toAddressMasked a) evm.substate.accessedAddresses) +
            callValueCost fork v)).subCall ∧
      -- The frame keeps running, with no error and its output.
      after.running = evm.running ∧
      after.error = evm.error ∧
      after.output = evm.output ∧
      -- The return data is empty.
      after.returnData = .empty ∧
      -- The state records reads of the callee and of the current account.
      after.state = (evm.state.recordAccountRead (toAddressMasked a)).recordAccountRead
        evm.message.currentTarget ∧
      -- The callee joins the accessed addresses of EIP-2929.
      after.substate = { evm.substate with
        accessedAddresses := evm.substate.accessedAddresses.insert (toAddressMasked a) } := by
  simpa only [routeCost, routeState, routeSub, Nat.add_zero] using
    callStep_callcode_value_skip_of_routes (route := none) hfork hst hskip hcode hdel
      (by simpa only [routeCost, Nat.add_zero] using hgas) (by simp) hpure

/-- From Berlin, CALL with any value along a route fails below its price before the message. -/
theorem callStep_value_fails_of_routes
    -- The fork is Berlin or later, so the access of EIP-2929 is priced.
    (hfork : .berlin ≤ fork)
    -- Take a frame, its operands, the rest of its stack, the code of the callee and its route.
    {evm : Evm fork Nat} {g a v i isz o osz : U256} {rest : List U256} {calleeCode : ByteArray}
    {route : Route}
    -- The stack holds the gas, the address, the value, the input range and the output range.
    (hst : evm.stack.val = g :: a :: v :: i :: isz :: o :: osz :: rest)
    -- The account at the address holds the code `calleeCode`.
    (hcode : evm.state.getCode (evm.state.getAccount (toAddressMasked a)).codeHash = .ok calleeCode)
    -- The call to an account with that code follows `route`.
    (hroute : Routes fork evm.state calleeCode route)
    -- The gas is below the price of the call before the gas it passes on.
    (hgas : evm.gas <
      -- That price is the access to the address.
      (callBaseCost fork (AccessKind.of (toAddressMasked a) evm.substate.accessedAddresses) +
          -- It adds the access to the delegate, if any.
          routeCost fork (evm.substate.accessedAddresses.insert (toAddressMasked a)) route +
          -- It adds any new account and the price of the value.
          callNewAccountGas fork evm.state (toAddressMasked a) v + callValueCost fork v) +
        -- It adds the growth of memory.
        (extendMemory evm.memory.size [(i, isz), (o, osz)]).cost)
    -- From Hegotá, a call to a protocol verifier follows no delegation, by EIP-8141.
    (hverifier : route.isSome → isProtocolVerifier fork (toAddressMasked a) = false) :
    -- The step fails, or halts the frame with an error.
    StepFails (callStep .call evm) := by
  rcases evm with ⟨pc, ⟨l, hl⟩, memory, code, valid, gas, running, message, output, returnData,
    state, substate, error⟩
  simp only at hst
  subst hst
  simp only at hcode hroute hgas ⊢
  -- The call reads the address, then follows the route to the code that it runs.
  have hacc := fun known (e : Evm fork Nat)
      (hs : e.state = state.recordAccountRead (toAddressMasked a)) =>
    accessDelegation_of_routes (known := known) (by rw [hs]; simpa using hcode)
      (by rw [hs]; exact hroute.recordAccountRead) hverifier
  generalize hD : routeCost fork (substate.accessedAddresses.insert (toAddressMasked a)) route =
    D at hgas
  by_cases hng : fork ≥ .glamsterdam
  · -- From Glamsterdam, CALL with a value in a static frame fails right after its pops.
    by_cases hS : message.isStatic = true ∧ v ≠ 0
    · exact .inl ⟨_, callStep_of_static_value_of_glamsterdam
        (call := ⟨g, toAddressMasked a, v, i, isz, o, osz⟩) hng rfl hS.1 hS.2⟩
    have hS' : ¬(message.isStatic = true ∧ ¬v = 0#256) := hS
    by_cases himpure : message.txEnv.pure = true ∧ pureCallee fork (toAddressMasked a) = false
    · refine .inl ⟨.impureInstruction 0xfa, ?_⟩
      simp [callStep_eq, popCallOperands, popCallValue, CallKind.sendsValue, popWord, Stack.pop,
        bind, Except.bind, pure, Except.pure, hS', himpure, throw, throwThe, MonadExceptOf.throw]
    have impure := eq_false himpure
    have short : gas <
        callBaseCost fork (AccessKind.of (toAddressMasked a) substate.accessedAddresses) + D +
          callNewAccountGas fork state (toAddressMasked a) v + callValueCost fork v +
          (extendMemory memory.size [(i, isz), (o, osz)]).cost := by
      simpa using hgas
    generalize hB : callBaseCost fork
      (AccessKind.of (toAddressMasked a) substate.accessedAddresses) =
      B at short
    generalize hM : (extendMemory memory.size [(i, isz), (o, osz)]).cost = M at short
    -- The check of the access, the price of the value and memory comes first.
    by_cases c1 : gas < B + callValueCost fork v + M
    · have c1' : GasMeter.gasLeft gas < callBaseCost fork (accessAddress
          ⟨pc, ⟨_, hl⟩, memory, code, valid, gas, running, message, output, returnData, state,
            substate, error⟩ (toAddressMasked a)).1 + callValueCost fork v + M := by
        simpa [accessAddress, GasMeter.gasLeft, hB, hfork] using c1
      exact .inl ⟨_, (callStep_eq_error_iff (e := .outOfGas) rfl).mpr
        (.inr ⟨⟨g, toAddressMasked a, v, i, isz, o, osz⟩, _, rfl,
          .inr (.inr ⟨by simpa using hS', by simpa using impure, hng,
            by simpa [hM] using c1', rfl⟩)⟩)⟩
    -- Then the check of the access to the delegate, if any, halts the frame.
    by_cases c2 : gas < B + callValueCost fork v + M + D
    · have hsome : route.isSome = true := by
        rcases route with _ | ⟨d, dCode⟩
        · simp only [routeCost] at hD
          omega
        · rfl
      simp [callStep_eq, popCallOperands, popCallValue, CallKind.sendsValue, popWord, Stack.pop,
        bind, Except.bind, pure, Except.pure, accessAddress, hfork, checkGas, hng, hS', hB, hM,
        c1, hacc, hD, impure, hsome, recordAccountRead, keepReads, GasMeter.gasLeft, c2]
      exact .inr ⟨_, rfl, rfl, nofun, rfl⟩
    -- Past both checks, the frame pays them, and the state gas of a new account fails.
    generalize hN : (if ¬v = 0#256 ∧ state.isAccountAlive (toAddressMasked a) = false then
      NEW_ACCOUNT_STATE_GAS else 0) = N
    have hnew : callNewAccountGas fork state (toAddressMasked a) v = N := by
      rw [← hN]
      simp [callNewAccountGas, callNewAccountCost, callNewAccountStateGas, hng]
    have c2' : ¬gas < B + D + callValueCost fork v + M := by omega
    have c3 : gas - (B + D + callValueCost fork v + M) < N := by omega
    simp [callStep_eq, popCallOperands, popCallValue, CallKind.sendsValue, popWord, Stack.pop,
      bind, Except.bind, pure, Except.pure, accessAddress, hfork, checkGas, hng, hS', hB, hM, c1,
      c2, hacc, hD, impure, recordAccountRead,
      callExtraGas, callNewAccountExecutionGas, callNewAccountCost,
      callNewAccountStateGas, payCall_eq, chargeGas, chargeStateGas, GasMeter.charge,
      GasMeter.chargeState, keepReads, GasMeter.gasLeft, hN, c2', c3]
    exact .inr ⟨_, rfl, rfl, nofun, rfl⟩
  · simp only [callNewAccountGas_of_lt (Nat.lt_of_not_le hng)] at hgas
    by_cases himpure : message.txEnv.pure = true ∧ pureCallee fork (toAddressMasked a) = false
    · refine .inl ⟨.impureInstruction 0xfa, ?_⟩
      simp [callStep_eq, popCallOperands, popCallValue, CallKind.sendsValue, popWord, Stack.pop,
        bind, Except.bind, pure, Except.pure, hng, himpure, throw, throwThe, MonadExceptOf.throw]
    have impure := eq_false himpure
    -- The reads of the callee and of the delegate keep the price of a new account.
    have hread : callNewAccountCost fork
        (routeState (state.recordAccountRead (toAddressMasked a)) route) (toAddressMasked a) v =
        callNewAccountCost fork state (toAddressMasked a) v := by
      have hsd : Fork.spuriousDragon ≤ fork := Nat.le_trans (by decide) hfork
      simp [callNewAccountCost, hsd]
    generalize hE : callBaseCost fork
      (AccessKind.of (toAddressMasked a) substate.accessedAddresses) +
      D + callNewAccountCost fork state (toAddressMasked a) v + callValueCost fork v = E
    generalize hM : (extendMemory memory.size [(i, isz), (o, osz)]).cost = M
    have short : gas < E + M := by
      rw [← hE, ← hM]
      simpa using hgas
    -- The one charge of the call is at least the extra price, so it fails, and the frame halts.
    have charge : gas < (messageCallGas fork v g.toNat gas M E).cost + M := by
      have : E ≤ (messageCallGas fork v g.toNat gas M E).cost := extraGas_le_cost
      omega
    simp [callStep_eq, popCallOperands, popCallValue, CallKind.sendsValue, popWord, Stack.pop,
      bind, Except.bind, pure, Except.pure, accessAddress, hfork, checkGas, hng, hacc, hD,
      impure, recordAccountRead,
      callExtraGas, callNewAccountExecutionGas, callNewAccountStateGas, payCall_eq, chargeGas,
      GasMeter.charge, keepReads, GasMeter.gasLeft, hread, hE, hM, charge]
    exact .inr ⟨_, rfl, rfl, nofun, rfl⟩

/-- The step of CALL with any value, short of its price before the gas it passes on, fails. -/
theorem callStep_value_fails
    -- The fork is Berlin or later, so the access of EIP-2929 is priced.
    (hfork : .berlin ≤ fork)
    -- Take a frame, its operands, the rest of its stack and the code of the callee.
    {evm : Evm fork Nat} {g a v i isz o osz : U256} {rest : List U256} {calleeCode : ByteArray}
    -- The stack holds the gas, the address, the value, the input range and the output range.
    (hst : evm.stack.val = g :: a :: v :: i :: isz :: o :: osz :: rest)
    -- The code of the callee is in the state.
    (hcode : evm.state.getCode (evm.state.getAccount (toAddressMasked a)).codeHash = .ok calleeCode)
    -- From Pectra, that code is no delegation of EIP-7702.
    (hdel : .pectra ≤ fork → delegatedAddress fork calleeCode = none)
    -- The gas is below the sum of the access, any new account, the price of the value and memory.
    (hgas : evm.gas <
      (callBaseCost fork (AccessKind.of (toAddressMasked a) evm.substate.accessedAddresses) +
          callNewAccountGas fork evm.state (toAddressMasked a) v + callValueCost fork v) +
        (extendMemory evm.memory.size [(i, isz), (o, osz)]).cost) :
    -- The step fails, or halts the frame with an error.
    StepFails (callStep .call evm) := by
  simpa only [routeCost, Nat.add_zero] using
    callStep_value_fails_of_routes (route := none) hfork hst hcode hdel
      (by simpa only [routeCost, Nat.add_zero] using hgas) (by simp)

/-- From Berlin, CALLCODE with any value along a route fails below its price before the message. -/
theorem callStep_callcode_value_fails_of_routes
    -- The fork is Berlin or later, so the access of EIP-2929 is priced.
    (hfork : .berlin ≤ fork)
    -- Take a frame, its operands, the rest of its stack, the code of the callee and its route.
    {evm : Evm fork Nat} {g a v i isz o osz : U256} {rest : List U256} {calleeCode : ByteArray}
    {route : Route}
    -- The stack holds the gas, the address, the value, the input range and the output range.
    (hst : evm.stack.val = g :: a :: v :: i :: isz :: o :: osz :: rest)
    -- The account at the address holds the code `calleeCode`.
    (hcode : evm.state.getCode (evm.state.getAccount (toAddressMasked a)).codeHash = .ok calleeCode)
    -- The call to an account with that code follows `route`.
    (hroute : Routes fork evm.state calleeCode route)
    -- The gas is below the price of the call before the gas it passes on.
    (hgas : evm.gas <
      -- That price is the access to the address.
      (callBaseCost fork (AccessKind.of (toAddressMasked a) evm.substate.accessedAddresses) +
          -- It adds the access to the delegate, if any, and the price of the value.
          routeCost fork (evm.substate.accessedAddresses.insert (toAddressMasked a)) route +
          callValueCost fork v) +
        -- It adds the growth of memory.
        (extendMemory evm.memory.size [(i, isz), (o, osz)]).cost)
    -- From Hegotá, a call to a protocol verifier follows no delegation, by EIP-8141.
    (hverifier : route.isSome → isProtocolVerifier fork (toAddressMasked a) = false) :
    -- The step fails, or halts the frame with an error.
    StepFails (callStep .callcode evm) := by
  rcases evm with ⟨pc, ⟨l, hl⟩, memory, code, valid, gas, running, message, output, returnData,
    state, substate, error⟩
  simp only at hst
  subst hst
  simp only at hcode hroute hgas ⊢
  -- The call reads the address, then follows the route to the code that it runs.
  have hacc := fun known (e : Evm fork Nat)
      (hs : e.state = state.recordAccountRead (toAddressMasked a)) =>
    accessDelegation_of_routes (known := known) (by rw [hs]; simpa using hcode)
      (by rw [hs]; exact hroute.recordAccountRead) hverifier
  by_cases himpure : message.txEnv.pure = true ∧ pureCallee fork (toAddressMasked a) = false
  · refine .inl ⟨.impureInstruction 0xfa, ?_⟩
    simp [callStep_eq, popCallOperands, popCallValue, CallKind.sendsValue, popWord, Stack.pop,
      bind, Except.bind, pure, Except.pure, himpure, throw, throwThe, MonadExceptOf.throw]
  have impure := eq_false himpure
  generalize hD : routeCost fork (substate.accessedAddresses.insert (toAddressMasked a)) route =
    D at hgas
  -- From Glamsterdam, the check before the read of the callee fails, or the check of the delegate.
  by_cases hng : fork ≥ .glamsterdam
  · generalize hB : callBaseCost fork
      (AccessKind.of (toAddressMasked a) substate.accessedAddresses) =
      B at hgas
    generalize hM : (extendMemory memory.size [(i, isz), (o, osz)]).cost = M at hgas
    by_cases c1 : gas < B + callValueCost fork v + M
    · have short : GasMeter.gasLeft gas < callBaseCost fork (accessAddress
          ⟨pc, ⟨_, hl⟩, memory, code, valid, gas, running, message, output, returnData, state,
            substate, error⟩ (toAddressMasked a)).1 + callValueCost fork v +
          (extendMemory memory.size [(i, isz), (o, osz)]).cost := by
        simpa [accessAddress, GasMeter.gasLeft, hfork, hB, hM] using c1
      exact .inl ⟨_, (callStep_eq_error_iff (e := .outOfGas) rfl).mpr
        (.inr ⟨⟨g, toAddressMasked a, v, i, isz, o, osz⟩, _, rfl,
          .inr (.inr ⟨nofun, by simpa using impure, hng, short, rfl⟩)⟩)⟩
    -- Past it, the check of the access to the delegate halts the frame.
    have c2 : gas < B + callValueCost fork v + M + D := by omega
    have hsome : route.isSome = true := by
      rcases route with _ | ⟨d, dCode⟩
      · simp only [routeCost] at hD
        omega
      · rfl
    simp [callStep_eq, popCallOperands, popCallValue, CallKind.sendsValue, popWord, Stack.pop,
      bind, Except.bind, pure, Except.pure, accessAddress, hfork, checkGas, hng, hB, hM,
      c1, hacc, hD, impure, hsome, recordAccountRead, keepReads, GasMeter.gasLeft, c2]
    exact .inr ⟨_, rfl, rfl, nofun, rfl⟩
  -- Before, the one charge of the call fails, and the frame halts.
  · generalize hE : callBaseCost fork
      (AccessKind.of (toAddressMasked a) substate.accessedAddresses) +
      D + callValueCost fork v = E
    generalize hM : (extendMemory memory.size [(i, isz), (o, osz)]).cost = M
    have short : gas < E + M := by
      rw [← hE, ← hM]
      simpa using hgas
    -- The charge is at least the extra price, so it fails.
    have charge : gas < (messageCallGas fork v g.toNat gas M E).cost + M := by
      have : E ≤ (messageCallGas fork v g.toNat gas M E).cost := extraGas_le_cost
      omega
    simp [callStep_eq, popCallOperands, popCallValue, CallKind.sendsValue, popWord, Stack.pop,
      bind, Except.bind, pure, Except.pure, accessAddress, hfork, checkGas, hng, hacc, hD,
      impure, recordAccountRead,
      callExtraGas, callNewAccountExecutionGas, callNewAccountStateGas, payCall_eq, chargeGas,
      GasMeter.charge, keepReads, GasMeter.gasLeft, hE, hM, charge]
    exact .inr ⟨_, rfl, rfl, nofun, rfl⟩

/-- The step of CALLCODE with any value, short of its price before the gas it passes on, fails. -/
theorem callStep_callcode_value_fails
    -- The fork is Berlin or later, so the access of EIP-2929 is priced.
    (hfork : .berlin ≤ fork)
    -- Take a frame, its operands, the rest of its stack and the code of the callee.
    {evm : Evm fork Nat} {g a v i isz o osz : U256} {rest : List U256} {calleeCode : ByteArray}
    -- The stack holds the gas, the address, the value, the input range and the output range.
    (hst : evm.stack.val = g :: a :: v :: i :: isz :: o :: osz :: rest)
    -- The code of the callee is in the state.
    (hcode : evm.state.getCode (evm.state.getAccount (toAddressMasked a)).codeHash = .ok calleeCode)
    -- From Pectra, that code is no delegation of EIP-7702.
    (hdel : .pectra ≤ fork → delegatedAddress fork calleeCode = none)
    -- The gas is below the sum of the access, the price of the value and memory.
    (hgas : evm.gas <
      (callBaseCost fork (AccessKind.of (toAddressMasked a) evm.substate.accessedAddresses) +
          callValueCost fork v) +
        (extendMemory evm.memory.size [(i, isz), (o, osz)]).cost) :
    -- The step fails, or halts the frame with an error.
    StepFails (callStep .callcode evm) := by
  simpa only [routeCost, Nat.add_zero] using
    callStep_callcode_value_fails_of_routes (route := none) hfork hst hcode hdel
      (by simpa only [routeCost, Nat.add_zero] using hgas) (by simp)

/-- From Berlin to before Glamsterdam, a call pays 2600 for a cold address, 100 for a warm one. -/
theorem callBaseCost_of_berlin (hfork : .berlin ≤ fork) (hglam : fork < .glamsterdam)
    (access : AccessKind) :
    callBaseCost fork access = if access = .cold then 2600 else 100 := by
  have hng : ¬fork ≥ .glamsterdam := Nat.not_le_of_lt hglam
  cases access <;> simp [callBaseCost, hfork, accountAccessCost, hng, WARM_ACCESS]

/-- CALL is no instruction of the frame alone: it sends a message. -/
theorem instruction_call : instruction (Meter := Nat) fork .call = none := by
  simp [instruction, stackOnlyStep, controlFlowStep, memoryDataStep, returnOpStep,
    environmentStep, accountStep, storageStep, transientStorageStep, logOpStep,
    selfdestructOpStep, frameStep, setselfdelegateOpStep, HOrElse.hOrElse, OrElse.orElse,
    Option.orElse]

/-- CALL runs the step of a call. -/
theorem messageInstruction_call :
    messageInstruction (Meter := Nat) fork .call = some (callStep .call) := by
  simp [messageInstruction, callInstruction, callInstructionFor,
    HOrElse.hOrElse, OrElse.orElse, Option.orElse]

variable {code : ByteArray} {message : Message fork} {pc : Nat} {memory : ByteArray} {gas : Nat}
  {state : State.TransactionState} {substate : Substate}
  {returnData : ByteArray}

/-- A call that sends no value of its own, to `to`, with a range of input and one of output. -/
theorem callKindWith
    -- The fork is Berlin or later, so the access of EIP-2929 is priced.
    (hfork : .berlin ≤ fork)
    -- The call is CALL or CALLCODE with no value, STATICCALL or DELEGATECALL.
    {kind : CallKind}
    -- Take the byte at the counter, its opcode and the assumption on the frame that ends a message.
    {byte : UInt8} {op : Op} {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    -- Take the gas asked for, the address, the two ranges and the rest of the stack.
    {asked to inputStart inputSize outputStart outputSize : U256} {rest : List U256}
    -- `access` is the kind of the access to `to`, and `calleeCode` is the code of the callee.
    {access : AccessKind} {calleeCode : ByteArray}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at the program counter is `byte`.
    (hbyte : code[pc] = byte)
    -- The byte decodes to the opcode `op` at the fork.
    (decoded : Op.ofByte fork byte = some op)
    -- That opcode is no instruction of the frame alone.
    (hnone : instruction (Meter := Nat) fork op = none)
    -- The opcode runs the step of a call of kind `kind`.
    (hrun : messageInstruction (Meter := Nat) fork op = some (callStep kind))
    -- The callee runs the code of `to`, which the state holds.
    (hcode : state.getCode (state.getAccount (toAddressMasked to)).codeHash = .ok calleeCode)
    -- From Pectra, that code is no delegation of EIP-7702.
    (hdel : .pectra ≤ fork → delegatedAddress fork calleeCode = none)
    -- The depth of the frame must leave room for one more frame.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The access is cold exactly when `to` is not yet an accessed address.
    (haccess : AccessKind.of (toAddressMasked to) substate.accessedAddresses = access)
    -- The frame has the gas for the access of EIP-2929 and the growth of memory.
    (hgas : (callBaseCost fork access) +
      (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost ≤
        gas)
    -- A pure frame runs only an admitted opcode, and calls only an allowed precompile, by EIP-8141.
    (hpure : message.txEnv.pure = true →
      op.pureAdmitted = true ∧ pureCallee fork (toAddressMasked to) = true) :
    -- The callee runs arbitrary code, so the rule takes an assumption on the frame that ends it.
    HoareUnder fork callee
      -- CALL and CALLCODE pop a value, here 0, and DELEGATECALL and STATICCALL pop none.
      (At code message pc (asked :: to :: ((if kind.sendsValue then [0] else []) ++
          inputStart :: inputSize :: outputStart :: outputSize :: rest))
        memory gas state substate returnData)
      -- There are a calling frame, a message and a frame that ends it, which meet the assumption.
      fun after => ∃ caller msg child, callee caller msg child ∧
        -- The callee leaves at most the gas of its message.
        child.gas ≤ msg.gas ∧
        -- The calling frame has recorded reads of `to` and of the current account.
        caller.state = (state.recordAccountRead (toAddressMasked to)).recordAccountRead
          message.currentTarget ∧
        -- Its substate adds `to` to the accessed addresses.
        caller.substate = { substate with
          accessedAddresses := substate.accessedAddresses.insert (toAddressMasked to) } ∧
        -- The message gets the gas asked for, at most all but one 64th of what is left, by EIP-150.
        msg.gas = (messageCallGas fork 0 asked.toNat gas
          (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost
          (callBaseCost fork access)).subCall ∧
        -- The sender is the current account, or the sender of the current message for DELEGATECALL.
        msg.caller = (if kind = .delegatecall then message.caller else message.currentTarget) ∧
        -- CALL and STATICCALL run on `to`, and CALLCODE and DELEGATECALL on the current account.
        msg.currentTarget = (if kind = .call ∨ kind = .staticcall then toAddressMasked to
          else message.currentTarget) ∧
        -- The target of the message is that same account.
        msg.target = some (if kind = .call ∨ kind = .staticcall then toAddressMasked to
          else message.currentTarget) ∧
        -- The code address of the message is `to`.
        msg.codeAddress = some (toAddressMasked to) ∧
        -- The message runs the code `calleeCode`.
        msg.code = calleeCode ∧
        -- The message carries the bytes of the input range, in the grown memory, as its data.
        msg.calldata = memoryReadBytes (memoryExtend memory
          (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).expandBy)
          inputStart.toNat inputSize.toNat ∧
        -- DELEGATECALL keeps the value of the current message, and the others carry 0.
        msg.value = (if kind = .delegatecall then message.value else 0) ∧
        -- The message is one level deeper than the frame.
        msg.depth = message.depth + 1 ∧
        -- The message is static for STATICCALL, and otherwise when the frame is.
        msg.isStatic = (kind == .staticcall || message.isStatic) ∧
        -- The caller pushes 1 when the callee ends with no error, and 0 otherwise.
        At code message (pc + 1) ((if child.error.isNone then 1 else 0) :: rest)
          -- Memory grows for both ranges.
          (memoryWrite (memoryExtend memory
            (extendMemory memory.size
              [(inputStart, inputSize), (outputStart, outputSize)]).expandBy)
            -- It writes as much of the start of the output as the output range holds.
            outputStart.toNat (child.output.extract 0 (min outputSize.toNat child.output.size)))
          -- The caller pays the call and memory, and gets back the gas that the callee leaves.
          (gas - ((messageCallGas fork 0 asked.toNat gas
            (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost
            (callBaseCost fork access)).cost +
            (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost) +
            child.gas)
          -- Its state and substate are those of the caller after it takes in the callee.
          (incorporateChild fork caller child).state (incorporateChild fork caller child).substate
          -- Its return data is the output of the callee.
          child.output after := by
  subst haccess
  refine (callKindRoute (route := none) hfork hlt hbyte decoded hnone hrun hcode hdel hdepth
    (by simpa only [routeCost, Nat.add_zero] using hgas) (by simp) hpure).toUnder.consequence
    (fun _ h => h) ?_
  rintro after ⟨caller, msg, child,
    ⟨s1, s2, m1, -, m2, m3, mt, mca, mc, -, md, m5, -, m6, m7, -, -⟩, hcallee, hchild, hat⟩
  simp only [routeCost, Nat.add_zero, routeState, routeSub, routeAddr,
    routeCode] at s1 s2 m1 mca mc hat
  exact ⟨caller, msg, child, hcallee, hchild, s1, s2, m1, m2, m3, mt, mca, mc, md, m5, m6, m7, hat⟩

/-- CALL with no value, to the address `to`, with a range of input and a range of output. -/
theorem callWith
    -- The fork is Berlin or later, so the access of EIP-2929 is priced.
    (hfork : .berlin ≤ fork)
    -- `callee` is the assumption on the frame that ends the message.
    {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    -- Take the gas asked for, the address, the two ranges and the rest of the stack.
    {asked to inputStart inputSize outputStart outputSize : U256} {rest : List U256}
    -- `access` is the kind of the access to `to`, and `calleeCode` is the code of the callee.
    {access : AccessKind} {calleeCode : ByteArray}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at the program counter is CALL.
    (hbyte : code[pc] = 0xf1)
    -- The callee runs the code of `to`, which the state holds.
    (hcode : state.getCode (state.getAccount (toAddressMasked to)).codeHash = .ok calleeCode)
    -- From Pectra, that code is no delegation of EIP-7702.
    (hdel : .pectra ≤ fork → delegatedAddress fork calleeCode = none)
    -- The depth of the frame must leave room for one more frame.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The access is cold exactly when `to` is not yet an accessed address.
    (haccess : AccessKind.of (toAddressMasked to) substate.accessedAddresses = access)
    -- The gas covers the access and the growth of memory for both ranges.
    (hgas : (callBaseCost fork access) +
      (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost ≤
        gas)
    -- A pure frame halts on a call to an address that is no allowed precompile, by EIP-8141.
    (hpure : message.txEnv.pure = false) :
    -- The rule holds under the assumption `callee` on the frame that ends the message.
    HoareUnder fork callee
      -- The stack holds the operands of the call, with 0 as the value.
      (At code message pc
        (asked :: to :: 0 :: inputStart :: inputSize :: outputStart :: outputSize :: rest)
        memory gas state substate returnData)
      -- There are a calling frame, a message and a frame that ends it, which meet the assumption.
      fun after => ∃ caller msg child, callee caller msg child ∧
        -- The callee leaves at most the gas of its message.
        child.gas ≤ msg.gas ∧
        -- The calling frame has recorded reads of `to` and of the current account.
        caller.state = (state.recordAccountRead (toAddressMasked to)).recordAccountRead
          message.currentTarget ∧
        -- Its substate adds `to` to the accessed addresses.
        caller.substate = { substate with
          accessedAddresses := substate.accessedAddresses.insert (toAddressMasked to) } ∧
        -- The message gets the gas asked for, at most all but one 64th of what is left, by EIP-150.
        msg.gas = (messageCallGas fork 0 asked.toNat gas
          (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost
          (callBaseCost fork access)).subCall ∧
        -- The sender of the message is the current account.
        msg.caller = message.currentTarget ∧
        -- The message runs on `to`.
        msg.currentTarget = toAddressMasked to ∧
        -- The target of the message is `to`.
        msg.target = some (toAddressMasked to) ∧
        -- The code address of the message is `to`.
        msg.codeAddress = some (toAddressMasked to) ∧
        -- The message runs the code `calleeCode`.
        msg.code = calleeCode ∧
        -- The message carries the bytes of the input range, in the grown memory, as its data.
        msg.calldata = memoryReadBytes (memoryExtend memory
          (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).expandBy)
          inputStart.toNat inputSize.toNat ∧
        -- The message carries no value.
        msg.value = 0 ∧
        -- The message is one level deeper than the frame.
        msg.depth = message.depth + 1 ∧
        -- The message is static when the frame is.
        msg.isStatic = message.isStatic ∧
        -- The caller pushes 1 when the callee ends with no error, and 0 otherwise.
        At code message (pc + 1) ((if child.error.isNone then 1 else 0) :: rest)
          -- Memory grows for both ranges.
          (memoryWrite (memoryExtend memory
            (extendMemory memory.size
              [(inputStart, inputSize), (outputStart, outputSize)]).expandBy)
            -- It writes as much of the start of the output as the output range holds.
            outputStart.toNat (child.output.extract 0 (min outputSize.toNat child.output.size)))
          -- The caller pays the call and memory, and gets back the gas that the callee leaves.
          (gas - ((messageCallGas fork 0 asked.toNat gas
            (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost
            (callBaseCost fork access)).cost +
            (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost) +
            child.gas)
          -- Its state and substate are those of the caller after it takes in the callee.
          (incorporateChild fork caller child).state (incorporateChild fork caller child).substate
          -- Its return data is the output of the callee.
          child.output after :=
  callKindWith (kind := .call) hfork hlt hbyte
    (ofByte_of_decode (op := .call) rfl (Fork.frontier_le _)) instruction_call
    messageInstruction_call hcode hdel hdepth haccess hgas
    (fun h => absurd (h.symm.trans hpure) Bool.noConfusion)

/-- CALL with no value, to `to`, along the route `route`, with ranges of input and output. -/
theorem callRoute
    -- The fork is Berlin or later, so the access of EIP-2929 is priced.
    (hfork : .berlin ≤ fork)
    -- `callee` is the assumption on the frame that ends the message.
    {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    -- Take the gas asked for, the address, the two ranges and the rest of the stack.
    {asked to inputStart inputSize outputStart outputSize : U256} {rest : List U256}
    -- Take the code of `to`, and the route from it to the code that runs.
    {calleeCode : ByteArray} {route : Route}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at the program counter is CALL.
    (hbyte : code[pc] = 0xf1)
    -- The state holds the code `calleeCode` for `to`.
    (hcode : state.getCode (state.getAccount (toAddressMasked to)).codeHash = .ok calleeCode)
    -- The route goes from it to the code that runs, through an EIP-7702 delegation if any.
    (hroute : Routes fork state calleeCode route)
    -- The depth of the frame must leave room for one more frame.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The gas covers the access to `to`, the price of the route, and the growth of memory.
    (hgas : callBaseCost fork (AccessKind.of (toAddressMasked to) substate.accessedAddresses) +
      routeCost fork (substate.accessedAddresses.insert (toAddressMasked to)) route +
      (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost ≤
        gas)
    -- From Hegotá, a call to a protocol verifier follows no delegation, by EIP-8141.
    (hverifier : route.isSome → isProtocolVerifier fork (toAddressMasked to) = false)
    -- A pure frame halts on a call to an address that is no allowed precompile, by EIP-8141.
    (hpure : message.txEnv.pure = false) :
    -- The rule holds under every runner whose frames that end messages meet `callee`.
    HoareOn fork callee
      -- The runner may fail on the message of this call, and then the run ends there.
      (CallSends .call message memory gas state substate asked to inputStart inputSize outputStart
        outputSize calleeCode route)
      -- The stack holds the operands of the call, with 0 as the value.
      (At code message pc
        (asked :: to :: 0 :: inputStart :: inputSize :: outputStart :: outputSize :: rest)
        memory gas state substate returnData)
      -- Otherwise there are a calling frame, a message and a frame that ends it, as follows.
      fun after => ∃ caller msg child,
        -- The caller and the message are those of CALL along the route, static when the frame is.
        CallSends .call message memory gas state substate asked to inputStart inputSize outputStart
          outputSize calleeCode route caller msg ∧
        -- The frame that ends the message meets the assumption.
        callee caller msg child ∧ child.gas ≤ msg.gas ∧
        -- The caller pushes 1 when the callee ends with no error, and 0 otherwise.
        At code message (pc + 1) ((if child.error.isNone then 1 else 0) :: rest)
          -- Memory grows for both ranges.
          (memoryWrite (memoryExtend memory
            (extendMemory memory.size
              [(inputStart, inputSize), (outputStart, outputSize)]).expandBy)
            -- It writes as much of the start of the output as the output range holds.
            outputStart.toNat (child.output.extract 0 (min outputSize.toNat child.output.size)))
          -- The caller pays the call, the route and memory, and gets back what the callee leaves.
          (gas - ((messageCallGas fork 0 asked.toNat gas
            (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost
            (callBaseCost fork (AccessKind.of (toAddressMasked to) substate.accessedAddresses) +
              routeCost fork (substate.accessedAddresses.insert (toAddressMasked to)) route)).cost +
            (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost) +
            child.gas)
          -- Its state and substate are those of the caller after it takes in the callee.
          (incorporateChild fork caller child).state (incorporateChild fork caller child).substate
          -- Its return data is the output of the callee.
          child.output after :=
  callKindRoute (kind := .call) hfork hlt hbyte
    (ofByte_of_decode (op := .call) rfl (Fork.frontier_le _)) instruction_call
    messageInstruction_call hcode hroute hdepth hgas hverifier
    (fun h => absurd (h.symm.trans hpure) Bool.noConfusion)

/-- CALL with no value and empty ranges of input and output, to the address `to`. -/
theorem call
    -- The fork is Berlin or later, so the access of EIP-2929 is priced.
    (hfork : .berlin ≤ fork)
    -- `callee` is the assumption on the frame that ends the message.
    {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    -- Take the gas asked for, the address, the starts of the ranges and the rest of the stack.
    {asked to inputStart outputStart : U256} {rest : List U256}
    -- `access` is the kind of the access to `to`, and `calleeCode` is the code of the callee.
    {access : AccessKind} {calleeCode : ByteArray}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at the program counter is CALL.
    (hbyte : code[pc] = 0xf1)
    -- The callee runs the code of `to`, which the state holds.
    (hcode : state.getCode (state.getAccount (toAddressMasked to)).codeHash = .ok calleeCode)
    -- From Pectra, that code is no delegation of EIP-7702.
    (hdel : .pectra ≤ fork → delegatedAddress fork calleeCode = none)
    -- The depth of the frame must leave room for one more frame.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The access is cold exactly when `to` is not yet an accessed address.
    (haccess : AccessKind.of (toAddressMasked to) substate.accessedAddresses = access)
    -- The gas covers the access.
    (hgas : (callBaseCost fork access) ≤ gas)
    -- A pure frame halts on a call to an address that is no allowed precompile, by EIP-8141.
    (hpure : message.txEnv.pure = false) :
    -- The rule holds under the assumption `callee` on the frame that ends the message.
    HoareUnder fork callee
      -- The stack holds the operands of the call, with 0 as the value and as both sizes.
      (At code message pc (asked :: to :: 0 :: inputStart :: 0 :: outputStart :: 0 :: rest)
        memory gas state substate returnData)
      -- There are a calling frame, a message and a frame that ends it, which meet the assumption.
      fun after => ∃ caller msg child, callee caller msg child ∧
        -- The callee leaves at most the gas of its message.
        child.gas ≤ msg.gas ∧
        -- The calling frame has recorded reads of `to` and of the current account.
        caller.state = (state.recordAccountRead (toAddressMasked to)).recordAccountRead
          message.currentTarget ∧
        -- Its substate adds `to` to the accessed addresses.
        caller.substate = { substate with
          accessedAddresses := substate.accessedAddresses.insert (toAddressMasked to) } ∧
        -- The message gets the gas asked for, at most all but one 64th of what is left, by EIP-150.
        msg.gas = (messageCallGas fork 0 asked.toNat gas 0 (callBaseCost fork access)).subCall ∧
        -- The sender of the message is the current account.
        msg.caller = message.currentTarget ∧
        -- The message runs on `to`.
        msg.currentTarget = toAddressMasked to ∧
        -- The target of the message is `to`.
        msg.target = some (toAddressMasked to) ∧
        -- The code address of the message is `to`.
        msg.codeAddress = some (toAddressMasked to) ∧
        -- The message runs the code `calleeCode`.
        msg.code = calleeCode ∧
        -- With empty ranges, the message has no data.
        msg.calldata = .empty ∧
        -- The message carries no value.
        msg.value = 0 ∧
        -- The message is one level deeper than the frame.
        msg.depth = message.depth + 1 ∧
        -- The message is static when the frame is.
        msg.isStatic = message.isStatic ∧
        -- The caller pushes 1 when the callee ends with no error, and 0 otherwise.
        At code message (pc + 1) ((if child.error.isNone then 1 else 0) :: rest)
          -- With empty ranges, memory does not grow.
          memory
          -- The caller pays the call, and gets back the gas that the callee leaves.
          (gas - (messageCallGas fork 0 asked.toNat gas 0 (callBaseCost fork access)).cost +
            child.gas)
          -- Its state and substate are those of the caller after it takes in the callee.
          (incorporateChild fork caller child).state (incorporateChild fork caller child).substate
          -- Its return data is the output of the callee.
          child.output after := by
  have hext : extendMemory memory.size [(inputStart, 0), (outputStart, 0)] = ⟨0, 0⟩ := by
    simp [extendMemory]
  have h := callWith (callee := callee) (asked := asked) (inputSize := 0) (outputSize := 0)
    (rest := rest) (returnData := returnData) hfork hlt hbyte hcode hdel hdepth haccess
    (by rw [hext]; exact hgas) hpure
  rw [hext] at h
  refine h.consequence (fun _ hp => hp) ?_
  rintro evm ⟨caller, msg, child, hc, hle, hst, hss, hmg, rest'⟩
  refine ⟨caller, msg, child, hc, hle, hst, hss, by simpa using hmg, ?_⟩
  obtain ⟨m1, m2, m3, m4, m5, md, m6, m7, m8, hat⟩ := rest'
  refine ⟨m1, m2, m3, m4, m5, by simpa [memoryExtend_zero, memoryReadBytes] using md, m6, m7, m8,
    ?_⟩
  simpa [memoryExtend_zero, memoryWrite] using hat

/-- STATICCALL is no instruction of the frame alone: it sends a message. -/
theorem instruction_staticcall : instruction (Meter := Nat) fork .staticcall = none := by
  simp [instruction, stackOnlyStep, controlFlowStep, memoryDataStep, returnOpStep,
    environmentStep, accountStep, storageStep, transientStorageStep, logOpStep,
    selfdestructOpStep, frameStep, setselfdelegateOpStep, HOrElse.hOrElse, OrElse.orElse,
    Option.orElse]

/-- From Byzantium, STATICCALL runs the step of a static call. -/
theorem messageInstruction_staticcall (hfork : .byzantium ≤ fork) :
    messageInstruction (Meter := Nat) fork .staticcall = some (callStep .staticcall) := by
  simp [messageInstruction, callInstruction, callInstructionFor,
    HOrElse.hOrElse, OrElse.orElse, Option.orElse, hfork]

/-- From Berlin, STATICCALL to `to`, with ranges of input and output. -/
theorem staticcallWith
    -- The fork is Berlin or later, so the access of EIP-2929 is priced.
    (hfork : .berlin ≤ fork)
    -- `callee` is the assumption on the frame that ends the message.
    {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    -- Take the gas asked for, the address, the two ranges and the rest of the stack.
    {asked to inputStart inputSize outputStart outputSize : U256} {rest : List U256}
    -- `access` is the kind of the access to `to`, and `calleeCode` is the code of the callee.
    {access : AccessKind} {calleeCode : ByteArray}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at the program counter is STATICCALL.
    (hbyte : code[pc] = 0xfa)
    -- The callee runs the code of `to`, which the state holds.
    (hcode : state.getCode (state.getAccount (toAddressMasked to)).codeHash = .ok calleeCode)
    -- From Pectra, that code is no delegation of EIP-7702.
    (hdel : .pectra ≤ fork → delegatedAddress fork calleeCode = none)
    -- The depth of the frame must leave room for one more frame.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The access is cold exactly when `to` is not yet an accessed address.
    (haccess : AccessKind.of (toAddressMasked to) substate.accessedAddresses = access)
    -- The gas covers the access and the growth of memory for both ranges.
    (hgas : (callBaseCost fork access) +
      (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost ≤
        gas)
    -- A pure frame calls only an allowed precompile, by EIP-8141, or the step halts.
    (hpure : message.txEnv.pure = true → pureCallee fork (toAddressMasked to) = true) :
    -- The rule holds under the assumption `callee` on the frame that ends the message.
    HoareUnder fork callee
      -- The stack holds the operands of the call, with no value.
      (At code message pc
        (asked :: to :: inputStart :: inputSize :: outputStart :: outputSize :: rest)
        memory gas state substate returnData)
      -- There are a calling frame, a message and a frame that ends it, which meet the assumption.
      fun after => ∃ caller msg child, callee caller msg child ∧
        -- The callee leaves at most the gas of its message.
        child.gas ≤ msg.gas ∧
        -- The calling frame has recorded reads of `to` and of the current account.
        caller.state = (state.recordAccountRead (toAddressMasked to)).recordAccountRead
          message.currentTarget ∧
        -- Its substate adds `to` to the accessed addresses.
        caller.substate = { substate with
          accessedAddresses := substate.accessedAddresses.insert (toAddressMasked to) } ∧
        -- The message gets the gas asked for, at most all but one 64th of what is left, by EIP-150.
        msg.gas = (messageCallGas fork 0 asked.toNat gas
          (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost
          (callBaseCost fork access)).subCall ∧
        -- The sender of the message is the current account.
        msg.caller = message.currentTarget ∧
        -- The message runs on `to`.
        msg.currentTarget = toAddressMasked to ∧
        -- The target of the message is `to`.
        msg.target = some (toAddressMasked to) ∧
        -- The code address of the message is `to`.
        msg.codeAddress = some (toAddressMasked to) ∧
        -- The message runs the code `calleeCode`.
        msg.code = calleeCode ∧
        -- The message carries the bytes of the input range, in the grown memory, as its data.
        msg.calldata = memoryReadBytes (memoryExtend memory
          (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).expandBy)
          inputStart.toNat inputSize.toNat ∧
        -- The message carries no value.
        msg.value = 0 ∧
        -- The message is one level deeper than the frame.
        msg.depth = message.depth + 1 ∧
        -- The message is static.
        msg.isStatic = true ∧
        -- The caller pushes 1 when the callee ends with no error, and 0 otherwise.
        At code message (pc + 1) ((if child.error.isNone then 1 else 0) :: rest)
          -- Memory grows for both ranges.
          (memoryWrite (memoryExtend memory
            (extendMemory memory.size
              [(inputStart, inputSize), (outputStart, outputSize)]).expandBy)
            -- It writes as much of the start of the output as the output range holds.
            outputStart.toNat (child.output.extract 0 (min outputSize.toNat child.output.size)))
          -- The caller pays the call and memory, and gets back the gas that the callee leaves.
          (gas - ((messageCallGas fork 0 asked.toNat gas
            (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost
            (callBaseCost fork access)).cost +
            (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost) +
            child.gas)
          -- Its state and substate are those of the caller after it takes in the callee.
          (incorporateChild fork caller child).state (incorporateChild fork caller child).substate
          -- Its return data is the output of the callee.
          child.output after :=
  callKindWith (kind := .staticcall) hfork hlt hbyte
    (ofByte_of_decode rfl (Nat.le_trans (by decide) hfork)) instruction_staticcall
    (messageInstruction_staticcall (Nat.le_trans (by decide) hfork)) hcode hdel hdepth haccess hgas
    fun h => ⟨rfl, hpure h⟩

/-- From Berlin, STATICCALL with empty ranges of input and output, to `to`. -/
theorem staticcall
    -- The fork is Berlin or later, so the access of EIP-2929 is priced.
    (hfork : .berlin ≤ fork)
    -- `callee` is the assumption on the frame that ends the message.
    {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    -- Take the gas asked for, the address, the starts of the ranges and the rest of the stack.
    {asked to inputStart outputStart : U256} {rest : List U256}
    -- `access` is the kind of the access to `to`, and `calleeCode` is the code of the callee.
    {access : AccessKind} {calleeCode : ByteArray}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at the program counter is STATICCALL.
    (hbyte : code[pc] = 0xfa)
    -- The callee runs the code of `to`, which the state holds.
    (hcode : state.getCode (state.getAccount (toAddressMasked to)).codeHash = .ok calleeCode)
    -- From Pectra, that code is no delegation of EIP-7702.
    (hdel : .pectra ≤ fork → delegatedAddress fork calleeCode = none)
    -- The depth of the frame must leave room for one more frame.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The access is cold exactly when `to` is not yet an accessed address.
    (haccess : AccessKind.of (toAddressMasked to) substate.accessedAddresses = access)
    -- The gas covers the access.
    (hgas : (callBaseCost fork access) ≤ gas)
    -- A pure frame calls only an allowed precompile, by EIP-8141, or the step halts.
    (hpure : message.txEnv.pure = true → pureCallee fork (toAddressMasked to) = true) :
    -- The rule holds under the assumption `callee` on the frame that ends the message.
    HoareUnder fork callee
      -- The stack holds the operands of the call, with 0 as both sizes.
      (At code message pc (asked :: to :: inputStart :: 0 :: outputStart :: 0 :: rest)
        memory gas state substate returnData)
      -- There are a calling frame, a message and a frame that ends it, which meet the assumption.
      fun after => ∃ caller msg child, callee caller msg child ∧
        -- The callee leaves at most the gas of its message.
        child.gas ≤ msg.gas ∧
        -- The calling frame has recorded reads of `to` and of the current account.
        caller.state = (state.recordAccountRead (toAddressMasked to)).recordAccountRead
          message.currentTarget ∧
        -- Its substate adds `to` to the accessed addresses.
        caller.substate = { substate with
          accessedAddresses := substate.accessedAddresses.insert (toAddressMasked to) } ∧
        -- The message gets the gas asked for, at most all but one 64th of what is left, by EIP-150.
        msg.gas = (messageCallGas fork 0 asked.toNat gas 0 (callBaseCost fork access)).subCall ∧
        -- The sender of the message is the current account.
        msg.caller = message.currentTarget ∧
        -- The message runs on `to`.
        msg.currentTarget = toAddressMasked to ∧
        -- The target of the message is `to`.
        msg.target = some (toAddressMasked to) ∧
        -- The code address of the message is `to`.
        msg.codeAddress = some (toAddressMasked to) ∧
        -- The message runs the code `calleeCode`.
        msg.code = calleeCode ∧
        -- With empty ranges, the message has no data.
        msg.calldata = .empty ∧
        -- The message carries no value.
        msg.value = 0 ∧
        -- The message is one level deeper than the frame.
        msg.depth = message.depth + 1 ∧
        -- The message is static.
        msg.isStatic = true ∧
        -- The caller pushes 1 when the callee ends with no error, and 0 otherwise.
        At code message (pc + 1) ((if child.error.isNone then 1 else 0) :: rest)
          -- With empty ranges, memory does not grow.
          memory
          -- The caller pays the call, and gets back the gas that the callee leaves.
          (gas - (messageCallGas fork 0 asked.toNat gas 0 (callBaseCost fork access)).cost +
            child.gas)
          -- Its state and substate are those of the caller after it takes in the callee.
          (incorporateChild fork caller child).state (incorporateChild fork caller child).substate
          -- Its return data is the output of the callee.
          child.output after := by
  have hext : extendMemory memory.size [(inputStart, 0), (outputStart, 0)] = ⟨0, 0⟩ := by
    simp [extendMemory]
  have h := staticcallWith (callee := callee) (asked := asked) (inputSize := 0) (outputSize := 0)
    (rest := rest) (returnData := returnData) hfork hlt hbyte hcode hdel hdepth haccess
    (by rw [hext]; exact hgas) hpure
  rw [hext] at h
  refine h.consequence (fun _ hp => hp) ?_
  rintro evm ⟨caller, msg, child, hc, hle, hst, hss, hmg, rest'⟩
  refine ⟨caller, msg, child, hc, hle, hst, hss, by simpa using hmg, ?_⟩
  obtain ⟨m1, m2, m3, m4, m5, md, m6, m7, m8, hat⟩ := rest'
  refine ⟨m1, m2, m3, m4, m5, by simpa [memoryExtend_zero, memoryReadBytes] using md, m6, m7, m8,
    ?_⟩
  simpa [memoryExtend_zero, memoryWrite] using hat

/-- DELEGATECALL is no instruction of the frame alone: it sends a message. -/
theorem instruction_delegatecall : instruction (Meter := Nat) fork .delegatecall = none := by
  simp [instruction, stackOnlyStep, controlFlowStep, memoryDataStep, returnOpStep,
    environmentStep, accountStep, storageStep, transientStorageStep, logOpStep,
    selfdestructOpStep, frameStep, setselfdelegateOpStep, HOrElse.hOrElse, OrElse.orElse,
    Option.orElse]

/-- From Homestead, DELEGATECALL runs the step of a delegate call. -/
theorem messageInstruction_delegatecall (hfork : .homestead ≤ fork) :
    messageInstruction (Meter := Nat) fork .delegatecall = some (callStep .delegatecall) := by
  simp [messageInstruction, callInstruction, callInstructionFor,
    HOrElse.hOrElse, OrElse.orElse, Option.orElse, hfork]

/-- From Berlin, DELEGATECALL to `to`, with ranges of input and output. -/
theorem delegatecallWith
    -- The fork is Berlin or later, so the access of EIP-2929 is priced.
    (hfork : .berlin ≤ fork)
    -- `callee` is the assumption on the frame that ends the message.
    {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    -- Take the gas asked for, the address, the two ranges and the rest of the stack.
    {asked to inputStart inputSize outputStart outputSize : U256} {rest : List U256}
    -- `access` is the kind of the access to `to`, and `calleeCode` is the code of the callee.
    {access : AccessKind} {calleeCode : ByteArray}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at the program counter is DELEGATECALL.
    (hbyte : code[pc] = 0xf4)
    -- The callee runs the code of `to`, which the state holds.
    (hcode : state.getCode (state.getAccount (toAddressMasked to)).codeHash = .ok calleeCode)
    -- From Pectra, that code is no delegation of EIP-7702.
    (hdel : .pectra ≤ fork → delegatedAddress fork calleeCode = none)
    -- The depth of the frame must leave room for one more frame.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The access is cold exactly when `to` is not yet an accessed address.
    (haccess : AccessKind.of (toAddressMasked to) substate.accessedAddresses = access)
    -- The gas covers the access and the growth of memory for both ranges.
    (hgas : (callBaseCost fork access) +
      (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost ≤
        gas)
    -- A pure frame halts on a call to an address that is no allowed precompile, by EIP-8141.
    (hpure : message.txEnv.pure = false) :
    -- The rule holds under the assumption `callee` on the frame that ends the message.
    HoareUnder fork callee
      -- The stack holds the operands of the call, with no value.
      (At code message pc
        (asked :: to :: inputStart :: inputSize :: outputStart :: outputSize :: rest)
        memory gas state substate returnData)
      -- There are a calling frame, a message and a frame that ends it, which meet the assumption.
      fun after => ∃ caller msg child, callee caller msg child ∧
        -- The callee leaves at most the gas of its message.
        child.gas ≤ msg.gas ∧
        -- The calling frame has recorded reads of `to` and of the current account.
        caller.state = (state.recordAccountRead (toAddressMasked to)).recordAccountRead
          message.currentTarget ∧
        -- Its substate adds `to` to the accessed addresses.
        caller.substate = { substate with
          accessedAddresses := substate.accessedAddresses.insert (toAddressMasked to) } ∧
        -- The message gets the gas asked for, at most all but one 64th of what is left, by EIP-150.
        msg.gas = (messageCallGas fork 0 asked.toNat gas
          (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost
          (callBaseCost fork access)).subCall ∧
        -- The message keeps the sender of the current message.
        msg.caller = message.caller ∧
        -- The message runs on the current account.
        msg.currentTarget = message.currentTarget ∧
        -- The target of the message is the current account.
        msg.target = some message.currentTarget ∧
        -- The code address of the message is `to`.
        msg.codeAddress = some (toAddressMasked to) ∧
        -- The message runs the code `calleeCode`.
        msg.code = calleeCode ∧
        -- The message carries the bytes of the input range, in the grown memory, as its data.
        msg.calldata = memoryReadBytes (memoryExtend memory
          (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).expandBy)
          inputStart.toNat inputSize.toNat ∧
        -- The message keeps the value of the current message.
        msg.value = message.value ∧
        -- The message is one level deeper than the frame.
        msg.depth = message.depth + 1 ∧
        -- The message is static when the frame is.
        msg.isStatic = message.isStatic ∧
        -- The caller pushes 1 when the callee ends with no error, and 0 otherwise.
        At code message (pc + 1) ((if child.error.isNone then 1 else 0) :: rest)
          -- Memory grows for both ranges.
          (memoryWrite (memoryExtend memory
            (extendMemory memory.size
              [(inputStart, inputSize), (outputStart, outputSize)]).expandBy)
            -- It writes as much of the start of the output as the output range holds.
            outputStart.toNat (child.output.extract 0 (min outputSize.toNat child.output.size)))
          -- The caller pays the call and memory, and gets back the gas that the callee leaves.
          (gas - ((messageCallGas fork 0 asked.toNat gas
            (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost
            (callBaseCost fork access)).cost +
            (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost) +
            child.gas)
          -- Its state and substate are those of the caller after it takes in the callee.
          (incorporateChild fork caller child).state (incorporateChild fork caller child).substate
          -- Its return data is the output of the callee.
          child.output after :=
  callKindWith (kind := .delegatecall) hfork hlt hbyte
    (ofByte_of_decode rfl (Nat.le_trans (by decide) hfork)) instruction_delegatecall
    (messageInstruction_delegatecall (Nat.le_trans (by decide) hfork)) hcode hdel hdepth haccess
    hgas (fun h => absurd (h.symm.trans hpure) Bool.noConfusion)

/-- CALLCODE is no instruction of the frame alone: it sends a message. -/
theorem instruction_callcode : instruction (Meter := Nat) fork .callcode = none := by
  simp [instruction, stackOnlyStep, controlFlowStep, memoryDataStep, returnOpStep,
    environmentStep, accountStep, storageStep, transientStorageStep, logOpStep,
    selfdestructOpStep, frameStep, setselfdelegateOpStep, HOrElse.hOrElse, OrElse.orElse,
    Option.orElse]

/-- CALLCODE runs the step of a call of code. -/
theorem messageInstruction_callcode :
    messageInstruction (Meter := Nat) fork .callcode = some (callStep .callcode) := by
  simp [messageInstruction, callInstruction, callInstructionFor,
    HOrElse.hOrElse, OrElse.orElse, Option.orElse]

/-- From Berlin, CALLCODE with no value to `to`, with two ranges. -/
theorem callcodeWith
    -- The fork is Berlin or later, so the access of EIP-2929 is priced.
    (hfork : .berlin ≤ fork)
    -- `callee` is the assumption on the frame that ends the message.
    {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    -- Take the gas asked for, the address, the two ranges and the rest of the stack.
    {asked to inputStart inputSize outputStart outputSize : U256} {rest : List U256}
    -- `access` is the kind of the access to `to`, and `calleeCode` is the code of the callee.
    {access : AccessKind} {calleeCode : ByteArray}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at the program counter is CALLCODE.
    (hbyte : code[pc] = 0xf2)
    -- The callee runs the code of `to`, which the state holds.
    (hcode : state.getCode (state.getAccount (toAddressMasked to)).codeHash = .ok calleeCode)
    -- From Pectra, that code is no delegation of EIP-7702.
    (hdel : .pectra ≤ fork → delegatedAddress fork calleeCode = none)
    -- The depth of the frame must leave room for one more frame.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The access is cold exactly when `to` is not yet an accessed address.
    (haccess : AccessKind.of (toAddressMasked to) substate.accessedAddresses = access)
    -- The gas covers the access and the growth of memory for both ranges.
    (hgas : (callBaseCost fork access) +
      (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost ≤
        gas)
    -- A pure frame halts on a call to an address that is no allowed precompile, by EIP-8141.
    (hpure : message.txEnv.pure = false) :
    -- The rule holds under the assumption `callee` on the frame that ends the message.
    HoareUnder fork callee
      -- The stack holds the operands of the call, with 0 as the value.
      (At code message pc
        (asked :: to :: 0 :: inputStart :: inputSize :: outputStart :: outputSize :: rest)
        memory gas state substate returnData)
      -- There are a calling frame, a message and a frame that ends it, which meet the assumption.
      fun after => ∃ caller msg child, callee caller msg child ∧
        -- The callee leaves at most the gas of its message.
        child.gas ≤ msg.gas ∧
        -- The calling frame has recorded reads of `to` and of the current account.
        caller.state = (state.recordAccountRead (toAddressMasked to)).recordAccountRead
          message.currentTarget ∧
        -- Its substate adds `to` to the accessed addresses.
        caller.substate = { substate with
          accessedAddresses := substate.accessedAddresses.insert (toAddressMasked to) } ∧
        -- The message gets the gas asked for, at most all but one 64th of what is left, by EIP-150.
        msg.gas = (messageCallGas fork 0 asked.toNat gas
          (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost
          (callBaseCost fork access)).subCall ∧
        -- The sender of the message is the current account.
        msg.caller = message.currentTarget ∧
        -- The message runs on the current account.
        msg.currentTarget = message.currentTarget ∧
        -- The target of the message is the current account.
        msg.target = some message.currentTarget ∧
        -- The code address of the message is `to`.
        msg.codeAddress = some (toAddressMasked to) ∧
        -- The message runs the code `calleeCode`.
        msg.code = calleeCode ∧
        -- The message carries the bytes of the input range, in the grown memory, as its data.
        msg.calldata = memoryReadBytes (memoryExtend memory
          (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).expandBy)
          inputStart.toNat inputSize.toNat ∧
        -- The message carries no value.
        msg.value = 0 ∧
        -- The message is one level deeper than the frame.
        msg.depth = message.depth + 1 ∧
        -- The message is static when the frame is.
        msg.isStatic = message.isStatic ∧
        -- The caller pushes 1 when the callee ends with no error, and 0 otherwise.
        At code message (pc + 1) ((if child.error.isNone then 1 else 0) :: rest)
          -- Memory grows for both ranges.
          (memoryWrite (memoryExtend memory
            (extendMemory memory.size
              [(inputStart, inputSize), (outputStart, outputSize)]).expandBy)
            -- It writes as much of the start of the output as the output range holds.
            outputStart.toNat (child.output.extract 0 (min outputSize.toNat child.output.size)))
          -- The caller pays the call and memory, and gets back the gas that the callee leaves.
          (gas - ((messageCallGas fork 0 asked.toNat gas
            (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost
            (callBaseCost fork access)).cost +
            (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost) +
            child.gas)
          -- Its state and substate are those of the caller after it takes in the callee.
          (incorporateChild fork caller child).state (incorporateChild fork caller child).substate
          -- Its return data is the output of the callee.
          child.output after :=
  callKindWith (kind := .callcode) hfork hlt hbyte
    (ofByte_of_decode (op := .callcode) rfl (Fork.frontier_le _)) instruction_callcode
    messageInstruction_callcode hcode hdel hdepth haccess hgas
    (fun h => absurd (h.symm.trans hpure) Bool.noConfusion)

/-- From Berlin, CALLCODE with any value `v`, 0 included, to `to` along a route. -/
theorem callcodeValueRoute
    -- The fork is Berlin or later, so the access of EIP-2929 is priced.
    (hfork : .berlin ≤ fork)
    -- `callee` is the assumption on the frame that ends the message.
    {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    -- Take the gas asked for, the address, the value, the two ranges and the rest of the stack.
    {asked to v inputStart inputSize outputStart outputSize : U256} {rest : List U256}
    -- `access` is the kind of the access to `to`, and `calleeCode` is the code of the callee.
    {access : AccessKind} {calleeCode : ByteArray}
    -- `route` leads from that code to the code that runs, and `dc` is its price.
    {route : Route} {dc : Nat}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at the program counter is CALLCODE.
    (hbyte : code[pc] = 0xf2)
    -- The current account holds at least `v`, and the frame may be static.
    (hbal : v ≤ (state.getAccount message.currentTarget).balance)
    -- The state holds the code `calleeCode` for `to`.
    (hcode : state.getCode (state.getAccount (toAddressMasked to)).codeHash = .ok calleeCode)
    -- The route goes from it to the code that runs, through an EIP-7702 delegation if any.
    (hroute : Routes fork state calleeCode route)
    -- The depth of the frame must leave room for one more frame.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The access is cold exactly when `to` is not yet an accessed address.
    (haccess : AccessKind.of (toAddressMasked to) substate.accessedAddresses = access)
    -- The route costs `dc` once `to` is accessed: 0, or the access to the delegate.
    (hdc : routeCost fork (substate.accessedAddresses.insert (toAddressMasked to)) route = dc)
    -- The gas covers the access, the route, the price of the value and memory, but no new account.
    (hgas : (callBaseCost fork access + dc + callValueCost fork v) +
      (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost ≤
        gas)
    -- From Hegotá, a call to a protocol verifier follows no delegation, by EIP-8141.
    (hverifier : route.isSome → isProtocolVerifier fork (toAddressMasked to) = false)
    -- A pure frame halts on a call to an address that is no allowed precompile, by EIP-8141.
    (hpure : message.txEnv.pure = false) :
    -- The rule holds under the assumption `callee` on the frame that ends the message.
    HoareUnder fork callee
      -- The stack holds the operands of the call, with `v` as the value.
      (At code message pc
        (asked :: to :: v :: inputStart :: inputSize :: outputStart :: outputSize :: rest)
        memory gas state substate returnData)
      -- There are a calling frame, a message and a frame that ends it, which meet the assumption.
      fun after => ∃ caller msg child, callee caller msg child ∧
        -- The callee leaves at most the gas of its message.
        child.gas ≤ msg.gas ∧
        -- The calling frame has recorded reads of `to`, of any delegate and of the current account.
        caller.state =
          (routeState (state.recordAccountRead (toAddressMasked to)) route).recordAccountRead
            message.currentTarget ∧
        -- Its substate adds `to` and any delegate to the accessed addresses.
        caller.substate = routeSub { substate with
          accessedAddresses := substate.accessedAddresses.insert (toAddressMasked to) } route ∧
        -- The message gets the gas that EIP-150 allows, and the stipend of 2300 when `v` is not 0.
        msg.gas = (messageCallGas fork v asked.toNat gas
            (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost
            (callBaseCost fork access + dc + callValueCost fork v)).subCall ∧
        -- The sender of the message is the current account.
        msg.caller = message.currentTarget ∧
        -- The message runs on the current account.
        msg.currentTarget = message.currentTarget ∧
        -- The target of the message is the current account.
        msg.target = some message.currentTarget ∧
        -- The code address of the message is that of the route: `to`, or its delegate.
        msg.codeAddress = some (routeAddr (toAddressMasked to) route) ∧
        -- The message runs the code of the route.
        msg.code = routeCode calleeCode route ∧
        -- The message carries the bytes of the input range, in the grown memory, as its data.
        msg.calldata = memoryReadBytes (memoryExtend memory
          (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).expandBy)
          inputStart.toNat inputSize.toNat ∧
        -- It carries the value `v`.
        msg.value = v ∧
        -- The value moves, from the current account to itself.
        msg.shouldTransferValue = true ∧
        -- The message is one level deeper than the frame.
        msg.depth = message.depth + 1 ∧
        -- The message is static when the frame is.
        msg.isStatic = message.isStatic ∧
        -- It runs no precompile when the route goes through a delegate.
        msg.disablePrecompiles = route.isSome ∧
        -- The message is a CALLCODE.
        msg.isCallCode = true ∧
        -- The message keeps the transaction of the current message.
        msg.txEnv = message.txEnv ∧
        -- The caller pushes 1 when the callee ends with no error, and 0 otherwise.
        At code message (pc + 1) ((if child.error.isNone then 1 else 0) :: rest)
          -- Memory grows for both ranges.
          (memoryWrite (memoryExtend memory
            (extendMemory memory.size
              [(inputStart, inputSize), (outputStart, outputSize)]).expandBy)
            -- It writes as much of the start of the output as the output range holds.
            outputStart.toNat (child.output.extract 0 (min outputSize.toNat child.output.size)))
          -- The caller pays the call and memory, and gets back the gas that the callee leaves.
          (gas - ((messageCallGas fork v asked.toNat gas
            (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost
            (callBaseCost fork access + dc + callValueCost fork v)).cost +
            (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost) +
            child.gas)
          -- Its state and substate are those of the caller after it takes in the callee.
          (incorporateChild fork caller child).state (incorporateChild fork caller child).substate
          -- Its return data is the output of the callee.
          child.output after := by
  apply HoareUnder.of_child
  rintro evm ⟨hc, hj, hm, hpc, hst, hmem, hg, hrun, herr, hout, hs, hss, -⟩
  subst hm hg hs hss haccess hdc hmem
  obtain ⟨stack, hstack, hstep⟩ :=
    callStep_callcode_value_of_routes hfork hst hbal hcode hroute hdepth hgas
      hverifier (fun h => absurd (h.symm.trans hpure) Bool.noConfusion)
  rw [step_of_messageInstruction (by rw [hc, hpc]; exact hlt)
    (by
      simp only [hc, hpc, hbyte]
      exact ofByte_of_decode (op := .callcode) rfl (Fork.frontier_le _))
    instruction_callcode messageInstruction_callcode (by simp [hpure]), hstep]
  refine ⟨hrun, _, _, _, rfl, fun child hchild hcallee => ?_⟩
  refine .inl ((resumeCall_eq (child := child) (o := outputStart) (osz := outputSize) ?_).elim
    fun after ⟨hres, a1, a2, a3, a4, a5, a6, a7, a8, a9, ao, a10, a11, a12⟩ =>
      ⟨after, hres, _, _, child, hcallee, hchild, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, a1.trans hc, a2.trans hj, a3,
        a4.trans (by rw [pc_callerFrame, hpc]), a5.trans (by rw [stack_callerFrame, hstack]), a6,
        a7.trans (by rfl), a8.trans hrun, a9.trans herr, ao.trans hout, a10, a11, a12⟩)
  show stack.val.length < STACK_LIMIT
  have := evm.stack.property
  rw [hst] at this
  rw [hstack]
  simp at this
  omega

/-- From Berlin, CALLCODE with any value `v`, 0 included, to `to`, with two ranges. -/
theorem callcodeValue
    -- The fork is Berlin or later, so the access of EIP-2929 is priced.
    (hfork : .berlin ≤ fork)
    -- `callee` is the assumption on the frame that ends the message.
    {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    -- Take the gas asked for, the address, the value, the two ranges and the rest of the stack.
    {asked to v inputStart inputSize outputStart outputSize : U256} {rest : List U256}
    -- `access` is the kind of the access to `to`, and `calleeCode` is the code of the callee.
    {access : AccessKind} {calleeCode : ByteArray}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at the program counter is CALLCODE.
    (hbyte : code[pc] = 0xf2)
    -- The current account holds at least `v`, and the frame may be static.
    (hbal : v ≤ (state.getAccount message.currentTarget).balance)
    -- The callee runs the code of `to`, which the state holds.
    (hcode : state.getCode (state.getAccount (toAddressMasked to)).codeHash = .ok calleeCode)
    -- From Pectra, that code is no delegation of EIP-7702.
    (hdel : .pectra ≤ fork → delegatedAddress fork calleeCode = none)
    -- The depth of the frame must leave room for one more frame.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The access is cold exactly when `to` is not yet an accessed address.
    (haccess : AccessKind.of (toAddressMasked to) substate.accessedAddresses = access)
    -- The gas covers the access, the price of the value and memory, but no new account.
    (hgas : (callBaseCost fork access + callValueCost fork v) +
      (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost ≤
        gas)
    -- A pure frame halts on a call to an address that is no allowed precompile, by EIP-8141.
    (hpure : message.txEnv.pure = false) :
    -- The rule holds under the assumption `callee` on the frame that ends the message.
    HoareUnder fork callee
      -- The stack holds the operands of the call, with `v` as the value.
      (At code message pc
        (asked :: to :: v :: inputStart :: inputSize :: outputStart :: outputSize :: rest)
        memory gas state substate returnData)
      -- There are a calling frame, a message and a frame that ends it, which meet the assumption.
      fun after => ∃ caller msg child, callee caller msg child ∧
        -- The callee leaves at most the gas of its message.
        child.gas ≤ msg.gas ∧
        -- The calling frame has recorded reads of `to` and of the current account.
        caller.state = (state.recordAccountRead (toAddressMasked to)).recordAccountRead
          message.currentTarget ∧
        -- Its substate adds `to` to the accessed addresses.
        caller.substate = { substate with
          accessedAddresses := substate.accessedAddresses.insert (toAddressMasked to) } ∧
        -- The message gets the gas that EIP-150 allows, and the stipend of 2300 when `v` is not 0.
        msg.gas = (messageCallGas fork v asked.toNat gas
            (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost
            (callBaseCost fork access + callValueCost fork v)).subCall ∧
        -- The sender of the message is the current account.
        msg.caller = message.currentTarget ∧
        -- The message runs the code of `to` on the current account.
        msg.currentTarget = message.currentTarget ∧
        -- The target of the message is the current account.
        msg.target = some message.currentTarget ∧
        -- The code address of the message is `to`.
        msg.codeAddress = some (toAddressMasked to) ∧
        -- The message runs the code `calleeCode`.
        msg.code = calleeCode ∧
        -- The message carries the bytes of the input range, in the grown memory, as its data.
        msg.calldata = memoryReadBytes (memoryExtend memory
          (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).expandBy)
          inputStart.toNat inputSize.toNat ∧
        -- It carries the value `v`.
        msg.value = v ∧
        -- The value moves, from the current account to itself.
        msg.shouldTransferValue = true ∧
        -- The message is one level deeper than the frame.
        msg.depth = message.depth + 1 ∧
        -- The message is static when the frame is.
        msg.isStatic = message.isStatic ∧
        -- The message may run a precompile.
        msg.disablePrecompiles = false ∧
        -- The message is a CALLCODE.
        msg.isCallCode = true ∧
        -- The message keeps the transaction of the current message.
        msg.txEnv = message.txEnv ∧
        -- The caller pushes 1 when the callee ends with no error, and 0 otherwise.
        At code message (pc + 1) ((if child.error.isNone then 1 else 0) :: rest)
          -- Memory grows for both ranges.
          (memoryWrite (memoryExtend memory
            (extendMemory memory.size
              [(inputStart, inputSize), (outputStart, outputSize)]).expandBy)
            -- It writes as much of the start of the output as the output range holds.
            outputStart.toNat (child.output.extract 0 (min outputSize.toNat child.output.size)))
          -- The caller pays the call and memory, and gets back the gas that the callee leaves.
          (gas - ((messageCallGas fork v asked.toNat gas
            (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost
            (callBaseCost fork access + callValueCost fork v)).cost +
            (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost) +
            child.gas)
          -- Its state and substate are those of the caller after it takes in the callee.
          (incorporateChild fork caller child).state (incorporateChild fork caller child).substate
          -- Its return data is the output of the callee.
          child.output after :=
  (callcodeValueRoute (route := none) hfork hlt hbyte hbal hcode hdel hdepth haccess rfl
    hgas (by simp) hpure).consequence (fun _ h => h) fun _ h => h

/-- From Berlin, CALL with a value `v`, which is not 0, to `to` along a route. -/
theorem callValueRoute
    -- The fork is Berlin or later, so the access of EIP-2929 is priced.
    (hfork : .berlin ≤ fork)
    -- `callee` is the assumption on the frame that ends the message.
    {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    -- Take the gas asked for, the address, the value, the two ranges and the rest of the stack.
    {asked to v inputStart inputSize outputStart outputSize : U256} {rest : List U256}
    -- `access` is the kind of the access to `to`, and `calleeCode` is the code of the callee.
    {access : AccessKind} {calleeCode : ByteArray}
    -- `route` leads from that code to the code that runs, and `dc` is its price.
    {route : Route} {dc : Nat}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at the program counter is CALL.
    (hbyte : code[pc] = 0xf1)
    -- The value is not 0.
    (hv : v ≠ 0)
    -- The frame is not static, so it may change the state.
    (hstatic : message.isStatic = false)
    -- The current account holds at least `v`.
    (hbal : v ≤ (state.getAccount message.currentTarget).balance)
    -- The state holds the code `calleeCode` for `to`.
    (hcode : state.getCode (state.getAccount (toAddressMasked to)).codeHash = .ok calleeCode)
    -- The route goes from it to the code that runs, through an EIP-7702 delegation if any.
    (hroute : Routes fork state calleeCode route)
    -- The depth of the frame must leave room for one more frame.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The access is cold exactly when `to` is not yet an accessed address.
    (haccess : AccessKind.of (toAddressMasked to) substate.accessedAddresses = access)
    -- The route costs `dc` once `to` is accessed: 0, or the access to the delegate.
    (hdc : routeCost fork (substate.accessedAddresses.insert (toAddressMasked to)) route = dc)
    -- The gas covers the access, the route, any new account, the price of the value and memory.
    (hgas : (callBaseCost fork access + dc +
            callNewAccountGas fork state (toAddressMasked to) v + callValueCost fork v) +
      (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost ≤
        gas)
    -- From Hegotá, a call to a protocol verifier follows no delegation, by EIP-8141.
    (hverifier : route.isSome → isProtocolVerifier fork (toAddressMasked to) = false)
    -- A pure frame halts on a call to an address that is no allowed precompile, by EIP-8141.
    (hpure : message.txEnv.pure = false) :
    -- The rule holds under the assumption `callee` on the frame that ends the message.
    HoareUnder fork callee
      -- The stack holds the operands of the call, with `v` as the value.
      (At code message pc
        (asked :: to :: v :: inputStart :: inputSize :: outputStart :: outputSize :: rest)
        memory gas state substate returnData)
      -- There are a calling frame, a message and a frame that ends it, which meet the assumption.
      fun after => ∃ caller msg child, callee caller msg child ∧
        -- The callee leaves at most the gas of its message.
        child.gas ≤ msg.gas ∧
        -- The calling frame has recorded reads of `to`, of any delegate and of the current account.
        caller.state =
          (routeState (state.recordAccountRead (toAddressMasked to)) route).recordAccountRead
            message.currentTarget ∧
        -- Its substate adds `to` and any delegate to the accessed addresses.
        caller.substate = routeSub { substate with
          accessedAddresses := substate.accessedAddresses.insert (toAddressMasked to) } route ∧
        -- The message gets the gas that EIP-150 allows, and the stipend of 2300.
        msg.gas = (messageCallGas fork v asked.toNat gas
            (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost
            (callBaseCost fork access + dc + callNewAccountGas fork state (toAddressMasked to) v +
              callValueCost fork v)).subCall ∧
        -- The sender of the message is the current account.
        msg.caller = message.currentTarget ∧
        -- The message runs on `to`.
        msg.currentTarget = toAddressMasked to ∧
        -- The target of the message is `to`.
        msg.target = some (toAddressMasked to) ∧
        -- The code address of the message is that of the route: `to`, or its delegate.
        msg.codeAddress = some (routeAddr (toAddressMasked to) route) ∧
        -- The message runs the code of the route.
        msg.code = routeCode calleeCode route ∧
        -- The message carries the bytes of the input range, in the grown memory, as its data.
        msg.calldata = memoryReadBytes (memoryExtend memory
          (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).expandBy)
          inputStart.toNat inputSize.toNat ∧
        -- The message carries the value `v`.
        msg.value = v ∧
        -- The value moves, from the current account to `to`.
        msg.shouldTransferValue = true ∧
        -- The message is one level deeper than the frame.
        msg.depth = message.depth + 1 ∧
        -- The message is not static.
        msg.isStatic = false ∧
        -- It runs no precompile when the route goes through a delegate.
        msg.disablePrecompiles = route.isSome ∧
        -- The message is not a CALLCODE.
        msg.isCallCode = false ∧
        -- The message keeps the transaction of the current message.
        msg.txEnv = message.txEnv ∧
        -- The caller pushes 1 when the callee ends with no error, and 0 otherwise.
        At code message (pc + 1) ((if child.error.isNone then 1 else 0) :: rest)
          -- Memory grows for both ranges.
          (memoryWrite (memoryExtend memory
            (extendMemory memory.size
              [(inputStart, inputSize), (outputStart, outputSize)]).expandBy)
            -- It writes as much of the start of the output as the output range holds.
            outputStart.toNat (child.output.extract 0 (min outputSize.toNat child.output.size)))
          -- The caller pays the call and memory, and gets back the gas that the callee leaves.
          (gas - ((messageCallGas fork v asked.toNat gas
            (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost
            (callBaseCost fork access + dc + callNewAccountGas fork state (toAddressMasked to) v +
              callValueCost fork v)).cost +
            (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost) +
            child.gas)
          -- Its state and substate are those of the caller after it takes in the callee.
          (incorporateChild fork caller child).state (incorporateChild fork caller child).substate
          -- Its return data is the output of the callee.
          child.output after := by
  apply HoareUnder.of_child
  rintro evm ⟨hc, hj, hm, hpc, hst, hmem, hg, hrun, herr, hout, hs, hss, -⟩
  subst hm hg hs hss haccess hdc hmem
  obtain ⟨stack, hstack, hstep⟩ :=
    callStep_value_of_routes hfork hst hv hstatic hbal hcode hroute hdepth hgas
      hverifier (fun h => absurd (h.symm.trans hpure) Bool.noConfusion)
  rw [step_of_messageInstruction (by rw [hc, hpc]; exact hlt)
    (by simp only [hc, hpc, hbyte]; exact ofByte_of_decode (op := .call) rfl (Fork.frontier_le _))
    instruction_call messageInstruction_call (by simp [hpure]), hstep]
  refine ⟨hrun, _, _, _, rfl, fun child hchild hcallee => ?_⟩
  refine .inl ((resumeCall_eq (child := child) (o := outputStart) (osz := outputSize) ?_).elim
    fun after ⟨hres, a1, a2, a3, a4, a5, a6, a7, a8, a9, ao, a10, a11, a12⟩ =>
      ⟨after, hres, _, _, child, hcallee, hchild, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, by simp [hstatic], rfl, rfl, rfl, a1.trans hc, a2.trans hj, a3,
        a4.trans (by rw [pc_callerFrame, hpc]), a5.trans (by rw [stack_callerFrame, hstack]), a6,
        a7.trans (by rfl), a8.trans hrun, a9.trans herr, ao.trans hout, a10, a11, a12⟩)
  show stack.val.length < STACK_LIMIT
  have := evm.stack.property
  rw [hst] at this
  rw [hstack]
  simp at this
  omega

/-- CALL with a value `v`, which is not 0, to the address `to`, with ranges of input and output. -/
theorem callValue
    -- The fork is Berlin or later, so the access of EIP-2929 is priced.
    (hfork : .berlin ≤ fork)
    -- `callee` is the assumption on the frame that ends the message.
    {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    -- Take the gas asked for, the address, the value, the two ranges and the rest of the stack.
    {asked to v inputStart inputSize outputStart outputSize : U256} {rest : List U256}
    -- `access` is the kind of the access to `to`, and `calleeCode` is the code of the callee.
    {access : AccessKind} {calleeCode : ByteArray}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at the program counter is CALL.
    (hbyte : code[pc] = 0xf1)
    -- The value is not 0.
    (hv : v ≠ 0)
    -- The frame is not static, so it may change the state.
    (hstatic : message.isStatic = false)
    -- The current account holds at least `v`.
    (hbal : v ≤ (state.getAccount message.currentTarget).balance)
    -- The callee runs the code of `to`, which the state holds.
    (hcode : state.getCode (state.getAccount (toAddressMasked to)).codeHash = .ok calleeCode)
    -- From Pectra, that code is no delegation of EIP-7702.
    (hdel : .pectra ≤ fork → delegatedAddress fork calleeCode = none)
    -- The depth of the frame must leave room for one more frame.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The access is cold exactly when `to` is not yet an accessed address.
    (haccess : AccessKind.of (toAddressMasked to) substate.accessedAddresses = access)
    -- The gas covers the access, the price of the value, any new account and the growth of memory.
    (hgas : (callBaseCost fork access +
            callNewAccountGas fork state (toAddressMasked to) v + callValueCost fork v) +
      (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost ≤
        gas)
    -- A pure frame halts on a call to an address that is no allowed precompile, by EIP-8141.
    (hpure : message.txEnv.pure = false) :
    -- The rule holds under the assumption `callee` on the frame that ends the message.
    HoareUnder fork callee
      -- The stack holds the operands of the call, with `v` as the value.
      (At code message pc
        (asked :: to :: v :: inputStart :: inputSize :: outputStart :: outputSize :: rest)
        memory gas state substate returnData)
      -- There are a calling frame, a message and a frame that ends it, which meet the assumption.
      fun after => ∃ caller msg child, callee caller msg child ∧
        -- The callee leaves at most the gas of its message.
        child.gas ≤ msg.gas ∧
        -- The calling frame has recorded reads of `to` and of the current account.
        caller.state = (state.recordAccountRead (toAddressMasked to)).recordAccountRead
          message.currentTarget ∧
        -- Its substate adds `to` to the accessed addresses.
        caller.substate = { substate with
          accessedAddresses := substate.accessedAddresses.insert (toAddressMasked to) } ∧
        -- The message gets the gas that EIP-150 allows, and the stipend of 2300.
        msg.gas = (messageCallGas fork v asked.toNat gas
            (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost
            (callBaseCost fork access + callNewAccountGas fork state (toAddressMasked to) v +
              callValueCost fork v)).subCall ∧
        -- The sender of the message is the current account.
        msg.caller = message.currentTarget ∧
        -- The message runs on `to`.
        msg.currentTarget = toAddressMasked to ∧
        -- The target of the message is `to`.
        msg.target = some (toAddressMasked to) ∧
        -- The code address of the message is `to`.
        msg.codeAddress = some (toAddressMasked to) ∧
        -- The message runs the code `calleeCode`.
        msg.code = calleeCode ∧
        -- The message carries the bytes of the input range, in the grown memory, as its data.
        msg.calldata = memoryReadBytes (memoryExtend memory
          (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).expandBy)
          inputStart.toNat inputSize.toNat ∧
        -- The message carries the value `v`.
        msg.value = v ∧
        -- The value moves, from the current account to `to`.
        msg.shouldTransferValue = true ∧
        -- The message is one level deeper than the frame.
        msg.depth = message.depth + 1 ∧
        -- The message is not static.
        msg.isStatic = false ∧
        -- The message may run a precompile.
        msg.disablePrecompiles = false ∧
        -- The message is not a CALLCODE.
        msg.isCallCode = false ∧
        -- The message keeps the transaction of the current message.
        msg.txEnv = message.txEnv ∧
        -- The caller pushes 1 when the callee ends with no error, and 0 otherwise.
        At code message (pc + 1) ((if child.error.isNone then 1 else 0) :: rest)
          -- Memory grows for both ranges.
          (memoryWrite (memoryExtend memory
            (extendMemory memory.size
              [(inputStart, inputSize), (outputStart, outputSize)]).expandBy)
            -- It writes as much of the start of the output as the output range holds.
            outputStart.toNat (child.output.extract 0 (min outputSize.toNat child.output.size)))
          -- The caller pays the call and memory, and gets back the gas that the callee leaves.
          (gas - ((messageCallGas fork v asked.toNat gas
            (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost
            (callBaseCost fork access + callNewAccountGas fork state (toAddressMasked to) v +
              callValueCost fork v)).cost +
            (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost) +
            child.gas)
          -- Its state and substate are those of the caller after it takes in the callee.
          (incorporateChild fork caller child).state (incorporateChild fork caller child).substate
          -- Its return data is the output of the callee.
          child.output after :=
  (callValueRoute (route := none) hfork hlt hbyte hv hstatic hbal hcode hdel hdepth haccess rfl
    hgas (by simp) hpure).consequence (fun _ h => h) fun _ h => h

/-- From Berlin, CALL with a value along a route that the balance or depth limit stops pushes 0. -/
theorem callValueSkipRoute
    -- The fork is Berlin or later, so the access of EIP-2929 is priced.
    (hfork : .berlin ≤ fork)
    -- Take the gas asked for, the address, the value, the two ranges and the rest of the stack.
    {asked to v inputStart inputSize outputStart outputSize : U256} {rest : List U256}
    -- `access` is the kind of the access to `to`, and `calleeCode` is the code of the callee.
    {access : AccessKind} {calleeCode : ByteArray}
    -- `route` leads from that code to the code that runs, and `dc` is its price.
    {route : Route} {dc : Nat}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at the program counter is CALL.
    (hbyte : code[pc] = 0xf1)
    -- The value is not 0.
    (hv : v ≠ 0)
    -- The frame is not static, so it may change the state.
    (hstatic : message.isStatic = false)
    -- The current account holds less than `v`, or one more frame would pass the depth limit.
    (hskip : (state.getAccount message.currentTarget).balance < v ∨
      STACK_DEPTH_LIMIT < message.depth + 1)
    -- The account at `to` holds the code `calleeCode`, which may delegate.
    (hcode : state.getCode (state.getAccount (toAddressMasked to)).codeHash = .ok calleeCode)
    -- The route goes from it to the code that runs, through an EIP-7702 delegation if any.
    (hroute : Routes fork state calleeCode route)
    -- The access is cold exactly when `to` is not yet an accessed address.
    (haccess : AccessKind.of (toAddressMasked to) substate.accessedAddresses = access)
    -- The route costs `dc` once `to` is accessed: 0, or the access to the delegate.
    (hdc : routeCost fork (substate.accessedAddresses.insert (toAddressMasked to)) route = dc)
    -- The gas covers the access, the route, any new account, the price of the value and memory.
    (hgas : (callBaseCost fork access + dc +
            callNewAccountGas fork state (toAddressMasked to) v + callValueCost fork v) +
      (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost ≤
        gas)
    -- From Hegotá, a call to a protocol verifier follows no delegation, by EIP-8141.
    (hverifier : route.isSome → isProtocolVerifier fork (toAddressMasked to) = false)
    -- A pure frame halts on a call to an address that is no allowed precompile, by EIP-8141.
    (hpure : message.txEnv.pure = false) :
    -- Over the steps that send no message, the frame before the call reaches the frame after it.
    Hoare fork
      -- The stack holds the operands of the call, with `v` as the value.
      (At code message pc
        (asked :: to :: v :: inputStart :: inputSize :: outputStart :: outputSize :: rest)
        memory gas state substate returnData)
      -- The frame goes on to the next instruction, with 0 in place of the operands.
      (At code message (pc + 1) (0 :: rest)
        -- The memory of the frame has grown for both ranges.
        (memoryExtend memory
          (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).expandBy)
        -- The frame pays the extra price, the gas it would pass on and the growth of memory.
        (gas - ((messageCallGas fork v asked.toNat gas
            (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost
            (callBaseCost fork access + dc + callNewAccountGas fork state (toAddressMasked to) v +
              callValueCost fork v)).cost +
          (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost) +
          -- The frame gets back the gas it would pass on and the stipend of 2300, but no state gas.
          (messageCallGas fork v asked.toNat gas
            (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost
            (callBaseCost fork access + dc + callNewAccountGas fork state (toAddressMasked to) v +
              callValueCost fork v)).subCall)
        -- The state records reads of `to`, of any delegate and of the current account.
        ((routeState (state.recordAccountRead (toAddressMasked to)) route).recordAccountRead
          message.currentTarget)
        -- The substate adds `to` and any delegate to the accessed addresses.
        (routeSub { substate with
          accessedAddresses := substate.accessedAddresses.insert (toAddressMasked to) } route)
        -- The return data of the frame is empty.
        .empty) := by
  apply Triple.of_step
  rintro evm ⟨hc, hj, hm, hpc, hst, hmem, hg, hrun, herr, hout, hs, hss, -⟩
  subst hm hg hs hss haccess hdc hmem
  obtain ⟨after, hstep, a1, a2, a3, a4, a5, a6, a7, a8, a9, ao, ar, a10, a11⟩ :=
    callStep_value_skip_of_routes hfork hst hv hstatic hskip hcode hroute hgas
      hverifier (fun h => absurd (h.symm.trans hpure) Bool.noConfusion)
  refine ⟨after, .next hrun ?_, by rw [a1, hc], by rw [a2, hj], a3, by rw [a4, hpc], a5, a6, a7,
    by rw [a8, hrun], by rw [a9, herr], by rw [ao, hout], a10, a11, ar⟩
  rw [step_of_messageInstruction (by rw [hc, hpc]; exact hlt)
    (by simp only [hc, hpc, hbyte]; exact ofByte_of_decode (op := .call) rfl (Fork.frontier_le _))
    instruction_call messageInstruction_call (by simp [hpure])]
  exact hstep

/-- CALL with a value that a low balance or the depth limit stops sends no message, and pushes 0. -/
theorem callValueSkip
    -- The fork is Berlin or later, so the access of EIP-2929 is priced.
    (hfork : .berlin ≤ fork)
    -- Take the gas asked for, the address, the value, the two ranges and the rest of the stack.
    {asked to v inputStart inputSize outputStart outputSize : U256} {rest : List U256}
    -- `access` is the kind of the access to `to`, and `calleeCode` is the code of the callee.
    {access : AccessKind} {calleeCode : ByteArray}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at the program counter is CALL.
    (hbyte : code[pc] = 0xf1)
    -- The value is not 0.
    (hv : v ≠ 0)
    -- The frame is not static, so it may change the state.
    (hstatic : message.isStatic = false)
    -- The current account holds less than `v`, or one more frame would pass the depth limit.
    (hskip : (state.getAccount message.currentTarget).balance < v ∨
      STACK_DEPTH_LIMIT < message.depth + 1)
    -- The callee runs the code of `to`, which the state holds.
    (hcode : state.getCode (state.getAccount (toAddressMasked to)).codeHash = .ok calleeCode)
    -- From Pectra, that code is no delegation of EIP-7702.
    (hdel : .pectra ≤ fork → delegatedAddress fork calleeCode = none)
    -- The access is cold exactly when `to` is not yet an accessed address.
    (haccess : AccessKind.of (toAddressMasked to) substate.accessedAddresses = access)
    -- The gas covers the extra price of a call with value and the growth of memory.
    (hgas : (callBaseCost fork access +
            callNewAccountGas fork state (toAddressMasked to) v + callValueCost fork v) +
      (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost ≤
        gas)
    -- A pure frame halts on a call to an address that is no allowed precompile, by EIP-8141.
    (hpure : message.txEnv.pure = false) :
    -- Over the steps that send no message, the frame before the call reaches the frame after it.
    Hoare fork
      -- The stack holds the operands of the call, with `v` as the value.
      (At code message pc
        (asked :: to :: v :: inputStart :: inputSize :: outputStart :: outputSize :: rest)
        memory gas state substate returnData)
      -- The frame goes on to the next instruction, with 0 in place of the operands.
      (At code message (pc + 1) (0 :: rest)
        -- The memory of the frame has grown for both ranges.
        (memoryExtend memory
          (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).expandBy)
        -- The frame pays the extra price, the gas it would pass on and the growth of memory.
        (gas - ((messageCallGas fork v asked.toNat gas
            (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost
            (callBaseCost fork access + callNewAccountGas fork state (toAddressMasked to) v +
              callValueCost fork v)).cost +
          (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost) +
          -- The frame gets back the gas it would pass on and the stipend of 2300, but no state gas.
          (messageCallGas fork v asked.toNat gas
            (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost
            (callBaseCost fork access + callNewAccountGas fork state (toAddressMasked to) v +
              callValueCost fork v)).subCall)
        -- The state records reads of `to` and of the current account.
        ((state.recordAccountRead (toAddressMasked to)).recordAccountRead message.currentTarget)
        -- The substate adds `to` to the accessed addresses.
        { substate with
          accessedAddresses := substate.accessedAddresses.insert (toAddressMasked to) }
        -- The return data of the frame is empty.
        .empty) := by
  simpa only [routeCost, routeState, routeSub, Nat.add_zero] using
    callValueSkipRoute (route := none) (dc := 0) hfork hlt hbyte hv hstatic hskip hcode hdel
      haccess rfl (by simpa only [Nat.add_zero] using hgas) (by simp) hpure

/-- From Berlin, CALLCODE along a route that a low balance or the depth limit stops pushes 0. -/
theorem callcodeValueSkipRoute
    -- The fork is Berlin or later, so the access of EIP-2929 is priced.
    (hfork : .berlin ≤ fork)
    -- Take the gas asked for, the address, the value, the two ranges and the rest of the stack.
    {asked to v inputStart inputSize outputStart outputSize : U256} {rest : List U256}
    -- `access` is the kind of the access to `to`, and `calleeCode` is the code of the callee.
    {access : AccessKind} {calleeCode : ByteArray}
    -- `route` leads from that code to the code that runs, and `dc` is its price.
    {route : Route} {dc : Nat}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at the program counter is CALLCODE.
    (hbyte : code[pc] = 0xf2)
    -- The balance is below `v`, or one more frame would pass the depth limit, static or not.
    (hskip : (state.getAccount message.currentTarget).balance < v ∨
      STACK_DEPTH_LIMIT < message.depth + 1)
    -- The account at `to` holds the code `calleeCode`, which may delegate.
    (hcode : state.getCode (state.getAccount (toAddressMasked to)).codeHash = .ok calleeCode)
    -- The route goes from it to the code that runs, through an EIP-7702 delegation if any.
    (hroute : Routes fork state calleeCode route)
    -- The access is cold exactly when `to` is not yet an accessed address.
    (haccess : AccessKind.of (toAddressMasked to) substate.accessedAddresses = access)
    -- The route costs `dc` once `to` is accessed: 0, or the access to the delegate.
    (hdc : routeCost fork (substate.accessedAddresses.insert (toAddressMasked to)) route = dc)
    -- The gas covers the access, the route, the price of the value and the growth of memory.
    (hgas : (callBaseCost fork access + dc + callValueCost fork v) +
      (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost ≤
        gas)
    -- From Hegotá, a call to a protocol verifier follows no delegation, by EIP-8141.
    (hverifier : route.isSome → isProtocolVerifier fork (toAddressMasked to) = false)
    -- A pure frame halts on a call to an address that is no allowed precompile, by EIP-8141.
    (hpure : message.txEnv.pure = false) :
    -- Over the steps that send no message, the frame before the call reaches the frame after it.
    Hoare fork
      -- The stack holds the operands of the call, with `v` as the value.
      (At code message pc
        (asked :: to :: v :: inputStart :: inputSize :: outputStart :: outputSize :: rest)
        memory gas state substate returnData)
      -- The frame goes on to the next instruction, with 0 in place of the operands.
      (At code message (pc + 1) (0 :: rest)
        -- The memory of the frame has grown for both ranges.
        (memoryExtend memory
          (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).expandBy)
        -- The frame pays the extra price, the gas it would pass on and the growth of memory.
        (gas - ((messageCallGas fork v asked.toNat gas
            (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost
            (callBaseCost fork access + dc + callValueCost fork v)).cost +
          (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost) +
          -- The frame gets back the gas that it would pass on, with the stipend when `v` is not 0.
          (messageCallGas fork v asked.toNat gas
            (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost
            (callBaseCost fork access + dc + callValueCost fork v)).subCall)
        -- The state records reads of `to`, of any delegate and of the current account.
        ((routeState (state.recordAccountRead (toAddressMasked to)) route).recordAccountRead
          message.currentTarget)
        -- The substate adds `to` and any delegate to the accessed addresses.
        (routeSub { substate with
          accessedAddresses := substate.accessedAddresses.insert (toAddressMasked to) } route)
        -- The return data of the frame is empty.
        .empty) := by
  apply Triple.of_step
  rintro evm ⟨hc, hj, hm, hpc, hst, hmem, hg, hrun, herr, hout, hs, hss, -⟩
  subst hm hg hs hss haccess hdc hmem
  obtain ⟨after, hstep, a1, a2, a3, a4, a5, a6, a7, a8, a9, ao, ar, a10, a11⟩ :=
    callStep_callcode_value_skip_of_routes hfork hst hskip hcode hroute hgas
      hverifier (fun h => absurd (h.symm.trans hpure) Bool.noConfusion)
  refine ⟨after, .next hrun ?_, by rw [a1, hc], by rw [a2, hj], a3, by rw [a4, hpc], a5, a6, a7,
    by rw [a8, hrun], by rw [a9, herr], by rw [ao, hout], a10, a11, ar⟩
  rw [step_of_messageInstruction (by rw [hc, hpc]; exact hlt)
    (by
      simp only [hc, hpc, hbyte]
      exact ofByte_of_decode (op := .callcode) rfl (Fork.frontier_le _))
    instruction_callcode messageInstruction_callcode (by simp [hpure])]
  exact hstep

/-- CALLCODE that a low balance or the depth limit stops sends no message, and pushes 0. -/
theorem callcodeValueSkip
    -- The fork is Berlin or later, so the access of EIP-2929 is priced.
    (hfork : .berlin ≤ fork)
    -- Take the gas asked for, the address, the value, the two ranges and the rest of the stack.
    {asked to v inputStart inputSize outputStart outputSize : U256} {rest : List U256}
    -- `access` is the kind of the access to `to`, and `calleeCode` is the code of the callee.
    {access : AccessKind} {calleeCode : ByteArray}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at the program counter is CALLCODE.
    (hbyte : code[pc] = 0xf2)
    -- The balance is below `v`, or one more frame would pass the depth limit, static or not.
    (hskip : (state.getAccount message.currentTarget).balance < v ∨
      STACK_DEPTH_LIMIT < message.depth + 1)
    -- The callee runs the code of `to`, which the state holds.
    (hcode : state.getCode (state.getAccount (toAddressMasked to)).codeHash = .ok calleeCode)
    -- From Pectra, that code is no delegation of EIP-7702.
    (hdel : .pectra ≤ fork → delegatedAddress fork calleeCode = none)
    -- The access is cold exactly when `to` is not yet an accessed address.
    (haccess : AccessKind.of (toAddressMasked to) substate.accessedAddresses = access)
    -- The gas covers the access, the price of the value and the growth of memory.
    (hgas : (callBaseCost fork access + callValueCost fork v) +
      (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost ≤
        gas)
    -- A pure frame halts on a call to an address that is no allowed precompile, by EIP-8141.
    (hpure : message.txEnv.pure = false) :
    -- Over the steps that send no message, the frame before the call reaches the frame after it.
    Hoare fork
      -- The stack holds the operands of the call, with `v` as the value.
      (At code message pc
        (asked :: to :: v :: inputStart :: inputSize :: outputStart :: outputSize :: rest)
        memory gas state substate returnData)
      -- The frame goes on to the next instruction, with 0 in place of the operands.
      (At code message (pc + 1) (0 :: rest)
        -- The memory of the frame has grown for both ranges.
        (memoryExtend memory
          (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).expandBy)
        -- The frame pays the extra price, the gas it would pass on and the growth of memory.
        (gas - ((messageCallGas fork v asked.toNat gas
            (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost
            (callBaseCost fork access + callValueCost fork v)).cost +
          (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost) +
          -- The frame gets back the gas that it would pass on, with the stipend when `v` is not 0.
          (messageCallGas fork v asked.toNat gas
            (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost
            (callBaseCost fork access + callValueCost fork v)).subCall)
        -- The state records reads of `to` and of the current account.
        ((state.recordAccountRead (toAddressMasked to)).recordAccountRead message.currentTarget)
        -- The substate adds `to` to the accessed addresses.
        { substate with
          accessedAddresses := substate.accessedAddresses.insert (toAddressMasked to) }
        -- The return data of the frame is empty.
        .empty) := by
  simpa only [routeCost, routeState, routeSub, Nat.add_zero] using
    callcodeValueSkipRoute (route := none) (dc := 0) hfork hlt hbyte hskip hcode hdel haccess rfl
      (by simpa only [Nat.add_zero] using hgas) (by simp) hpure

/-- The assumption that a call to no code and no precompile ends with no error and no output. -/
def NoCodeSucceeds {Meter : Type} [GasMeter Meter] (_caller : Evm fork Meter)
    (message : Message fork) (child : Evm fork Meter) : Prop :=
  message.code = .empty → message.target.isSome = true → precompileAddress fork message = none →
    -- From Hegotá, the code address is no protocol verifier, which halts, by EIP-8141.
    message.codeAddress.filter (isProtocolVerifier fork) = none →
    child.error = none ∧ child.output = .empty

/-- A running frame past the end of its code stops at once, and keeps its error and output. -/
theorem runFrame_of_code_le {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    {bound : Nat} {runChild : MessageRunner fork Meter bound} {evm after : Evm fork Meter}
    {within : GasMeter.gasHeld evm.gas ≤ bound} (hsize : evm.code.size ≤ evm.pc)
    (running : evm.running = true)
    (h : runFrame (step fork) (step_decreases fork) bound runChild evm within = .ok after) :
    after.error = evm.error ∧ after.output = evm.output := by
  have hs : step fork evm = .ok (.next (advance { evm with running := false })) := by
    unfold step stepWith
    dsimp (config := { zeta := false }) only [id]
    simp only [Nat.not_lt.mpr hsize, dite_false]
    rfl
  rw [runFrame_of_step_eq_next running hs, runFrame_of_running_eq_false rfl] at h
  cases h
  exact ⟨rfl, rfl⟩

/-- A running frame past the end of its code stops at once, with no error when it had none. -/
theorem error_runFrame_of_code_le {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    {bound : Nat} {runChild : MessageRunner fork Meter bound} {evm after : Evm fork Meter}
    {within : GasMeter.gasHeld evm.gas ≤ bound} (hsize : evm.code.size ≤ evm.pc)
    (running : evm.running = true) (herr : evm.error = none)
    (h : runFrame (step fork) (step_decreases fork) bound runChild evm within = .ok after) :
    after.error = none :=
  (runFrame_of_code_le hsize running h).1.trans herr

/-- A message with no code, to an account that is no precompile, ends with no error and no output.

That holds whenever the interpreter returns a frame for it. -/
theorem processMessage_of_empty {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    {message : Message fork} {state : State.TransactionState} {substate : Substate}
    {ended : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    (hcode : message.code = .empty) (hpre : precompileAddress fork message = none)
    -- From Hegotá, a message to a protocol verifier halts, by EIP-8141.
    (plain : message.codeAddress.filter (isProtocolVerifier fork) = none)
    (h : processMessage fork message state substate = .ok ended) :
    ended.val.error = none ∧ ended.val.output = .empty := by
  rw [processMessage_unfold] at h
  unfold startState at h
  obtain ⟨ended0, hdo, rfl⟩ := Base.map_ok_iff.mp h
  split at hdo <;> (dsimp only at hdo; split at hdo)
  all_goals
    obtain ⟨state1, -, hdo⟩ := Base.bind_ok_iff.mp hdo
    simp only [plain, hpre] at hdo
    split at hdo
    · cases hdo
    · rename_i after hrun
      cases hdo
      obtain ⟨hnone, hout⟩ := runFrame_of_code_le (by simp [startFrame, hcode]) rfl hrun
      simp [startFrame] at hnone hout
      simp [rollbackOnError, hnone, hout]

/-- A message with no code, to an account that is no precompile, ends with no error.

That holds whenever the interpreter returns a frame for it. -/
theorem error_processMessage_of_empty {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    {message : Message fork} {state : State.TransactionState} {substate : Substate}
    {ended : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    (hcode : message.code = .empty) (hpre : precompileAddress fork message = none)
    -- From Hegotá, a message to a protocol verifier halts, by EIP-8141.
    (plain : message.codeAddress.filter (isProtocolVerifier fork) = none)
    (h : processMessage fork message state substate = .ok ended) : ended.val.error = none :=
  (processMessage_of_empty hcode hpre plain h).1

/-- The interpreter meets the assumption that a call to no code ends with no error and no output.

It runs a call or a creation, as the code of a message runs them, for every bound on their gas. -/
theorem meets_process_noCode {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] (fork : Fork)
    (bound : Nat) :
    Meets (bound := bound) (NoCodeSucceeds (fork := fork) (Meter := Meter))
      (processRunner fork (Meter := Meter) bound) := by
  refine ⟨fun caller message _ child h hcode htarget hpre plain => ?_,
    (meets_process fork bound).aborts⟩
  unfold processRunner at h
  split at h
  · exact processMessage_of_empty hcode hpre plain h
  · rename_i hnone
    simp [hnone] at htarget

/-- From Berlin, STATICCALL to no code and no precompile returns no data. -/
theorem staticcall_noCode
    -- The fork is Berlin or later, so the access of EIP-2929 is priced.
    (hfork : .berlin ≤ fork)
    -- Take the gas asked for, the address, the two ranges and the rest of the stack.
    {asked to inputStart inputSize outputStart outputSize : U256} {rest : List U256}
    -- `access` is the kind of the access to `to`, cold or warm.
    {access : AccessKind}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The byte at the program counter is STATICCALL.
    (hbyte : code[pc] = 0xfa)
    -- The account at `to` holds no code.
    (hcode : state.getCode (state.getAccount (toAddressMasked to)).codeHash = .ok .empty)
    -- The transaction maps `to` to no precompile of the fork.
    (hpre : ∀ address, message.txEnv.precompiles (toAddressMasked to) = some address →
      Precompiles.isPrecompile fork address.toU256.toNat = false)
    -- From Hegotá, `to` is no protocol verifier, which halts, by EIP-8141.
    (hverifier : isProtocolVerifier fork (toAddressMasked to) = false)
    -- The depth of the frame must leave room for one more frame.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The access is cold exactly when `to` is not yet an accessed address.
    (haccess : AccessKind.of (toAddressMasked to) substate.accessedAddresses = access)
    -- The gas covers the access and the growth of memory for both ranges.
    (hgas : (callBaseCost fork access) +
      (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost ≤
        gas)
    -- A pure frame halts on a call to an address that is no allowed precompile, by EIP-8141.
    (hpure : message.txEnv.pure = false) :
    -- The rule holds when a call to no code ends with no error and no output.
    HoareUnder fork NoCodeSucceeds
      -- The stack holds the operands of the call, with no value.
      (At code message pc
        (asked :: to :: inputStart :: inputSize :: outputStart :: outputSize :: rest)
        memory gas state substate returnData)
      -- For some gas left by the callee, state and substate, the caller pushes 1.
      fun after => ∃ childGas state' substate', At code message (pc + 1) (1 :: rest)
        -- Memory grows for both ranges, and the output range keeps its bytes.
        (memoryExtend memory
          (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).expandBy)
        -- The caller pays the call and memory, and gets back the gas `childGas`.
        (gas - ((messageCallGas fork 0 asked.toNat gas
          (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost
          (callBaseCost fork access)).cost +
          (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost) +
          childGas)
        -- Its return data is empty, so only a check of the size of that data rejects the call.
        state' substate' .empty after := by
  subst haccess
  have h := callKindRoute (kind := .staticcall) (route := none) (asked := asked)
    (inputStart := inputStart) (inputSize := inputSize) (outputStart := outputStart)
    (outputSize := outputSize) (memory := memory) (gas := gas) (state := state)
    (substate := substate) (callee := NoCodeSucceeds) (rest := rest) (returnData := returnData)
    hfork hlt hbyte
    (ofByte_of_decode rfl (Nat.le_trans (by decide) hfork)) instruction_staticcall
    (messageInstruction_staticcall (Nat.le_trans (by decide) hfork)) hcode
    (fun _ => delegatedAddress_empty) hdepth (by simpa only [routeCost, Nat.add_zero] using hgas)
    (by simp)
    (fun h => absurd (h.symm.trans hpure) Bool.noConfusion)
  refine h.toUnder.consequence (fun _ h => h) ?_
  rintro after ⟨caller, msg, child,
    ⟨-, -, -, -, -, -, mt, mca, mc, -, -, -, -, -, -, -, mtx⟩, hcallee, -, hat⟩
  -- The message runs no code, on `to`, which is no precompile.
  have hp : precompileAddress fork msg = none := by
    unfold precompileAddress
    rw [mca, mtx]
    simp only [routeAddr, Option.bind_some]
    cases h : message.txEnv.precompiles (toAddressMasked to) with
    | none => rfl
    | some address => simp [hpre address h]
  obtain ⟨herr, hout⟩ := hcallee (by simpa [routeCode] using mc) (by simp [mt]) hp
    (by simp [mca, routeAddr, hverifier])
  refine ⟨child.gas, (incorporateChild fork caller child).state,
    (incorporateChild fork caller child).substate, ?_⟩
  simp only [routeCost, Nat.add_zero, herr, hout] at hat
  simpa [memoryWrite] using hat

/-- From Berlin, RETURNDATASIZE after STATICCALL to no code pushes 0. -/
theorem staticcall_noCode_returndatasize
    -- The fork is Berlin or later, so the access of EIP-2929 is priced.
    (hfork : .berlin ≤ fork)
    -- Take the gas asked for, the address, the two ranges and the rest of the stack.
    {asked to inputStart inputSize outputStart outputSize : U256} {rest : List U256}
    -- `access` is the kind of the access to `to`, cold or warm.
    {access : AccessKind}
    -- The code holds the byte after the program counter too.
    (hlt : pc + 1 < code.size)
    -- The byte at the program counter is STATICCALL.
    (hbyte : code[pc] = 0xfa)
    -- The byte after it is RETURNDATASIZE.
    (hbyteNext : code[pc + 1] = 0x3d)
    -- The account at `to` holds no code.
    (hcode : state.getCode (state.getAccount (toAddressMasked to)).codeHash = .ok .empty)
    -- The transaction maps `to` to no precompile of the fork, so the callee is no precompile.
    (hpre : ∀ address, message.txEnv.precompiles (toAddressMasked to) = some address →
      Precompiles.isPrecompile fork address.toU256.toNat = false)
    -- From Hegotá, `to` is no protocol verifier, which halts, by EIP-8141.
    (hverifier : isProtocolVerifier fork (toAddressMasked to) = false)
    -- The depth of the frame must leave room for one more frame.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The access is cold exactly when `to` is not yet an accessed address.
    (haccess : AccessKind.of (toAddressMasked to) substate.accessedAddresses = access)
    -- The gas covers the access and the growth of memory for both ranges.
    (hgas : (callBaseCost fork access) +
      (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost ≤
        gas)
    -- The gas left after the call covers RETURNDATASIZE.
    (hgasNext : 2 ≤ gas - ((messageCallGas fork 0 asked.toNat gas
      (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost
      (callBaseCost fork access)).cost +
      (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost))
    -- The stack has room for the word of RETURNDATASIZE, as it always has after the call.
    (hstack : rest.length + 1 < STACK_LIMIT)
    -- A pure frame halts on a call to an address that is no allowed precompile, by EIP-8141.
    (hpure : message.txEnv.pure = false) :
    -- The rule holds when a call to no code ends with no error and no output.
    HoareUnder fork NoCodeSucceeds
      -- The stack holds the operands of the call, with no value.
      (At code message pc
        (asked :: to :: inputStart :: inputSize :: outputStart :: outputSize :: rest)
        memory gas state substate returnData)
      -- The stack holds 0 above 1 and the return data is empty, so a check for 32 bytes fails.
      fun after => ∃ memory' gas' state' substate', At code message (pc + 2) (0 :: 1 :: rest)
        -- Memory, gas, state and substate are left open.
        memory' gas' state' substate' .empty after := by
  refine (staticcall_noCode hfork (by omega) hbyte hcode hpre hverifier hdepth haccess hgas
      hpure).seq
    (HoareUnder.of_exists (R := fun (x : Nat × State.TransactionState × Substate) =>
      At code message (pc + 1) (1 :: rest)
        (memoryExtend memory
          (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).expandBy)
        (gas - ((messageCallGas fork 0 asked.toNat gas
          (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost
          (callBaseCost fork access)).cost +
          (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost) +
          x.1)
        x.2.1 x.2.2 .empty)
      (fun _ ⟨g, st, ss, h⟩ => ⟨(g, st, ss), h⟩) fun ⟨g, st, ss⟩ => ?_)
  refine (HoareUnder.of_hoare (returndatasize (Nat.le_trans (by decide) hfork) hlt hbyteNext
    (by omega) (by simpa using hstack))).consequence (fun _ h => h) ?_
  intro after h
  exact ⟨_, _, _, _, by simpa using h⟩

end EthLib.Execution.Evm.Logic
