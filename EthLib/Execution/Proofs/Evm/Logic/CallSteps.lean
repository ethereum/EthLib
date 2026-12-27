module

public import EthLib.Execution.Proofs.Evm.Logic.GasMono
public import EthLib.Execution.Proofs.Evm.Logic.Route

/-!
# Proofs: the steps of a call that sends no message

The rule for calls along a route covers a call whose step sends a message.

The facts here cover the other outcomes of that step.

The outcomes are these:

- From Berlin, a call with no value, short of its price before the gas it passes on, fails or halts.
- From Berlin, a call with no value at the greatest depth, and gas for that price, sends no message.
- From Berlin, any call fails or halts under any meter if the state lacks the code at its address.
- From Pectra, any call fails or halts under any meter if the state lacks the delegate code.

The first two hold with one counter of gas.

From Berlin to before Glamsterdam, with the code at hand, a halt for too little gas keeps its reads.

Out of scope: a creation, and the other outcomes of a call that sends value (see `Logic/Call.lean`).
-/

@[expose] public section

namespace EthLib.Execution.Evm.Logic

open EthLib.Base (Fork U256 Address toAddressMasked)
open GasCosts
open EthLib.Execution.State (TransactionState)

variable {fork : Fork}

/-- From Berlin to before Glamsterdam, a call with no value short of gas halts after its reads. -/
theorem callStep_halts_of_routes
    -- From Berlin the call pays for the access to its target (EIP-2929 §Specification).
    (hfork : .berlin ≤ fork)
    -- The fork is before Glamsterdam, so no gas check precedes the reads.
    (hpre : fork < .glamsterdam)
    -- The kind of call, the frame, its operands, the rest of the stack, the target code, the route.
    {kind : CallKind} {evm : Evm fork Nat} {g a i isz o osz : U256} {rest : List U256}
    {calleeCode : ByteArray} {route : Route}
    -- CALL and CALLCODE pop a value of 0, and DELEGATECALL and STATICCALL pop no value.
    (hst : evm.stack.val =
      g :: a :: ((if kind.sendsValue then [0] else []) ++ i :: isz :: o :: osz :: rest))
    -- The state holds the code of the target.
    (hcode : evm.state.getCode (evm.state.getAccount (toAddressMasked a)).codeHash = .ok calleeCode)
    -- It also holds the code of the delegate, if any.
    (hroute : Routes fork evm.state calleeCode route)
    -- A route through a delegate runs no precompile over the delegation at the address.
    (follow : route.isSome →
      precompileOverDelegation evm.message.txEnv (toAddressMasked a) = false)
    -- The gas falls short of the price of the accesses and the growth of memory.
    (hgas : evm.gas <
      callBaseCost fork (AccessKind.of (toAddressMasked a) evm.substate.accessedAddresses) +
      routeCost fork (evm.substate.accessedAddresses.insert (toAddressMasked a)) route +
      (extendMemory evm.memory.size [(i, isz), (o, osz)]).cost) :
    -- The call pops its operands.
    ∃ stack : Stack, stack.val = rest ∧
      -- The frame halts out of gas before memory grows or the call sends a message.
      callStep kind evm = .ok (.next (exceptionalHalt
        { evm with
          stack
          -- The frame keeps the reads of the target and any delegate.
          state := routeState (evm.state.recordAccountRead (toAddressMasked a)) route
          -- It adds the target and any delegate to the accessed addresses.
          substate := routeSub { evm.substate with
            accessedAddresses := evm.substate.accessedAddresses.insert (toAddressMasked a) } route }
        .outOfGas)) := by
  obtain ⟨stack, hstack, h⟩ := callStep_of_routes hfork hst hcode hroute follow rfl rfl rfl
  refine ⟨stack, hstack, ?_⟩
  simp only at h
  generalize callBaseCost fork (AccessKind.of (toAddressMasked a) evm.substate.accessedAddresses) +
    routeCost fork (evm.substate.accessedAddresses.insert (toAddressMasked a)) route =
    extra at h hgas
  generalize extendMemory evm.memory.size [(i, isz), (o, osz)] = growth at h hgas
  -- The charge includes the accesses even when the call asks for no gas.
  have hshort : evm.gas <
      (messageCallGas fork 0 g.toNat evm.gas growth.cost extra).cost + growth.cost :=
    Nat.lt_of_lt_of_le hgas (Nat.add_le_add_right extraGas_le_cost _)
  have hG : ¬ fork ≥ .glamsterdam := Nat.not_le.mpr hpre
  simpa only [hG, false_and, hshort, ↓reduceIte] using h

/-- The step of a call that sends no value of its own, short of its price, does not succeed. -/
theorem callStep_fails_of_routes
    -- The fork is Berlin or later, so the access of EIP-2929 is priced.
    (hfork : .berlin ≤ fork)
    -- The kind of the call is CALL, CALLCODE, DELEGATECALL or STATICCALL.
    {kind : CallKind}
    -- Take a frame, its operands, the rest of its stack and the code of the callee.
    {evm : Evm fork Nat} {g a i isz o osz : U256} {rest : List U256} {calleeCode : ByteArray}
    -- `route` is the route from that code to the code that runs.
    {route : Route}
    -- CALL and CALLCODE pop a value, here 0, and DELEGATECALL and STATICCALL pop none.
    (hst : evm.stack.val =
      g :: a :: ((if kind.sendsValue then [0] else []) ++ i :: isz :: o :: osz :: rest))
    -- The code of the callee is in the state.
    (hcode : evm.state.getCode (evm.state.getAccount (toAddressMasked a)).codeHash = .ok calleeCode)
    -- The route goes from that code to the code that runs, through an EIP-7702 delegation if any.
    (hroute : Routes fork evm.state calleeCode route)
    -- A route through a delegate runs no precompile over the delegation at the address.
    (follow : route.isSome →
      precompileOverDelegation evm.message.txEnv (toAddressMasked a) = false)
    -- The gas of the frame is less than the price of the call before the gas it passes on.
    (hgas : evm.gas <
      -- That price is the access to the address.
      callBaseCost fork (AccessKind.of (toAddressMasked a) evm.substate.accessedAddresses) +
      -- It adds the access to the delegate, if any.
      routeCost fork (evm.substate.accessedAddresses.insert (toAddressMasked a)) route +
      -- It adds the growth of memory.
      (extendMemory evm.memory.size [(i, isz), (o, osz)]).cost) :
    -- The step fails, or halts the frame with an error.
    StepFails (callStep kind evm) := by
  by_cases hpre : fork < .glamsterdam
  · obtain ⟨_, _, h⟩ := callStep_halts_of_routes hfork hpre hst hcode hroute follow hgas
    exact .inr ⟨_, h, rfl, nofun, rfl⟩
  have hG : fork ≥ .glamsterdam := Nat.le_of_not_lt hpre
  obtain ⟨stack, -, h⟩ := callStep_of_routes hfork hst hcode hroute follow rfl rfl rfl
  simp only at h
  generalize callBaseCost fork (AccessKind.of (toAddressMasked a) evm.substate.accessedAddresses) =
    cb at h hgas
  generalize routeCost fork (evm.substate.accessedAddresses.insert (toAddressMasked a)) route =
    dc at h hgas
  generalize extendMemory evm.memory.size [(i, isz), (o, osz)] = growth at h hgas
  rw [h]
  -- From Glamsterdam, gas below the access fails the step, and gas below the route halts the frame.
  by_cases c1 : evm.gas < cb + growth.cost
  · simp only [hG, c1, and_self, ↓reduceIte]
    exact .inl ⟨_, rfl⟩
  have c2 : evm.gas < cb + growth.cost + dc := by omega
  simp only [hG, c1, c2, and_self, and_false, ↓reduceIte]
  exact .inr ⟨_, rfl, rfl, nofun, rfl⟩

/-- The step of a call that sends no value of its own, at the greatest depth, sends no message. -/
theorem callStep_deep_of_routes
    -- The fork is Berlin or later, so the access of EIP-2929 is priced.
    (hfork : .berlin ≤ fork)
    -- The kind of the call is CALL, CALLCODE, DELEGATECALL or STATICCALL.
    {kind : CallKind}
    -- Take a frame, its operands, the rest of its stack and the code of the callee.
    {evm : Evm fork Nat} {g a i isz o osz : U256} {rest : List U256} {calleeCode : ByteArray}
    -- `route` is the route from that code to the code that runs.
    {route : Route}
    -- CALL and CALLCODE pop a value, here 0, and DELEGATECALL and STATICCALL pop none.
    (hst : evm.stack.val =
      g :: a :: ((if kind.sendsValue then [0] else []) ++ i :: isz :: o :: osz :: rest))
    -- The code of the callee is in the state.
    (hcode : evm.state.getCode (evm.state.getAccount (toAddressMasked a)).codeHash = .ok calleeCode)
    -- The route goes from that code to the code that runs, through an EIP-7702 delegation if any.
    (hroute : Routes fork evm.state calleeCode route)
    -- A route through a delegate runs no precompile over the delegation at the address.
    (follow : route.isSome →
      precompileOverDelegation evm.message.txEnv (toAddressMasked a) = false)
    -- One more frame would pass the limit on the depth.
    (hdeep : STACK_DEPTH_LIMIT < evm.message.depth + 1)
    -- The gas of the frame covers at least the price of the access, the route and memory.
    (hgas : callBaseCost fork (AccessKind.of (toAddressMasked a) evm.substate.accessedAddresses) +
      routeCost fork (evm.substate.accessedAddresses.insert (toAddressMasked a)) route +
      (extendMemory evm.memory.size [(i, isz), (o, osz)]).cost ≤ evm.gas) :
    -- The step succeeds and the frame goes on with a state `after`.
    ∃ after, callStep kind evm = .ok (.next after) ∧
      -- The code, its jump destinations and the message stay.
      after.code = evm.code ∧
      after.validJumpDestinations = evm.validJumpDestinations ∧
      after.message = evm.message ∧
      -- The frame goes on to the next opcode.
      after.pc = evm.pc + 1 ∧
      -- The frame pushes 0 in place of the operands.
      after.stack.val = 0 :: rest ∧
      -- The frame keeps its running flag, its error and its output.
      after.running = evm.running ∧
      after.error = evm.error ∧
      after.output = evm.output ∧
      -- The return data is empty.
      after.returnData = .empty ∧
      -- The frame grows its memory to cover the input and the output ranges.
      after.memory = memoryExtend evm.memory
        (extendMemory evm.memory.size [(i, isz), (o, osz)]).expandBy ∧
      -- The frame pays only that price, and gets back the gas that it would pass on.
      after.gas = evm.gas -
        (callBaseCost fork (AccessKind.of (toAddressMasked a) evm.substate.accessedAddresses) +
        routeCost fork (evm.substate.accessedAddresses.insert (toAddressMasked a)) route +
        (extendMemory evm.memory.size [(i, isz), (o, osz)]).cost) := by
  obtain ⟨stack, hstack, h⟩ := callStep_of_routes hfork hst hcode hroute follow rfl rfl rfl
  simp only at h
  generalize callBaseCost fork (AccessKind.of (toAddressMasked a) evm.substate.accessedAddresses) =
    cb at h hgas ⊢
  generalize routeCost fork (evm.substate.accessedAddresses.insert (toAddressMasked a)) route =
    dc at h hgas ⊢
  generalize extendMemory evm.memory.size [(i, isz), (o, osz)] = growth at h hgas ⊢
  have htw : Fork.tangerineWhistle ≤ fork := Nat.le_trans (by decide) hfork
  have hmx : maxMessageCallGas (evm.gas - growth.cost - (cb + dc)) ≤
      evm.gas - growth.cost - (cb + dc) := Nat.sub_le _ _
  have hcost : (messageCallGas fork 0 g.toNat evm.gas growth.cost (cb + dc)).cost =
      (messageCallGas fork 0 g.toNat evm.gas growth.cost (cb + dc)).subCall + (cb + dc) := by
    simp [messageCallGas, messageCallGasUsing]
  have hsub : (messageCallGas fork 0 g.toNat evm.gas growth.cost (cb + dc)).subCall ≤
      evm.gas - growth.cost - (cb + dc) := by
    simp only [messageCallGas, messageCallGasUsing, htw,
      show cb + dc + growth.cost ≤ evm.gas by omega]
    simp only [and_self, ↓reduceIte, Nat.add_zero]
    omega
  have c1 : ¬ evm.gas < cb + growth.cost := by omega
  have c2 : ¬ evm.gas < cb + growth.cost + dc := by omega
  have c3 : ¬ evm.gas <
      (messageCallGas fork 0 g.toNat evm.gas growth.cost (cb + dc)).cost + growth.cost := by omega
  simp only [c1, c2, c3, and_false, ↓reduceIte] at h
  generalize hf : finishCall (fork := fork) (Meter := Nat) kind _ _ _ _ _ _ = x at h
  cases x with
  | error e =>
    have hlen : stack.val.length ≠ STACK_LIMIT := by
      rw [hstack]
      have := evm.stack.property
      rw [hst] at this
      cases kind <;> simp [CallKind.sendsValue] at this <;> omega
    simp [finishCall, finishCallUsing, genericCall, skipCall, refillStateGas, GasMeter.refill,
      hdeep, pushWord, Stack.push, hlen, bind, Except.bind, pure, Except.pure, Functor.map,
      Except.map] at hf
  | ok r =>
    obtain ⟨after, stack', rfl, hst', rfl⟩ := finishCall_of_skip (.inr (by exact hdeep)) hf
    refine ⟨_, h, ?_⟩
    simp only [advance, hst', hstack, GasMeter.credit, GasMeter.refill, GasMeter.drain, true_and]
    omega

/-- A call step fails when the state lacks the code of its delegate, at any value it pops. -/
private theorem callStep_fails_of_missing_any_value
    -- The kind of the call is CALL, CALLCODE, DELEGATECALL or STATICCALL.
    {kind : CallKind}
    -- Take a meter of gas, of any kind.
    {Meter : Type} [GasMeter Meter]
    -- Take a frame, its operands, the rest of its stack and the code of the callee.
    {evm : Evm fork Meter} {g a v i isz o osz : U256} {rest : List U256} {calleeCode : ByteArray}
    -- `d` is the delegate, and `e` is the error of the state.
    {d : Address} {e : State.StateError}
    -- CALL and CALLCODE pop the value `v`, and DELEGATECALL and STATICCALL pop none.
    (hst : evm.stack.val =
      g :: a :: ((if kind.sendsValue then [v] else []) ++ i :: isz :: o :: osz :: rest))
    -- The code of the callee is in the state.
    (hcode : evm.state.getCode (evm.state.getAccount (toAddressMasked a)).codeHash = .ok calleeCode)
    -- The fork is Pectra or later, so the call follows an EIP-7702 delegation.
    (hpectra : .pectra ≤ fork)
    -- The code of the address delegates to `d`.
    (hdelegate : delegatedAddress calleeCode = some d)
    -- No precompile runs over the delegation at the address.
    (follow : precompileOverDelegation evm.message.txEnv (toAddressMasked a) = false)
    -- The state fails to give the code of `d`, with the error `e`.
    (hmissing : evm.state.getCode (evm.state.getAccount d).codeHash = .error e) :
    -- The step fails, or halts the frame with an error.
    StepFails (callStep kind evm) := by
  rcases evm with ⟨pc, ⟨l, hl⟩, memory, code, valid, gas, running, message, output, returnData,
    state, substate, error⟩
  simp only at hst
  subst hst
  simp only at hcode hmissing follow ⊢
  have hfork : Fork.berlin ≤ fork := Nat.le_trans (by decide) hpectra
  have hdel' : delegateOf message.txEnv (toAddressMasked a) calleeCode = some d := by
    rw [delegateOf_of_not_precompileOverDelegation follow]
    simp [hpectra, hdelegate]
  have hab : (EvmError.state e).aborts = true := rfl
  have hab' : EvmError.outOfGas.aborts = false := rfl
  -- From Glamsterdam, a check may come first: the step fails, or halts out of gas.
  by_cases hG : fork ≥ .glamsterdam
  · -- CALL with a nonzero value in a static frame fails right after its pops.
    by_cases hS : kind = .call ∧ message.isStatic = true ∧ v ≠ 0
    · obtain ⟨rfl, hS1, hS2⟩ := hS
      exact .inl ⟨_, callStep_of_static_value_of_glamsterdam
        (call := ⟨g, toAddressMasked a, v, i, isz, o, osz⟩) hG rfl hS1 hS2⟩
    have hS' : kind = .call → ¬(message.isStatic = true ∧ ¬v = 0#256) := fun hk h => hS ⟨hk, h⟩
    -- `V` is the price of the value that the call pops, or of 0.
    generalize hV : callValueCost fork (if kind.sendsValue then v else 0#256) = V
    by_cases hk1 : GasMeter.gasLeft gas <
        callBaseCost fork (AccessKind.of (toAddressMasked a) substate.accessedAddresses) + V +
        (extendMemory memory.size [(i, isz), (o, osz)]).cost
    · refine .inl ⟨.outOfGas, ?_⟩
      cases kind <;>
      simp only [CallKind.sendsValue, Bool.false_eq_true, ↓reduceIte] at hV <;>
      simp [callStep_eq, popCallOperands, popCallValue, CallKind.sendsValue, popWord, Stack.pop,
        bind, Except.bind, pure, Except.pure, accessAddress, hfork, checkGas, hG, hS', hV,
        hk1, throw, throwThe, MonadExceptOf.throw]
    · by_cases hk2 : GasMeter.gasLeft gas <
          callBaseCost fork (AccessKind.of (toAddressMasked a) substate.accessedAddresses) + V +
          (extendMemory memory.size [(i, isz), (o, osz)]).cost +
          accountAccessCost fork
            (AccessKind.of d (substate.accessedAddresses.insert (toAddressMasked a)))
      · refine .inr ?_
        cases kind <;>
        simp only [CallKind.sendsValue, Bool.false_eq_true, ↓reduceIte] at hV <;>
        simp [hab', callStep_eq, popCallOperands, popCallValue, CallKind.sendsValue, popWord,
          Stack.pop, bind, Except.bind, pure, Except.pure, accessAddress, hfork, checkGas, hG,
          hS', accessDelegation, bindDelegation, TransactionState.getAccountCode,
          recordAccountRead, hcode, hdel', Except.mapError, keepReads, hV, hk1, hk2,
          exceptionalHalt, throw, throwThe, MonadExceptOf.throw]
      · refine .inl ⟨.state e, ?_⟩
        cases kind <;>
        simp only [CallKind.sendsValue, Bool.false_eq_true, ↓reduceIte] at hV <;>
        simp [hab, callStep_eq, popCallOperands, popCallValue, CallKind.sendsValue, popWord,
          Stack.pop, bind, Except.bind, pure, Except.pure, accessAddress, hfork, checkGas, hG,
          hS', accessDelegation, bindDelegation, TransactionState.getAccountCode,
          recordAccountRead, hcode, hdel', hmissing, Except.mapError, keepReads, hV, hk1, hk2]
  · refine .inl ⟨.state e, ?_⟩
    cases kind <;>
    simp [hab, callStep_eq, popCallOperands, popCallValue, CallKind.sendsValue, popWord, Stack.pop,
      bind, Except.bind, pure, Except.pure, accessAddress, hfork, checkGas, hG, accessDelegation,
      bindDelegation, TransactionState.getAccountCode, recordAccountRead, hcode, hdel', hmissing,
      Except.mapError, keepReads]

/-- A call step with no value of its own fails when the state lacks the code of its delegate. -/
theorem callStep_fails_of_missing
    -- The kind of the call is CALL, CALLCODE, DELEGATECALL or STATICCALL.
    {kind : CallKind}
    -- Take a meter of gas, of any kind.
    {Meter : Type} [GasMeter Meter]
    -- Take a frame, its operands, the rest of its stack and the code of the callee.
    {evm : Evm fork Meter} {g a i isz o osz : U256} {rest : List U256} {calleeCode : ByteArray}
    -- `d` is the delegate, and `e` is the error of the state.
    {d : Address} {e : State.StateError}
    -- CALL and CALLCODE pop a value, here 0, and DELEGATECALL and STATICCALL pop none.
    (hst : evm.stack.val =
      g :: a :: ((if kind.sendsValue then [0] else []) ++ i :: isz :: o :: osz :: rest))
    -- The code of the callee is in the state.
    (hcode : evm.state.getCode (evm.state.getAccount (toAddressMasked a)).codeHash = .ok calleeCode)
    -- The fork is Pectra or later, so the call follows an EIP-7702 delegation.
    (hpectra : .pectra ≤ fork)
    -- The code of the address delegates to `d`.
    (hdelegate : delegatedAddress calleeCode = some d)
    -- No precompile runs over the delegation at the address.
    (follow : precompileOverDelegation evm.message.txEnv (toAddressMasked a) = false)
    -- The state fails to give the code of `d`, with the error `e`.
    (hmissing : evm.state.getCode (evm.state.getAccount d).codeHash = .error e) :
    -- The step fails, or halts the frame with an error.
    StepFails (callStep kind evm) :=
  callStep_fails_of_missing_any_value (v := 0) hst hcode hpectra hdelegate follow hmissing

/-- CALL or CALLCODE at any value fails, or halts, when the state lacks the code of its delegate. -/
theorem callStep_fails_of_missing_of_sendsValue
    -- The kind of the call is CALL or CALLCODE, which pop a value.
    {kind : CallKind} (hkind : kind.sendsValue = true)
    -- Take a meter of gas, of any kind.
    {Meter : Type} [GasMeter Meter]
    -- Take a frame, its operands, the rest of its stack and the code of the callee.
    {evm : Evm fork Meter} {g a v i isz o osz : U256} {rest : List U256} {calleeCode : ByteArray}
    -- `d` is the delegate, and `e` is the error of the state.
    {d : Address} {e : State.StateError}
    -- The stack holds the operands, with any value `v`, 0 included.
    (hst : evm.stack.val = g :: a :: v :: i :: isz :: o :: osz :: rest)
    -- The code of the callee is in the state.
    (hcode : evm.state.getCode (evm.state.getAccount (toAddressMasked a)).codeHash = .ok calleeCode)
    -- The fork is Pectra or later, so the call follows an EIP-7702 delegation.
    (hpectra : .pectra ≤ fork)
    -- The code of the address delegates to `d`.
    (hdelegate : delegatedAddress calleeCode = some d)
    -- No precompile runs over the delegation at the address.
    (follow : precompileOverDelegation evm.message.txEnv (toAddressMasked a) = false)
    -- The state fails to give the code of `d`, with the error `e`.
    (hmissing : evm.state.getCode (evm.state.getAccount d).codeHash = .error e) :
    -- The step fails, or halts the frame with an error.
    StepFails (callStep kind evm) :=
  callStep_fails_of_missing_any_value
    (by simpa only [hkind, ↓reduceIte, List.cons_append, List.nil_append] using hst)
    hcode hpectra hdelegate follow hmissing

/-- A call step fails under any meter when the state lacks the code at its address. -/
theorem callStep_fails_of_getCode_error
    -- The fork is Berlin or later, so the access of EIP-2929 is priced.
    (hfork : .berlin ≤ fork)
    -- The kind of the call is CALL, CALLCODE, DELEGATECALL or STATICCALL.
    {kind : CallKind}
    -- Take a meter of gas, of any kind.
    {Meter : Type} [GasMeter Meter]
    -- Take a frame, its operands and the rest of its stack.
    {evm : Evm fork Meter} {g a v i isz o osz : U256} {rest : List U256}
    -- `e` is the error of the state.
    {e : State.StateError}
    -- CALL and CALLCODE pop the value `v`, and DELEGATECALL and STATICCALL pop none.
    (hst : evm.stack.val =
      g :: a :: ((if kind.sendsValue then [v] else []) ++ i :: isz :: o :: osz :: rest))
    -- The state fails to give the code at the address, with the error `e`.
    (hcode : evm.state.getCode (evm.state.getAccount (toAddressMasked a)).codeHash = .error e) :
    -- The step fails, or halts the frame with an error.
    StepFails (callStep kind evm) := by
  rcases evm with ⟨pc, ⟨l, hl⟩, memory, code, valid, gas, running, message, output, returnData,
    state, substate, error⟩
  simp only at hst
  subst hst
  simp only at hcode ⊢
  have hab : (EvmError.state e).aborts = true := rfl
  -- From Glamsterdam, a check may come first, and the step fails out of gas.
  by_cases hG : fork ≥ .glamsterdam
  · -- CALL with a nonzero value in a static frame fails right after its pops.
    by_cases hS : kind = .call ∧ message.isStatic = true ∧ v ≠ 0
    · obtain ⟨rfl, hS1, hS2⟩ := hS
      exact .inl ⟨_, callStep_of_static_value_of_glamsterdam
        (call := ⟨g, toAddressMasked a, v, i, isz, o, osz⟩) hG rfl hS1 hS2⟩
    have hS' : kind = .call → ¬(message.isStatic = true ∧ ¬v = 0#256) := fun hk h => hS ⟨hk, h⟩
    -- `V` is the price of the value that the call pops, or of 0.
    generalize hV : callValueCost fork (if kind.sendsValue then v else 0#256) = V
    by_cases hk1 : GasMeter.gasLeft gas <
        callBaseCost fork (AccessKind.of (toAddressMasked a) substate.accessedAddresses) + V +
        (extendMemory memory.size [(i, isz), (o, osz)]).cost
    · refine .inl ⟨.outOfGas, ?_⟩
      cases kind <;>
      simp only [CallKind.sendsValue, Bool.false_eq_true, ↓reduceIte] at hV <;>
      simp [callStep_eq, popCallOperands, popCallValue, CallKind.sendsValue, popWord, Stack.pop,
        bind, Except.bind, pure, Except.pure, accessAddress, hfork, checkGas, hG, hS', hV,
        hk1, throw, throwThe, MonadExceptOf.throw]
    · refine .inl ⟨.state e, ?_⟩
      cases kind <;>
      simp only [CallKind.sendsValue, Bool.false_eq_true, ↓reduceIte] at hV <;>
      simp [hab, callStep_eq, popCallOperands, popCallValue, CallKind.sendsValue, popWord,
        Stack.pop, bind, Except.bind, pure, Except.pure, accessAddress, hfork, checkGas, hG,
        hS', accessDelegation, bindDelegation, TransactionState.getAccountCode,
        recordAccountRead, hcode, Except.mapError, keepReads, hV, hk1]
  -- Up to BPO5, the read of the code fails, and the failure aborts the step.
  · refine .inl ⟨.state e, ?_⟩
    cases kind <;>
    simp [hab, callStep_eq, popCallOperands, popCallValue, CallKind.sendsValue, popWord, Stack.pop,
      bind, Except.bind, pure, Except.pure, accessAddress, hfork, checkGas, hG, accessDelegation,
      bindDelegation, TransactionState.getAccountCode, recordAccountRead, hcode,
      Except.mapError, keepReads]

end EthLib.Execution.Evm.Logic
