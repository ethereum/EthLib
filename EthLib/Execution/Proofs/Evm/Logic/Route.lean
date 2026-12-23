module

public import EthLib.Execution.Proofs.Evm.Logic.FailsOn
public import EthLib.Execution.Proofs.Evm.Logic.Rules
public import EthLib.Execution.Proofs.Evm.Call.Instructions
public import EthLib.Execution.Proofs.Evm.Gas.CallGas

/-!
# Proofs: the route of a call to the code that it runs

A call runs the code of the account at its address.

From Pectra, that code may be a delegation indicator of EIP-7702, to a delegate.

The call then runs the code of the delegate instead.

A route names the code that the call runs.

The rule here covers a call that sends no value of its own, of every kind, along either route.

It holds at every fork from Berlin, with one counter of gas.

Sources: [EIP-150][eip150], [EIP-2929][eip2929], [EIP-7702][eip7702] and [EIP-8038][eip8038].

[eip150]: https://eips.ethereum.org/EIPS/eip-150#specification
[eip2929]: https://eips.ethereum.org/EIPS/eip-2929#specification
[eip7702]: https://eips.ethereum.org/EIPS/eip-7702#delegation-indicator
[eip8038]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8038.md#parameters
-/

@[expose] public section

namespace EthLib.Execution.Evm.Logic

open EthLib.Base (Fork U256 Address toAddressMasked)
open GasCosts
open EthLib.Execution.State (TransactionState)

variable {fork : Fork}

/-! ## The route of a call -/

/-- The code that a call runs.

`none` is the code of the address itself.

A delegate `d` and a code `c` mean that the call runs `c`, the code of `d`. -/
abbrev Route := Option (Address × ByteArray)

/-- Whether a route is that of a call to an account with the code `c`, in the state `state`.

Before Pectra, or when `c` is no delegation indicator, the route is the code of the address.

From Pectra, when `c` delegates to `d`, the route is `d` with the code that `state` holds for it. -/
def Routes (fork : Fork) (state : State.TransactionState) (c : ByteArray) : Route → Prop
  | none => .pectra ≤ fork → delegatedAddress fork c = none
  -- When `c` delegates to `d`, the call runs the code of `d` instead.
  --
  -- It follows one delegation only, even when the delegate has an indicator too.
  | some (d, c') => .pectra ≤ fork ∧ delegatedAddress fork c = some d ∧
      state.getCode (state.getAccount d).codeHash = .ok c'

/-- The account whose code the call runs, for a call to `address`. -/
def routeAddr (address : Address) : Route → Address
  | none => address
  | some (d, _) => d

/-- The code that the call runs, for a call to an account with the code `c`. -/
def routeCode (c : ByteArray) : Route → ByteArray
  | none => c
  | some (_, c') => c'

/-- The price of the route: 0, or the access to the delegate, cold or warm by EIP-2929.

The access is cold when the delegate is not in the accessed addresses `accessed`. -/
def routeCost (fork : Fork) (accessed : Std.ExtTreeSet Address) : Route → Nat
  | none => 0
  | some (d, _) => accountAccessCost fork (AccessKind.of d accessed)

/-- The state once the call follows the route, with the read of the delegate recorded. -/
def routeState (state : State.TransactionState) : Route → State.TransactionState
  | none => state
  | some (d, _) => state.recordAccountRead d

/-- The substate once the call follows the route, with the delegate accessed. -/
def routeSub (substate : Substate) : Route → Substate
  | none => substate
  | some (d, _) => { substate with accessedAddresses := substate.accessedAddresses.insert d }

/-- The route depends on the state only through the code that the state holds at each address. -/
theorem Routes.congr {state state' : State.TransactionState} {c : ByteArray} {route : Route}
    (hcode : ∀ a, state'.getCode (state'.getAccount a).codeHash =
      state.getCode (state.getAccount a).codeHash)
    (h : Routes fork state c route) : Routes fork state' c route := by
  rcases route with _ | ⟨d, c'⟩
  · exact h
  · exact ⟨h.1, h.2.1, (hcode d).trans h.2.2⟩

/-- The route does not depend on the reads that the state records. -/
theorem Routes.recordAccountRead {state : State.TransactionState} {address : Address}
    {c : ByteArray} {route : Route} (h : Routes fork state c route) :
    Routes fork (state.recordAccountRead address) c route :=
  h.congr fun _ => rfl

/-- Following a route keeps every account, since a read changes no account. -/
@[simp] theorem getAccount_routeState (state : State.TransactionState) (route : Route)
    (address : Address) :
    (routeState state route).getAccount address = state.getAccount address := by
  cases route <;> simp [routeState]

/-- Following a route keeps whether each account is alive. -/
@[simp] theorem isAccountAlive_routeState (state : State.TransactionState) (route : Route)
    (address : Address) :
    (routeState state route).isAccountAlive address = state.isAccountAlive address := by
  cases route <;> simp [routeState]

/-- A call along a route reads and accesses the delegate of the route, if any, under any meter.

From Glamsterdam, the access fails if the gas left cannot pay the prior price and the delegate's.
-/
theorem accessDelegation_of_routes_meter {Meter : Type} [GasMeter Meter]
    -- The frame, the address of the call, the price known before the delegate, the code, its route.
    {evm : Evm fork Meter} {address : Address} {known : Nat} {calleeCode : ByteArray}
    {route : Route}
    -- The account at the address holds the code `calleeCode`.
    (hcode : evm.state.getCode (evm.state.getAccount address).codeHash = .ok calleeCode)
    -- The call to an account with that code follows `route`.
    (hroute : Routes fork evm.state calleeCode route)
    -- From Hegotá, a call to a protocol verifier follows no delegation, by EIP-8141.
    (hverifier : route.isSome → isProtocolVerifier fork address = false) :
    -- The access fails from Glamsterdam when the gas is short, and otherwise follows the route.
    accessDelegation evm address known =
      -- From Glamsterdam, a delegate fails it when the gas cannot cover the known and route prices.
      if route.isSome ∧ fork ≥ .glamsterdam ∧ GasMeter.gasLeft evm.gas <
          known + routeCost fork evm.substate.accessedAddresses route then
        .error .outOfGas
      -- Otherwise the callee runs the code of the route, at the price of the route.
      else .ok
        ({ codeAddress := routeAddr address route, code := routeCode calleeCode route,
           delegated := route.isSome,
           accessCost := routeCost fork evm.substate.accessedAddresses route },
          -- The frame records the read of the delegate and accesses it.
          { evm with
            state := routeState evm.state route, substate := routeSub evm.substate route }) := by
  rcases route with _ | ⟨d, dCode⟩
  · have hdel : (if Fork.pectra ≤ fork ∧ isProtocolVerifier fork address = false
        then delegatedAddress fork calleeCode else none) = none := by
      split
      · exact hroute (‹_ ∧ _›).1
      · rfl
    simp [accessDelegation, bindDelegation, TransactionState.getAccountCode, hcode, hdel,
      Except.mapError, bind, Except.bind, pure, Except.pure, routeAddr, routeCode, routeState,
      routeSub, routeCost]
  · obtain ⟨hpec, hdel, hdcode⟩ := hroute
    -- A delegation exists only from Pectra, so the access of EIP-2929 is priced.
    have hfork : Fork.berlin ≤ fork := Nat.le_trans (by decide) hpec
    have hdel' : (if Fork.pectra ≤ fork ∧ isProtocolVerifier fork address = false
        then delegatedAddress fork calleeCode else none) = some d := by
      simp [hpec, hdel, hverifier rfl]
    simp [accessDelegation, bindDelegation, TransactionState.getAccountCode, hcode, hdel',
      Except.mapError, bind, Except.bind, pure, Except.pure, routeAddr, routeCode, routeState,
      routeSub, routeCost, accessAddress, hfork, checkGas, recordAccountRead, hdcode]
    by_cases hc : Fork.glamsterdam ≤ fork ∧ GasMeter.gasLeft evm.gas < known +
        accountAccessCost fork (AccessKind.of d evm.substate.accessedAddresses) <;>
      simp only [hc, ↓reduceIte]
    rfl

/-- A call along a route reads and accesses the delegate of the route, if any, and runs its code.

From Glamsterdam, the access fails if the gas cannot pay the prior price and the delegate's access.
-/
theorem accessDelegation_of_routes
    -- The frame, the address of the call, the price known before the delegate, the code, its route.
    {evm : Evm fork Nat} {address : Address} {known : Nat} {calleeCode : ByteArray}
    {route : Route}
    -- The account at the address holds the code `calleeCode`.
    (hcode : evm.state.getCode (evm.state.getAccount address).codeHash = .ok calleeCode)
    -- The call to an account with that code follows `route`.
    (hroute : Routes fork evm.state calleeCode route)
    -- From Hegotá, a call to a protocol verifier follows no delegation, by EIP-8141.
    (hverifier : route.isSome → isProtocolVerifier fork address = false) :
    -- The access fails from Glamsterdam when the gas is short, and otherwise follows the route.
    accessDelegation evm address known =
      -- From Glamsterdam, a delegate fails it when the gas cannot cover the known and route prices.
      if route.isSome ∧ fork ≥ .glamsterdam ∧
          evm.gas < known + routeCost fork evm.substate.accessedAddresses route then
        .error .outOfGas
      -- Otherwise the callee runs the code of the route, at the price of the route.
      else .ok
        ({ codeAddress := routeAddr address route, code := routeCode calleeCode route,
           delegated := route.isSome,
           accessCost := routeCost fork evm.substate.accessedAddresses route },
          -- The frame records the read of the delegate and accesses it.
          { evm with
            state := routeState evm.state route, substate := routeSub evm.substate route }) :=
  -- The gas left of one counter is the counter itself.
  accessDelegation_of_routes_meter hcode hroute hverifier

/-! ## The step of a call along a route -/

/-- The step of a call that sends no value of its own, along a route, up to its checks of gas. -/
theorem callStep_of_routes
    -- The fork is Berlin or later, so the access of EIP-2929 is priced.
    (hfork : .berlin ≤ fork)
    -- The kind of call, the frame, the operands, the code of the callee, its route and prices.
    {kind : CallKind} {evm : Evm fork Nat} {g a i isz o osz : U256} {rest : List U256}
    {calleeCode : ByteArray} {route : Route} {cb dc : Nat} {growth : ExtendMemory}
    -- The stack holds the gas, the address, a zero value for CALL and CALLCODE, and the ranges.
    (hst : evm.stack.val =
      g :: a :: ((if kind.sendsValue then [0] else []) ++ i :: isz :: o :: osz :: rest))
    -- The account at the address holds the code `calleeCode`.
    (hcode : evm.state.getCode (evm.state.getAccount (toAddressMasked a)).codeHash = .ok calleeCode)
    -- The call to an account with that code follows `route`.
    (hroute : Routes fork evm.state calleeCode route)
    -- The call pays `cb` for the access to the address.
    (hcb : callBaseCost fork
      (AccessKind.of (toAddressMasked a) evm.substate.accessedAddresses) = cb)
    -- It pays `dc` for the route.
    (hdc : routeCost fork (evm.substate.accessedAddresses.insert (toAddressMasked a)) route = dc)
    -- It pays `growth` for memory.
    (hgrowth : extendMemory evm.memory.size [(i, isz), (o, osz)] = growth)
    -- From Hegotá, a call to a protocol verifier follows no delegation, by EIP-8141.
    (hverifier : route.isSome → isProtocolVerifier fork (toAddressMasked a) = false)
    -- A pure frame calls only an allowed precompile, by EIP-8141, or the step halts.
    (hpure : evm.message.txEnv.pure = true → pureCallee fork (toAddressMasked a) = true) :
    -- Some stack holds `rest`, the stack once the operands are popped.
    ∃ stack : Stack, stack.val = rest ∧
      -- The frame `read` has that stack, and has read and accessed the address.
      let read := { evm with
        stack, state := evm.state.recordAccountRead (toAddressMasked a)
        substate := { evm.substate with
          accessedAddresses := evm.substate.accessedAddresses.insert (toAddressMasked a) } }
      -- The frame `pre` then follows the route, and reads and accesses any delegate.
      let pre := { read with
        state := routeState read.state route, substate := routeSub read.substate route }
      -- The charge of the call is the gas passed on, the access and the route, with no value.
      let callGas := messageCallGas fork 0 g.toNat evm.gas growth.cost (cb + dc)
      -- The step of the call gives one of four results, by the gas of the frame.
      callStep kind evm =
        -- From Glamsterdam, the step fails when the gas is below the access and the growth.
        if fork ≥ .glamsterdam ∧ evm.gas < cb + growth.cost then .error .outOfGas
        -- Then, from Glamsterdam, gas below the route too halts the frame with the address read.
        else if fork ≥ .glamsterdam ∧ evm.gas < cb + growth.cost + dc then
          .ok (.next (exceptionalHalt read .outOfGas))
        -- Below the charge of the call and the growth, the frame halts with the reads of the route.
        else if evm.gas < callGas.cost + growth.cost then
          .ok (.next (exceptionalHalt pre .outOfGas))
        -- Otherwise the frame pays the charge, and the step finishes the call along the route.
        else keepReads pre .next (finishCall kind ⟨g, toAddressMasked a, 0, i, isz, o, osz⟩
          ⟨routeAddr (toAddressMasked a) route, routeCode calleeCode route, route.isSome, dc⟩
          callGas.subCall 0 growth.expandBy
          { pre with gas := evm.gas - (callGas.cost + growth.cost) }) := by
  obtain ⟨stack, hstack, hpop⟩ : ∃ stack : Stack, stack.val = rest ∧
      popCallOperands kind evm =
        .ok (⟨g, toAddressMasked a, 0, i, isz, o, osz⟩, { evm with stack }) := by
    rcases evm with ⟨pc, ⟨l, hl⟩, memory, code, valid, gas, running, message, output, returnData,
      state, substate, error⟩
    simp only at hst
    subst hst
    cases kind <;> exact ⟨_, rfl, rfl⟩
  refine ⟨stack, hstack, ?_⟩
  have himpure : ¬(evm.message.txEnv.pure = true ∧
      (!pureCallee fork (toAddressMasked a)) = true) := fun ⟨hp, hc⟩ => by
    simp [hpure hp] at hc
  simp only [callStep_eq, hpop, bind, Except.bind, ne_eq, not_true_eq_false, and_false, ite_false,
    himpure,
    accessAddress, ge_iff_le, hfork, ite_true, hcb, hgrowth, callValueCost, checkGas,
    recordAccountRead, GasMeter.gasLeft, Nat.add_zero]
  have htw : Fork.tangerineWhistle ≤ fork := Nat.le_trans (by decide) hfork
  have hsd : Fork.spuriousDragon ≤ fork := Nat.le_trans (by decide) hfork
  have hacc : ∀ e : Evm fork Nat, e.state = evm.state.recordAccountRead (toAddressMasked a) →
      e.substate.accessedAddresses = evm.substate.accessedAddresses.insert (toAddressMasked a) →
      e.gas = evm.gas → ¬ (fork ≥ .glamsterdam ∧ evm.gas < cb + growth.cost) →
      accessDelegation e (toAddressMasked a) (cb + growth.cost) =
        if fork ≥ .glamsterdam ∧ evm.gas < cb + growth.cost + dc then .error .outOfGas
        else .ok
          (⟨routeAddr (toAddressMasked a) route, routeCode calleeCode route, route.isSome, dc⟩,
            { e with
              state := routeState e.state route
              substate := routeSub e.substate route }) := by
    intro e hs hsub hg hk1
    rw [accessDelegation_of_routes (by rw [hs]; simpa using hcode)
      (by rw [hs]; exact hroute.recordAccountRead) hverifier, hsub, hdc, hg]
    rcases route with _ | ⟨d, dCode⟩
    · simp only [routeCost] at hdc
      subst hdc
      simp [hk1]
    · simp
  have hpay : ∀ e : Evm fork Nat, e.gas = evm.gas →
      ¬ (fork ≥ .glamsterdam ∧ evm.gas < cb + growth.cost + dc) →
      payCall kind ⟨g, toAddressMasked a, 0, i, isz, o, osz⟩ growth.cost (cb + dc) 0 e =
        if evm.gas < (messageCallGas fork 0 g.toNat evm.gas growth.cost (cb + dc)).cost +
            growth.cost then .error .outOfGas
        else .ok ((messageCallGas fork 0 g.toNat evm.gas growth.cost (cb + dc)).subCall,
          { e with gas := evm.gas - ((messageCallGas fork 0 g.toNat evm.gas growth.cost
            (cb + dc)).cost + growth.cost) }) := by
    intro e hg hk2
    simp only [payCall_eq]
    by_cases hc : fork ≥ .glamsterdam ∧ kind = .call
    · have h0 : cb + dc + growth.cost ≤ evm.gas :=
        Nat.le_of_not_lt fun h => hk2 ⟨hc.1, by omega⟩
      have hx : evm.gas - growth.cost - (cb + dc) = evm.gas - (cb + dc + growth.cost) := by omega
      have hmx : maxMessageCallGas (evm.gas - (cb + dc + growth.cost)) ≤
          evm.gas - (cb + dc + growth.cost) := Nat.sub_le _ _
      have h1 : ¬ evm.gas - (cb + dc + growth.cost) <
          min g.toNat (maxMessageCallGas (evm.gas - (cb + dc + growth.cost))) := by omega
      have h2 : ¬ evm.gas < min g.toNat (maxMessageCallGas (evm.gas - (cb + dc + growth.cost))) +
          (cb + dc) + growth.cost := by omega
      have h3 : evm.gas - (cb + dc + growth.cost) -
          min g.toNat (maxMessageCallGas (evm.gas - (cb + dc + growth.cost))) = evm.gas -
          (min g.toNat (maxMessageCallGas (evm.gas - (cb + dc + growth.cost))) + (cb + dc) +
            growth.cost) := by omega
      simp [hc, chargeGas, GasMeter.charge, chargeStateGas, GasMeter.chargeState,
        messageCallGas, messageCallGasUsing, GasMeter.gasLeft, hg, bind, Except.bind,
        pure, Except.pure, htw, hx, Nat.not_lt.mpr h0,
        h0, h1, h2, h3]
    · simp only [hc, ↓reduceIte, chargeGas, GasMeter.charge, GasMeter.gasLeft, hg, bind,
        Except.bind, pure, Except.pure]
      by_cases h : evm.gas <
          (messageCallGas fork 0 g.toNat evm.gas growth.cost (cb + dc)).cost + growth.cost <;>
        simp only [h, ↓reduceIte]
  have hextra : ∀ st : State.TransactionState, callExtraGas fork kind st
      ⟨g, toAddressMasked a, 0, i, isz, o, osz⟩
      (AccessKind.of (toAddressMasked a) evm.substate.accessedAddresses)
      ⟨routeAddr (toAddressMasked a) route, routeCode calleeCode route, route.isSome, dc⟩ =
      cb + dc := by
    intro st
    simp [callExtraGas, callNewAccountExecutionGas, callNewAccountCost,
      callValueCost, hsd, ← hcb]
  have hnew : ∀ st : State.TransactionState,
      callNewAccountStateGas fork kind st ⟨g, toAddressMasked a, 0, i, isz, o, osz⟩ = 0 := by
    intro st
    simp [callNewAccountStateGas]
  by_cases hk1 : Fork.glamsterdam ≤ fork ∧ evm.gas < cb + growth.cost
  · simp only [hk1]
    rfl
  simp only [hk1, ↓reduceIte, pure, Except.pure]
  rw [hacc _ ?_ ?_ ?_ hk1]
  rotate_left
  · rfl
  · rfl
  · rfl
  by_cases hk2 : Fork.glamsterdam ≤ fork ∧ evm.gas < cb + growth.cost + dc
  · simp only [hk2]
    rfl
  simp only [hk2, ↓reduceIte, hextra, hnew]
  rw [hpay _ ?_ hk2]
  rotate_left
  · rfl
  by_cases hk3 : evm.gas <
      (messageCallGas fork 0 g.toNat evm.gas growth.cost (cb + dc)).cost + growth.cost
  · simp only [hk3, ↓reduceIte]
    rfl
  simp only [hk3, ↓reduceIte]
  generalize finishCall (fork := fork) (Meter := Nat) kind _ _ _ _ _ _ = x
  cases x with
  | error e => by_cases h : e.aborts <;> simp [keepReads, h]
  | ok r => rfl

/-- The frame `caller` and the message `msg` of a call that sends no value of its own.

The call is of kind `kind`, to `to`, along the route `route` to the code `calleeCode`.

Before the step, the frame has the message `message`, memory, gas, state and substate.

The call asks for `asked` gas, with the input and output ranges `(i, isz)` and `(o, osz)`. -/
def CallSends (kind : CallKind) (message : Message fork) (memory : ByteArray) (gas : Nat)
    (state : State.TransactionState) (substate : Substate) (asked to i isz o osz : U256)
    (calleeCode : ByteArray) (route : Route) (caller : Evm fork Nat) (msg : Message fork) :
    Prop :=
  -- The caller has recorded the reads of `to`, of the delegate, and of its own account.
  caller.state = (routeState (state.recordAccountRead (toAddressMasked to)) route).recordAccountRead
      message.currentTarget ∧
    -- It has accessed `to` and the delegate.
    caller.substate = routeSub { substate with
      accessedAddresses := substate.accessedAddresses.insert (toAddressMasked to) } route ∧
    -- The message gets the gas it asks for, at most all but one 64th of the gas left.
    --
    -- The gas left is what remains after the access, the route and the growth of memory.
    msg.gas = (messageCallGas fork 0 asked.toNat gas
      (extendMemory memory.size [(i, isz), (o, osz)]).cost
      (callBaseCost fork (AccessKind.of (toAddressMasked to) substate.accessedAddresses) +
        routeCost fork (substate.accessedAddresses.insert (toAddressMasked to)) route)).subCall ∧
    -- It gets no reservoir, since the meter has one counter.
    msg.reservoir = 0 ∧
    -- DELEGATECALL keeps the sender of the current message.
    msg.caller = (if kind = .delegatecall then message.caller else message.currentTarget) ∧
    -- CALL and STATICCALL run on `to`, and CALLCODE and DELEGATECALL on the current account.
    --
    -- A delegation keeps the address of the call as the current target.
    msg.currentTarget = (if kind = .call ∨ kind = .staticcall then toAddressMasked to
      else message.currentTarget) ∧
    msg.target = some (if kind = .call ∨ kind = .staticcall then toAddressMasked to
      else message.currentTarget) ∧
    -- The message runs the code of the route, with the address of the route as its code address.
    msg.codeAddress = some (routeAddr (toAddressMasked to) route) ∧
    -- It runs no precompile when the route is a delegate.
    msg.code = routeCode calleeCode route ∧ msg.disablePrecompiles = route.isSome ∧
    msg.calldata = memoryReadBytes (memoryExtend memory
      (extendMemory memory.size [(i, isz), (o, osz)]).expandBy) i.toNat isz.toNat ∧
    -- DELEGATECALL also keeps the value of the current message, and moves no value.
    msg.value = (if kind = .delegatecall then message.value else 0) ∧
    msg.shouldTransferValue = (kind != .delegatecall) ∧
    -- The message is static for STATICCALL, and otherwise when the frame is.
    msg.depth = message.depth + 1 ∧ msg.isStatic = (kind == .staticcall || message.isStatic) ∧
    -- It keeps the block and the transaction of the current message.
    msg.blockEnv = message.blockEnv ∧ msg.txEnv = message.txEnv

/-- The step of a call that sends no value of its own sends a message along a route. -/
theorem callStep_child_of_routes
    -- The fork is Berlin or later, so the access of EIP-2929 is priced.
    (hfork : .berlin ≤ fork)
    -- The kind of call, the frame, the operands, the code of the callee and its route.
    {kind : CallKind}
    {evm : Evm fork Nat} {g a i isz o osz : U256} {rest : List U256} {calleeCode : ByteArray}
    {route : Route}
    -- CALL and CALLCODE pop a value, here 0, and DELEGATECALL and STATICCALL pop none.
    (hst : evm.stack.val =
      g :: a :: ((if kind.sendsValue then [0] else []) ++ i :: isz :: o :: osz :: rest))
    -- The account at the address holds the code `calleeCode`.
    (hcode : evm.state.getCode (evm.state.getAccount (toAddressMasked a)).codeHash = .ok calleeCode)
    -- The call to an account with that code follows `route`.
    (hroute : Routes fork evm.state calleeCode route)
    -- The depth of the message, one more than that of the frame, is at most `STACK_DEPTH_LIMIT`.
    (hdepth : evm.message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The gas covers the access to the address, the route and the growth of memory.
    (hgas : callBaseCost fork (AccessKind.of (toAddressMasked a) evm.substate.accessedAddresses) +
      routeCost fork (evm.substate.accessedAddresses.insert (toAddressMasked a)) route +
      (extendMemory evm.memory.size [(i, isz), (o, osz)]).cost ≤ evm.gas)
    -- From Hegotá, a call to a protocol verifier follows no delegation, by EIP-8141.
    (hverifier : route.isSome → isProtocolVerifier fork (toAddressMasked a) = false)
    -- A pure frame calls only an allowed precompile, by EIP-8141, or the step halts.
    (hpure : evm.message.txEnv.pure = true → pureCallee fork (toAddressMasked a) = true) :
    -- Some stack holds `rest`, the stack once the operands are popped.
    ∃ stack : Stack, stack.val = rest ∧
      -- The growth of memory covers the input range and the output range.
      let growth := extendMemory evm.memory.size [(i, isz), (o, osz)]
      -- The accessed addresses gain the address.
      let accessed := evm.substate.accessedAddresses.insert (toAddressMasked a)
      -- The route costs `dc`, once the address is accessed.
      let dc := routeCost fork accessed route
      -- The charge of the call is the gas passed on, the access and the route, with no value.
      let callGas := messageCallGas fork 0 g.toNat evm.gas growth.cost
        (callBaseCost fork (AccessKind.of (toAddressMasked a) evm.substate.accessedAddresses) + dc)
      -- The calling frame `caller` is the frame after the payment, as it waits for its message.
      let caller := callerFrame
        { evm with
          -- The frame pops the operands.
          stack
          -- It pays the access, the route, the growth of memory, and the gas it passes on.
          gas := evm.gas - (callGas.cost + growth.cost)
          -- It records the read of the address, and follows the route.
          state := routeState (evm.state.recordAccountRead (toAddressMasked a)) route
          -- It accesses the address.
          substate := routeSub { evm.substate with accessedAddresses := accessed } route }
        growth.expandBy
      -- The step hands `caller` and the message that every call builds to the runner.
      callStep kind evm = .ok (.child caller
        -- The message carries the operands with no value.
        (callMessage kind ⟨g, toAddressMasked a, 0, i, isz, o, osz⟩
          -- The callee holds the route's account and code, its delegation flag, and its price `dc`.
          ⟨routeAddr (toAddressMasked a) route, routeCode calleeCode route, route.isSome, dc⟩
          -- The message gets the gas it asks for, at most all but one 64th of the gas left.
          callGas.subCall 0 caller)
        -- The caller resumes when the message ends, with `o` and `osz` as its output range.
        (resumeCall fork caller 0 o osz)) := by
  obtain ⟨stack, hstack, h⟩ := callStep_of_routes hfork hst hcode hroute rfl rfl rfl
    hverifier hpure
  refine ⟨stack, hstack, ?_⟩
  simp only at h ⊢
  generalize callBaseCost fork (AccessKind.of (toAddressMasked a) evm.substate.accessedAddresses) =
    cb at h hgas ⊢
  generalize routeCost fork (evm.substate.accessedAddresses.insert (toAddressMasked a)) route =
    dc at h hgas ⊢
  generalize extendMemory evm.memory.size [(i, isz), (o, osz)] = growth at h hgas ⊢
  have htw : Fork.tangerineWhistle ≤ fork := Nat.le_trans (by decide) hfork
  have hmx : maxMessageCallGas (evm.gas - growth.cost - (cb + dc)) ≤
      evm.gas - growth.cost - (cb + dc) := Nat.sub_le _ _
  have hcost : (messageCallGas fork 0 g.toNat evm.gas growth.cost (cb + dc)).cost =
      min g.toNat (maxMessageCallGas (evm.gas - growth.cost - (cb + dc))) + (cb + dc) := by
    simp [messageCallGas, messageCallGasUsing, htw, show cb + dc + growth.cost ≤ evm.gas by omega]
  have c1 : ¬ (fork ≥ .glamsterdam ∧ evm.gas < cb + growth.cost) := by omega
  have c2 : ¬ (fork ≥ .glamsterdam ∧ evm.gas < cb + growth.cost + dc) := by omega
  have c3 : ¬ evm.gas <
      (messageCallGas fork 0 g.toNat evm.gas growth.cost (cb + dc)).cost + growth.cost := by omega
  simp only [h, c1, c2, c3, ↓reduceIte, finishCall, finishCallUsing, genericCall, keepReads,
    message_callerFrame,
    ne_eq, not_true_eq_false, and_false, Nat.not_lt.mpr hdepth]
  rfl

/-! ## The rule of a call along a route -/

/-- A caller with room on its stack resumes from every frame that ends its message. -/
theorem resumeCall_eq {caller child : Evm fork Nat} {o osz : U256}
    -- The stack of the caller holds fewer than `STACK_LIMIT` words.
    (hlen : caller.stack.val.length < STACK_LIMIT) :
    -- The caller resumes from the frame `child` with a frame `after`.
    ∃ after, resumeCall fork caller 0 o osz child = .ok after ∧
      -- The code and its jump destinations stay.
      after.code = caller.code ∧ after.validJumpDestinations = caller.validJumpDestinations ∧
      -- The message stays.
      after.message = caller.message ∧
      -- The counter moves to the next instruction.
      after.pc = caller.pc + 1 ∧
      -- It pushes 1 for a frame with no error and 0 otherwise.
      after.stack.val = (if child.error.isNone then 1 else 0) :: caller.stack.val ∧
      -- It writes the start of the output at `o`, as many bytes as both output and range hold.
      after.memory = memoryWrite caller.memory o.toNat
        (child.output.extract 0 (min osz.toNat child.output.size)) ∧
      -- It gets back the gas of the frame.
      after.gas = caller.gas + child.gas ∧
      -- The caller keeps its running flag and its error.
      after.running = caller.running ∧ after.error = caller.error ∧
      -- The caller keeps its own output.
      after.output = caller.output ∧
      -- The state is that of the caller once it takes in the frame.
      after.state = (incorporateChild fork caller child).state ∧
      -- The substate is that of the caller once it takes in the frame.
      after.substate = (incorporateChild fork caller child).substate ∧
      -- The return data is the output of the frame.
      after.returnData = child.output := by
  have hne : caller.stack.val.length ≠ STACK_LIMIT := Nat.ne_of_lt hlen
  unfold resumeCall incorporateChild
  split <;>
    simp [pushWord, Stack.push, bind, Except.bind, pure, Except.pure, advance, refillStateGas,
      GasMeter.refill, GasMeter.absorb, *]


variable {code : ByteArray} {message : Message fork} {pc : Nat} {memory : ByteArray} {gas : Nat}
  {state : State.TransactionState} {substate : Substate} {returnData : ByteArray}

/-- A call that sends no value of its own, to `to`, along the route `route`. -/
theorem callKindRoute
    -- The fork is Berlin or later, so the access of EIP-2929 is priced.
    (hfork : .berlin ≤ fork)
    -- The kind of call, the opcode, the assumption on callees, the operands, the code and route.
    {kind : CallKind} {byte : UInt8} {op : Op}
    {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    {asked to inputStart inputSize outputStart outputSize : U256} {rest : List U256}
    {calleeCode : ByteArray} {route : Route}
    -- The program counter is inside the code.
    (hlt : pc < code.size)
    -- The code holds `byte` at the program counter.
    (hbyte : code[pc] = byte)
    -- The byte decodes to the opcode `op` at this fork.
    (decoded : Op.ofByte fork byte = some op)
    -- The opcode is not among the instructions that send no message.
    (hnone : instruction (Meter := Nat) fork op = none)
    -- The opcode at the program counter runs the step of a call of kind `kind`.
    (hrun : messageInstruction (Meter := Nat) fork op = some (callStep kind))
    -- The state holds the code `calleeCode` for `to`.
    (hcode : state.getCode (state.getAccount (toAddressMasked to)).codeHash = .ok calleeCode)
    -- The route leads from that code to the code that runs, and covers calls with no delegation.
    (hroute : Routes fork state calleeCode route)
    -- The depth of the message, one more than that of the frame, is at most `STACK_DEPTH_LIMIT`.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The gas covers the access to `to`, the price of the route, and the growth of memory.
    (hgas : callBaseCost fork (AccessKind.of (toAddressMasked to) substate.accessedAddresses) +
      routeCost fork (substate.accessedAddresses.insert (toAddressMasked to)) route +
      (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost ≤
        gas)
    -- From Hegotá, a call to a protocol verifier follows no delegation, by EIP-8141.
    (hverifier : route.isSome → isProtocolVerifier fork (toAddressMasked to) = false)
    -- A pure frame runs only an admitted opcode, and calls only an allowed precompile, by EIP-8141.
    (hpure : message.txEnv.pure = true →
      op.pureAdmitted = true ∧ pureCallee fork (toAddressMasked to) = true) :
    -- Under every runner whose frames meet the assumption `callee`, the call runs as below.
    HoareOn fork callee
      -- The call sends one message; the runner may fail on it with any error, ending the run.
      (CallSends kind message memory gas state substate asked to inputStart inputSize outputStart
        outputSize calleeCode route)
      -- The frame at `pc` holds the operands, with a value of 0 only for CALL and CALLCODE.
      (At code message pc (asked :: to :: ((if kind.sendsValue then [0] else []) ++
          inputStart :: inputSize :: outputStart :: outputSize :: rest))
        memory gas state substate returnData)
      -- Otherwise the rule holds for every frame that ends the message and meets the assumption.
      fun after => ∃ caller msg child,
        CallSends kind message memory gas state substate asked to inputStart inputSize outputStart
          outputSize calleeCode route caller msg ∧
        -- The frame `child` meets the assumption, and holds at most the gas of the message.
        callee caller msg child ∧ child.gas ≤ msg.gas ∧
        -- The caller goes on at `pc + 1`, pushing 1 when the callee ends with no error, else 0.
        At code message (pc + 1) ((if child.error.isNone then 1 else 0) :: rest)
          -- Memory grows for both ranges, and keeps each byte that the write below does not reach.
          (memoryWrite (memoryExtend memory
            (extendMemory memory.size
              [(inputStart, inputSize), (outputStart, outputSize)]).expandBy)
            -- It writes the start of the output at the output range, as many bytes as both hold.
            outputStart.toNat (child.output.extract 0 (min outputSize.toNat child.output.size)))
          -- The caller pays the charge of the call and the growth of memory.
          (gas - ((messageCallGas fork 0 asked.toNat gas
            (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost
            -- From Glamsterdam a cold access costs 3000, not 2600, by EIP-8038.
            --
            -- The rule pays it.
            (callBaseCost fork (AccessKind.of (toAddressMasked to) substate.accessedAddresses) +
              routeCost fork (substate.accessedAddresses.insert (toAddressMasked to)) route)).cost +
            (extendMemory memory.size [(inputStart, inputSize), (outputStart, outputSize)]).cost) +
            -- The caller gets back the gas that the callee leaves.
            child.gas)
          -- Its state and substate come from the arbitrary callee, so the rule says no more.
          (incorporateChild fork caller child).state (incorporateChild fork caller child).substate
          -- Its return data is the output of the callee.
          child.output after := by
  apply HoareOn.of_child
  rintro evm ⟨hc, hj, hm, hpc, hst, hmem, hg, hrun', herr, hout, hs, hss, -⟩
  subst hm hg hs hss hmem
  obtain ⟨stack, hstack, hstep⟩ := callStep_child_of_routes hfork hst hcode hroute hdepth hgas
    hverifier (fun h => (hpure h).2)
  rw [step_of_messageInstruction (by rw [hc, hpc]; exact hlt)
    (by simp only [hc, hpc, hbyte]; exact decoded) hnone hrun (fun h => (hpure h).1), hstep]
  refine ⟨hrun', _, _, _, rfl, by unfold CallSends; and_intros <;> rfl, ?_⟩
  · intro child hchild hcallee
    refine .inl ((resumeCall_eq (child := child) (o := outputStart) (osz := outputSize) ?_).elim
      fun after ⟨hres, a1, a2, a3, a4, a5, a6, a7, a8, a9, ao, a10, a11, a12⟩ =>
        ⟨after, hres, _, _, child, by unfold CallSends; and_intros <;> rfl, hcallee, hchild,
          a1.trans hc, a2.trans hj, a3, a4.trans (by rw [pc_callerFrame, hpc]),
          a5.trans (by rw [stack_callerFrame, hstack]), a6, a7.trans (by rfl), a8.trans hrun',
          a9.trans herr, ao.trans hout, a10, a11, a12⟩)
    show stack.val.length < STACK_LIMIT
    have := evm.stack.property
    rw [hst] at this
    rw [hstack]
    cases kind <;> simp [CallKind.sendsValue] at this <;> omega

end EthLib.Execution.Evm.Logic
