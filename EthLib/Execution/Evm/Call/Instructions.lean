module

public import EthLib.Execution.Evm.Gas.CallGas
public import EthLib.Execution.Evm.Call.Child
public import EthLib.Execution.Evm.Delegation
public import EthLib.Execution.Evm.Measure
public import EthLib.Execution.Evm.Precompiles.Table
public import EthLib.Execution.Evm.ProtocolVerifiers

/-!
# `Evm.Call.Instructions`

CALL, CALLCODE, DELEGATECALL and STATICCALL, by Appendix H.2 of the [Yellow Paper][yp].

Each comment cites its EIP; [EIP-7928][eip7928] and [EIP-8037][eip8037] are in Last Call.

The comments write the paper's formulas in ASCII: `mu_s[i]` is the `i`-th stack item.

[yp]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex
[eip7928]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#gas-validation-before-state-access
[eip8037]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#gas-accounting-for-new-accounts
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Fork U256 toAddressMasked)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-! ## The instructions -/

/-- The four instructions that call an account, the set `W_call` of Appendix H.1. -/
inductive CallKind where
  /-- CALL, `0xf1`: run the code of `t`, or of its delegate (EIP-7702), on the account `t`. -/
  | call
  /-- CALLCODE, `0xf2`: run the code of `t`, or of its delegate, on the current account `I_a`. -/
  | callcode
  /-- DELEGATECALL, `0xf4`: as CALLCODE, with the sender `I_s` and the value `I_v` (EIP-7). -/
  | delegatecall
  /-- STATICCALL, `0xfa`: as CALL with value 0, and its callee must not change state (EIP-214). -/
  | staticcall
  deriving DecidableEq, Repr

/-- Whether a call of this kind pops a value `mu_s[2]` (Appendix H.2; EIP-7, EIP-214). -/
def CallKind.sendsValue : CallKind → Bool
  -- CALL and CALLCODE pop the value `mu_s[2]` (Appendix H.2).
  | .call | .callcode => true
  -- DELEGATECALL (EIP-7) and STATICCALL (EIP-214) pop none.
  | .delegatecall | .staticcall => false

/-- The charge for the access of a call to its target or its delegate (EIP-2929, EIP-7702). -/
structure CallAccessCharge where
  /-- The access gas: for the target 40, 700 from EIP-150, `C_aaccess` from Berlin (EIP-2929). -/
  cost : Nat
  /-- The kind of the access, by EIP-2929; warm before Berlin. -/
  kind : AccessKind

/-- The code that a call runs, once it follows a delegation (EIP-7702). -/
structure Callee where
  /-- The account whose code runs: the target `t`, or its delegate. -/
  codeAddress : Address
  /-- The code that runs. -/
  code : ByteArray
  /-- Whether the code is that of a delegate, so no precompile runs (EIP-7702, Precompiles). -/
  delegated : Bool
  /-- The price of the access to the delegate (EIP-7702, Gas Costs), or 0 with no delegate. -/
  accessCost : Nat

/-- Pass to `next` the callee at `address` after delegation (EIP-7702), its frame and access. -/
@[inline] def bindDelegation {α : Type}
    (next : Callee → Evm fork Meter → AccessKind → Except EvmError α)
    (evm : Evm fork Meter) (address : Address) (known : Nat) : Except EvmError α := do
  -- The code of the account at the address `t`.
  let code ← (evm.state.getAccountCode address).mapError .state
  -- From Pectra, a code `0xef0100 ++ d` names the delegate `d` (EIP-7702, Delegation indicator).
  --
  -- From Hegotá, an indicator at a protocol verifier names none: a call to it halts, by EIP-8141.
  let delegate :=
    if fork ≥ .pectra ∧ !isProtocolVerifier fork address then delegatedAddress fork code else none
  -- The callee depends on whether the code names a delegate.
  match delegate with
  -- With a delegate `d`, the call accesses `d`, then runs its code (EIP-7702).
  | some delegate =>
    -- `C_aaccess(d, A)`: cold when `d` is not in `A_a`, then `d` joins `A_a` (EIP-7702, Gas Costs).
    let (access, evm) := accessAddress evm delegate
    -- The price of that access, by EIP-2929.
    let cost := accountAccessCost fork access
    -- From Glamsterdam, the frame must hold `known` and this price before it reads `d` (EIP-7928).
    checkGas evm (known + cost)
    -- EIP-7928 records the read of the delegate.
    let evm := recordAccountRead evm delegate
    -- The code of the delegate, one delegation deep even for an indicator (EIP-7702, Loops).
    let code ← (evm.state.getAccountCode delegate).mapError .state
    -- The callee runs the code of the delegate, at the price of its access.
    next { codeAddress := delegate, code, delegated := true, accessCost := cost } evm access
  -- With no delegate, and before Pectra, the callee runs the code at `t`, with no delegate access.
  | none => next { codeAddress := address, code, delegated := false, accessCost := 0 } evm .warm

/-- The callee of a call to `address` after any delegation (EIP-7702), and the frame after it. -/
def accessDelegation (evm : Evm fork Meter) (address : Address) (known : Nat) :
    Except EvmError (Callee × Evm fork Meter) :=
  -- The continuation keeps the callee and the frame, and drops the kind of the delegate access.
  bindDelegation (fun callee frame _ => pure (callee, frame)) evm address known

/-- A delegation whose continuation ignores the access kind is the access, then that step. -/
private theorem bindDelegation_eq {α : Type} (next : Callee → Evm fork Meter → Except EvmError α)
    (evm : Evm fork Meter) (address : Address) (known : Nat) :
    bindDelegation (fun callee frame _ => next callee frame) evm address known =
      (accessDelegation evm address known >>= fun (callee, frame) => next callee frame) := by
  -- Both sides read the code at the address first.
  simp only [bindDelegation, accessDelegation, bind_assoc]
  -- The rest after the read of the code agrees for every code.
  apply bind_congr
  intro code
  -- In each case of the delegate, the continuation runs on the same callee and frame.
  split <;> simp only [bind_assoc, pure_bind]

/-- The frame after a call that runs no message: the otherwise case of CALL (Appendix H.2). -/
def skipCall (evm : Evm fork Meter) (gas reservoir : Nat) : Except EvmError (Evm fork Meter) := do
  -- H.2 otherwise: `C_CALLGAS` back, `mu'_o = ()`, `mu'_s[0] = 0`; the reservoir back (EIP-8037).
  let evm ←
    pushWord { evm with gas := GasMeter.credit evm.gas gas reservoir, returnData := .empty } 0
  -- The program counter moves to the next instruction.
  return advance evm

/-- The calling frame `caller` after its callee ends as `child`: `mu'` of CALL (Appendix H.2). -/
def resumeCall (fork : Fork) (caller : Evm fork Meter) (newAccount : Nat)
    (outputStart outputSize : U256) (child : Evm fork Meter) :
    Except EvmError (Evm fork Meter) := do
  -- The caller takes back the gas, `mu_g - C_CALLGAS + g'`, and the `sigma'` and `A'` of `Theta`.
  let evm := incorporateChild fork caller child
  -- A callee that failed creates no account, so the state gas `newAccount` is refilled (EIP-8037).
  let evm := if child.error.isNone then evm else refillStateGas evm newAccount
  -- The output of the callee becomes the return data: `mu'_o = o` (Appendix H.2, EIP-211).
  let evm := { evm with returnData := child.output }
  -- `mu'_s[0] = x`: 1 when the callee succeeded, 0 when it failed or reverted.
  let evm ← pushWord evm (if child.error.isNone then 1 else 0)
  -- `n = min(mu_s[6], ||o||)`: the first `n` bytes of the output.
  let output := child.output.extract 0 (min outputSize.toNat child.output.size)
  -- `mu'_m[mu_s[5] .. mu_s[5] + n - 1] = o[0 .. n - 1]`, and the program counter moves on.
  return advance { evm with memory := memoryWrite evm.memory outputStart.toNat output }

/-- The calling frame of a paid call while its message runs (Appendix H.2, EIP-8037). -/
def callerFrame (evm : Evm fork Meter) (expandBy : Nat) : Evm fork Meter :=
  -- The later balance check reads `I_a`; EthLib records that read in the EIP-7928 access list.
  recordAccountRead
    { evm with
      -- Memory grows by the `expandBy` bytes that the call paid for: `mu'_i` of Appendix H.2.
      memory := memoryExtend evm.memory expandBy
      -- The whole reservoir passes on to the message (EIP-8037, reservoir model).
      gas := GasMeter.drain evm.gas
      -- The return data stays empty until the callee ends.
      returnData := .empty }
    evm.message.currentTarget

/-- The step of a paid call: `Theta` on `message` below the depth limit (Appendix H.2). -/
def genericCall (evm : Evm fork Meter) (message : Message fork) (newAccount : Nat)
    (outputStart outputSize : U256) : Except EvmError (StepResult fork Meter) :=
  -- `Theta` runs only if `I_e < 1024` (H.2); else the gas and `newAccount` come back (EIP-8037).
  if evm.message.depth + 1 > STACK_DEPTH_LIMIT then
    -- The frame gets back the gas and the reservoir of the message, and pushes 0.
    .next <$> skipCall (refillStateGas evm newAccount) message.gas message.reservoir
  -- Otherwise the frame runs the message as a child, and resumes from the frame that ends it.
  else .ok (.child evm message (resumeCall fork evm newAccount outputStart outputSize))

/-- The operands of a call, named by their index for CALL in Appendix H.2. -/
structure CallOperands where
  /-- `mu_s[0]`: the gas that the call asks to pass on. -/
  gas : U256
  /-- `t = mu_s[1] mod 2^160`: the callee, or whose code runs for CALLCODE and DELEGATECALL. -/
  address : Address
  /-- `mu_s[2]`: the value to send, which is 0 for DELEGATECALL and STATICCALL. -/
  value : U256
  /-- `mu_s[3]`: the start of the input in memory. -/
  inputStart : U256
  /-- `mu_s[4]`: the size of the input. -/
  inputSize : U256
  /-- `mu_s[5]`: the start of the output range in memory. -/
  outputStart : U256
  /-- `mu_s[6]`: the size of the output range. -/
  outputSize : U256

/-- The value `mu_s[2]` that a call of kind `kind` pops, or 0 (Appendix H.2; EIP-7, EIP-214). -/
def popCallValue (kind : CallKind) (evm : Evm fork Meter) :
    Except EvmError (U256 × Evm fork Meter) :=
  -- CALL and CALLCODE pop `mu_s[2]`; DELEGATECALL (EIP-7) and STATICCALL (EIP-214) take 0.
  if kind.sendsValue then popWord evm else .ok (0, evm)

/-- The operands that a call of kind `kind` pops, and the frame after the pops (Appendix H.2). -/
def popCallOperands (kind : CallKind) (evm : Evm fork Meter) :
    Except EvmError (CallOperands × Evm fork Meter) := do
  -- `mu_s[0]`: the gas to pass on (Appendix H.2, CALL).
  let (gas, evm) ← popWord evm
  -- `mu_s[1]`: the callee, with `t = mu_s[1] mod 2^160`.
  let (address, evm) ← popWord evm
  -- `mu_s[2]`: the value; DELEGATECALL and STATICCALL pop none, so the indices below drop by one.
  let (value, evm) ← popCallValue kind evm
  -- `mu_s[3]`: the start of the input in memory.
  let (inputStart, evm) ← popWord evm
  -- `mu_s[4]`: the size of the input.
  let (inputSize, evm) ← popWord evm
  -- `mu_s[5]`: the start of the output range in memory.
  let (outputStart, evm) ← popWord evm
  -- `mu_s[6]`: the size of the output range.
  let (outputSize, evm) ← popWord evm
  -- The operands, with the callee masked to `t = mu_s[1] mod 2^160` (Appendix H.2).
  return ({ gas, address := toAddressMasked address, value, inputStart, inputSize, outputStart,
              outputSize }, evm)

/-- The execution gas `C_NEW` of the account that a call of kind `kind` creates (Appendix H.2). -/
def callNewAccountExecutionGas (fork : Fork) (kind : CallKind) (state : State.TransactionState)
    (call : CallOperands) : Nat :=
  -- `C_NEW` (H.2): the paper's CALLCODE inherits it, but only CALL pays; CALLCODE creates none.
  if kind = .call then callNewAccountCost fork state call.address call.value else 0

/-- The extra price `C_EXTRA` of a call at fork `fork` (H.2), with a delegate access (EIP-7702). -/
def callExtraGas (fork : Fork) (kind : CallKind) (state : State.TransactionState)
    (call : CallOperands) (access : AccessKind) (callee : Callee) : Nat :=
  -- `C_EXTRA = C_aaccess(t, A) + C_XFER + C_NEW` (H.2), plus a delegate's access (EIP-7702).
  callBaseCost fork access + callee.accessCost + callNewAccountExecutionGas fork kind state call +
    callValueCost fork call.value

/-- The state gas that a call of kind `kind` pays for the account it creates (EIP-8037). -/
def callNewAccountStateGas (fork : Fork) (kind : CallKind) (state : State.TransactionState)
    (call : CallOperands) : Nat :=
  -- From Glamsterdam CALL with value pays it if the target is empty or absent (EIP-8037).
  if fork ≥ .glamsterdam ∧ kind = .call ∧ call.value ≠ 0 ∧ ¬state.isAccountAlive call.address then
    GasCosts.NEW_ACCOUNT_STATE_GAS
  -- Other calls, and every call before Glamsterdam, pay none.
  else 0

/-- The message `Theta` that a call of kind `kind` sends from its calling frame (Appendix H.2). -/
def callMessage (kind : CallKind) (call : CallOperands) (callee : Callee) (subCall reservoir : Nat)
    (evm : Evm fork Meter) : Message fork :=
  -- The current account `I_a`.
  let current := evm.message.currentTarget
  -- The recipient of `Theta` (Appendix H.2): `t` for CALL and STATICCALL, `I_a` for the others.
  let to := if kind = .call ∨ kind = .staticcall then call.address else current
  -- The block of the frame.
  { blockEnv := evm.message.blockEnv
    -- The transaction of the frame, with its origin `I_o` and its gas price `I_p`.
    txEnv := evm.message.txEnv
    -- The sender: `I_a`, or `I_s` for DELEGATECALL, which keeps the sender of the current message.
    caller := if kind = .delegatecall then evm.message.caller else current
    -- A call has a recipient, so the message is no creation.
    target := some to
    -- The account that the code runs on: the recipient.
    currentTarget := to
    -- The gas of the message: `C_CALLGAS`, the grant with any stipend.
    gas := subCall
    -- The whole state gas reservoir of the frame (EIP-8037, reservoir model).
    reservoir
    -- The value that the code sees: `I_v` for DELEGATECALL, else `mu_s[2]`.
    value := if kind = .delegatecall then evm.message.value else call.value
    -- The data `i = mu_m[mu_s[3] .. mu_s[3] + mu_s[4] - 1]`.
    calldata := memoryReadBytes evm.memory call.inputStart.toNat call.inputSize.toNat
    -- The account whose code runs: `t`, or its delegate (EIP-7702).
    codeAddress := some callee.codeAddress
    -- The code that runs.
    code := callee.code
    -- The depth `I_e + 1`.
    depth := evm.message.depth + 1
    -- DELEGATECALL moves no value: its `Theta` takes 0 as the value to move.
    shouldTransferValue := kind != .delegatecall
    -- STATICCALL passes `bot` as the last argument of `Theta`; other calls keep that of the frame.
    isStatic := kind == .staticcall || evm.message.isStatic
    -- The code of a delegate runs as code, never as a precompile (EIP-7702, Precompiles).
    disablePrecompiles := callee.delegated
    -- The flag marks CALLCODE, whose value stays with the current account `I_a`.
    isCallCode := kind == .callcode
    -- EIP-7851: DELEGATECALL and CALLCODE keep the current account, and whether it is created.
    creating := (kind == .delegatecall || kind == .callcode) && evm.message.creating }

/-- Finish a paid call (Appendix H.2), and pass its reservoir and its outcome to `result`. -/
@[inline] def finishCallUsing {α : Type}
    (result : Nat → Except EvmError (StepResult fork Meter) → Except EvmError α)
    (kind : CallKind) (call : CallOperands) (callee : Callee)
    (subCall newAccount expandBy : Nat) (evm : Evm fork Meter) : Except EvmError α :=
  -- `W` of §9.4.2: CALL with `mu_s[2] > 0` in a static frame halts, here after the charge.
  if kind = .call ∧ evm.message.isStatic ∧ call.value ≠ 0 then .error .writeInStaticContext
  -- Otherwise the call goes on to the value and the depth.
  else
    -- The message takes the whole state gas reservoir of the frame (EIP-8037, reservoir model).
    let reservoir := GasMeter.reservoir evm.gas
    -- Memory grows by the `expandBy` bytes that the call paid for.
    let evm := callerFrame evm expandBy
    -- `Theta` needs `mu_s[2] <= sigma[I_a]_b` (H.2); else gas and `newAccount` return (EIP-8037).
    if (evm.state.getAccount evm.message.currentTarget).balance < call.value then
      result reservoir (.next <$> skipCall (refillStateGas evm newAccount) subCall reservoir)
    -- With the value, the call runs its message unless the depth forbids it.
    else
      result reservoir (genericCall evm (callMessage kind call callee subCall reservoir evm)
        newAccount call.outputStart call.outputSize)

/-- The step of a paid call that grants `subCall` gas, stipend included (Appendix H.2). -/
def finishCall (kind : CallKind) (call : CallOperands) (callee : Callee)
    (subCall newAccount expandBy : Nat) (evm : Evm fork Meter) :
    Except EvmError (StepResult fork Meter) :=
  -- The plain step keeps the outcome and drops the reservoir.
  finishCallUsing (fun _ result => result) kind call callee subCall newAccount expandBy evm

/-- Pay `C_CALL` and memory (Appendix H.2, EIP-8037); pass grant, stipend and frame to `next`. -/
@[inline] def payCallUsing {α : Type}
    (next : Nat → Nat → Evm fork Meter → Except EvmError α)
    (kind : CallKind) (call : CallOperands) (memoryCost extraGas newAccount : Nat)
    (evm : Evm fork Meter) : Except EvmError α := do
  -- From Glamsterdam, CALL pays in three charges (EIP-8037, Gas accounting for new accounts).
  if fork ≥ .glamsterdam ∧ kind = .call then
    -- First `C_EXTRA` and the growth of memory.
    let evm ← chargeGas evm (extraGas + memoryCost)
    -- Then the state gas `newAccount` (EIP-8037, Gas accounting for new accounts).
    let evm ← chargeStateGas evm newAccount
    -- Then `C_GASCAP` from the gas left after both charges, with no memory or `C_EXTRA` term.
    messageCallGasUsing fork call.value call.gas.toNat (GasMeter.gasLeft evm.gas) 0 0
        GasCosts.CALL_STIPEND fun cost grant stipend => do
      -- The frame pays `C_GASCAP`.
      let evm ← chargeGas evm cost
      -- The grant and the stipend go on, with the frame that paid.
      next grant stipend evm
  -- Otherwise `C_CALL = C_GASCAP + C_EXTRA`, with the memory cost of `M(M(mu_i, ...), ...)`.
  else
    messageCallGasUsing fork call.value call.gas.toNat (GasMeter.gasLeft evm.gas)
        memoryCost extraGas GasCosts.CALL_STIPEND fun cost grant stipend => do
      -- The frame pays `C_CALL` and the growth of memory in one charge.
      let evm ← chargeGas evm (cost + memoryCost)
      -- The grant and the stipend go on, with the frame that paid.
      next grant stipend evm

/-- The gas `C_CALLGAS` of the callee, and the frame after the call pays `C_CALL` (Appendix H.2). -/
def payCall (kind : CallKind) (call : CallOperands) (memoryCost extraGas newAccount : Nat)
    (evm : Evm fork Meter) : Except EvmError (Nat × Evm fork Meter) :=
  -- `C_CALLGAS` is `C_GASCAP`, plus `G_callstipend` if the value is not zero (Appendix H.2).
  payCallUsing (fun grant stipend frame => pure (grant + stipend, frame))
    kind call memoryCost extraGas newAccount evm

/-- A call pays its extra price, memory and state gas, then the gas that it passes on. -/
theorem payCall_eq (kind : CallKind) (call : CallOperands) (memoryCost extraGas newAccount : Nat)
    -- The payment of the call from the frame `evm` runs as below.
    (evm : Evm fork Meter) : payCall kind call memoryCost extraGas newAccount evm = (do
      -- From Glamsterdam, CALL pays in three charges.
      if fork ≥ .glamsterdam ∧ kind = .call then
        -- First the extra price and the growth of memory.
        let evm ← chargeGas evm (extraGas + memoryCost)
        -- Then the state gas `newAccount`.
        let evm ← chargeStateGas evm newAccount
        -- The message gas comes from the execution gas left, with no memory or extra price.
        let gas := messageCallGas fork call.value call.gas.toNat (GasMeter.gasLeft evm.gas) 0 0
        -- Then the frame pays the price of the message gas.
        let evm ← chargeGas evm gas.cost
        -- The callee gets the gas of the message, with any stipend.
        return (gas.subCall, evm)
      -- Otherwise the call pays in one charge.
      else
        -- The grant is capped by the gas left after memory and the extra price; the cost adds it.
        let gas := messageCallGas fork call.value call.gas.toNat (GasMeter.gasLeft evm.gas)
          memoryCost extraGas
        -- The frame pays the extra price, the message gas and the growth of memory at once.
        let evm ← chargeGas evm (gas.cost + memoryCost)
        -- The callee gets the gas of the message, with any stipend.
        return (gas.subCall, evm)) := by
  -- The message gas is the continuation form with its record built, so both sides agree.
  rfl

/-- A successful payment of a call makes the charges of one of its two branches. -/
theorem payCall_steps {kind : CallKind} {call : CallOperands}
    -- The prices, the gas that the callee gets, and the frames before and after.
    {memoryCost extraGas newAccount subCall : Nat} {evm after : Evm fork Meter}
    -- The payment succeeds, with the gas `subCall` for the callee and the frame `after`.
    (h : payCall kind call memoryCost extraGas newAccount evm = .ok (subCall, after)) :
    -- In the first branch, the fork is Glamsterdam or later and the call is CALL.
    ((fork ≥ .glamsterdam ∧ kind = .call) ∧
      -- The call then pays in the three charges below.
      ∃ e1 e2,
        -- The message gas comes from the execution gas left in `e2`, with no memory or extra price.
        let gas := messageCallGas fork call.value call.gas.toNat (GasMeter.gasLeft e2.gas) 0 0
        -- First the extra price and the growth of memory, which give the frame `e1`.
        chargeGas evm (extraGas + memoryCost) = .ok e1 ∧
        -- Then the state gas `newAccount`, which gives the frame `e2`.
        chargeStateGas e1 newAccount = .ok e2 ∧
        -- Then the price of the message gas, which gives the frame `after`.
        chargeGas e2 gas.cost = .ok after ∧
        -- The callee gets the gas of the message, with any stipend.
        subCall = gas.subCall) ∨
      -- In the second branch, the fork is before Glamsterdam or the call is not CALL.
      ¬(fork ≥ .glamsterdam ∧ kind = .call) ∧
        -- The grant is capped by the gas left after memory and the extra price; the cost adds it.
        let gas := messageCallGas fork call.value call.gas.toNat
          (GasMeter.gasLeft evm.gas) memoryCost extraGas
        -- One charge of the extra price, the message gas and the memory growth gives `after`.
        chargeGas evm (gas.cost + memoryCost) = .ok after ∧
        -- The callee gets the gas of the message, with any stipend.
        subCall = gas.subCall := by
  -- The payment is the program of the two branches.
  rw [payCall_eq] at h
  -- The branch of the fork and of the kind of call.
  split at h
  -- The three charges give `e1`, `e2` and `after`, in order.
  · obtain ⟨e1, h1, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨e2, h2, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
    cases h
    exact .inl ⟨‹_›, e1, e2, h1, h2, h3, rfl⟩
  -- The one charge gives `after`.
  · obtain ⟨e1, h1, h⟩ := Base.bind_ok_iff.mp h
    cases h
    exact .inr ⟨‹_›, h1, rfl⟩

/-- The payment with a continuation that adds the stipend is the payment, then that step. -/
private theorem payCallUsing_eq {α : Type} (next : Nat → Evm fork Meter → Except EvmError α)
    (kind : CallKind) (call : CallOperands) (memoryCost extraGas newAccount : Nat)
    (evm : Evm fork Meter) :
    payCallUsing (fun grant stipend frame => next (grant + stipend) frame)
        kind call memoryCost extraGas newAccount evm =
      (payCall kind call memoryCost extraGas newAccount evm >>= fun (subCall, frame) =>
        next subCall frame) := by
  -- In each branch, the charges are the same and the continuation runs on the same frame.
  unfold payCall payCallUsing
  split <;> simp only [messageCallGasUsing, bind_assoc, pure_bind]

/-- The charges of a call that starts a child or returns its grant (Appendix H.2, EIP-8037). -/
structure CallCharge where
  /-- The access to the target `t`, the first term of `C_EXTRA`. -/
  targetAccess : CallAccessCharge
  /-- The access to the delegate, when the target names one (EIP-7702). -/
  delegateAccess : Option CallAccessCharge
  /-- `C_XFER`: the execution gas for sending value. -/
  valueCost : Nat
  /-- `C_NEW`: the execution gas for a new target account. -/
  newAccountExecutionGas : Nat
  /-- The state gas for a new target account; it comes back if no child runs or the child fails. -/
  newAccountStateGas : Nat
  /-- `mu_s[0]`: the execution gas that the stack operand asks for. -/
  requestedGas : Nat
  /-- `C_GASCAP`: the grant after the cap of EIP-150 where it applies, before the stipend. -/
  grantedGas : Nat
  /-- The stipend `G_callstipend` added to the grant when the value is nonzero, else 0. -/
  stipend : Nat
  /-- The reservoir returned when the balance or the depth stops the child; none if a child runs. -/
  returnedReservoir : Option Nat

/-- Whether a verifier in the pure context may call `address`.

It may call an active precompile that reads no state.

From Hegotá, ECRECOVER reads the code of the account that signed, by EIP-8151. -/
def pureCallee (fork : Fork) (address : Base.Address) : Bool :=
  let number := address.toU256.toNat
  Precompiles.isPrecompile fork number && !(fork ≥ .hegota && number = 0x01)

/-- Step a call (Appendix H.2), with a handler for a halt and one for the outcome of a paid call. -/
@[inline] def callStepUsing {α : Type}
    (halted : Evm fork Meter → α)
    (finished : Except EvmError (StepResult fork Meter) → (StepResult fork Meter → CallCharge) →
      Except EvmError α)
    (kind : CallKind) (evm : Evm fork Meter) : Except EvmError α := do
  -- The seven operands, or six, from the stack (Appendix H.2).
  let (call, evm) ← popCallOperands kind evm
  -- From Glamsterdam CALL with value in a static frame halts before it reads `t` (EthLib order).
  if fork ≥ .glamsterdam ∧ kind = .call ∧ evm.message.isStatic ∧ call.value ≠ 0 then
    throw .writeInStaticContext
  -- EIP-8141, Pure Context: a verifier calls only a precompile that reads no state.
  --
  -- It fails right after its pops, before it reads the address.
  --
  -- The pure context runs no other call, so the call is a STATICCALL, opcode `0xfa`.
  if evm.message.txEnv.pure ∧ !pureCallee fork call.address then
    throw (.impureInstruction 0xfa)
  -- The input and the output ranges: `mu'_i = M(M(mu_i, mu_s[3], mu_s[4]), mu_s[5], mu_s[6])`.
  let ranges := [(call.inputStart, call.inputSize), (call.outputStart, call.outputSize)]
  -- The price and the size of the growth of memory, a cost known before any read (EIP-7928).
  let growth := extendMemory evm.memory.size ranges
  -- `C_aaccess(t, A)`: cold if `t` is not in `A_a`; then `A*_a = A_a union {t}` (Appendix H.2).
  let (targetAccessKind, evm) := accessAddress evm call.address
  -- The price of the access to `t`, the first term of `C_EXTRA`.
  let targetCost := callBaseCost fork targetAccessKind
  -- `C_XFER(mu)`, the price of the value.
  let valueCost := callValueCost fork call.value
  -- The price known before the read of `t`: access, value and memory (EIP-7928, Gas Validation).
  let known := targetCost + valueCost + growth.cost
  -- From Glamsterdam, the frame must hold that price before it reads `t` (EIP-7928).
  checkGas evm known
  -- EIP-7928 records the read of `t`.
  let evm := recordAccountRead evm call.address
  -- A halt from here on keeps the reads of `t` and of a delegate (EIP-7928).
  keepReads evm halted <|
    -- The callee, once the call follows any delegation.
    bindDelegation (fun callee evm delegateAccessKind => keepReads evm halted do
      -- `C_NEW`, the execution gas of an account that CALL creates.
      let newAccountExecution := callNewAccountExecutionGas fork kind evm.state call
      -- `C_EXTRA`, with the access to a delegate.
      let extraGas := callExtraGas fork kind evm.state call targetAccessKind callee
      -- The state gas of an account that CALL creates, from Glamsterdam (EIP-8037).
      let newAccount := callNewAccountStateGas fork kind evm.state call
      -- The call pays, then finishes with the grant and the stipend.
      payCallUsing (fun grant stipend evm =>
        -- The finished call gives its outcome, with the charges of its result.
        finishCallUsing (fun reservoir outcome =>
          finished outcome fun result => {
            -- The access to `t`.
            targetAccess := { cost := targetCost, kind := targetAccessKind }
            -- The access to the delegate, when `t` names one.
            delegateAccess := if callee.delegated then
                some { cost := callee.accessCost, kind := delegateAccessKind }
              else none
            -- `C_XFER`.
            valueCost
            -- `C_NEW`.
            newAccountExecutionGas := newAccountExecution
            -- The state gas of a new account.
            newAccountStateGas := newAccount
            -- `mu_s[0]`.
            requestedGas := call.gas.toNat
            -- `C_GASCAP`.
            grantedGas := grant
            -- `G_callstipend`, or 0.
            stipend
            -- A successful finish without a child returned the grant, stipend and reservoir.
            returnedReservoir := match result with
              | .next _ => some reservoir
              | .child .. => none })
          kind call callee (grant + stipend) newAccount growth.expandBy evm)
        kind call growth.cost extraGas newAccount evm) evm call.address known

/-- Step a call (Appendix H.2), with its charges when it starts a child or returns its grant. -/
def callStepWithCharges (kind : CallKind) (evm : Evm fork Meter) :
    Except EvmError (StepResult fork Meter × Option CallCharge) :=
  -- A halt gives no charge; a finished call gives the charges of its result.
  callStepUsing (fun frame => (.next frame, none))
    (fun outcome charge => (fun result => (result, some (charge result))) <$> outcome) kind evm

/-- The step of a call of kind `kind` (Appendix H.2). -/
def callStep (kind : CallKind) (evm : Evm fork Meter) :
    Except EvmError (StepResult fork Meter) :=
  -- The plain step keeps the result and drops the charges.
  callStepUsing .next (fun outcome _ => outcome) kind evm

/-- A call pops its operands, accesses the address and a delegate, pays, then finishes. -/
theorem callStep_eq (kind : CallKind) (evm : Evm fork Meter) :
    -- The step of the call is the program below.
    callStep kind evm = (do
    -- The call pops its operands from the stack.
    let (call, evm) ← popCallOperands kind evm
    -- From Glamsterdam, CALL with a nonzero value in a static frame fails right after its pops.
    if fork ≥ .glamsterdam ∧ kind = .call ∧ evm.message.isStatic ∧ call.value ≠ 0 then
      throw .writeInStaticContext
    -- In a pure context, a call to anything but a precompile that reads no state fails.
    if evm.message.txEnv.pure ∧ !pureCallee fork call.address then
      throw (.impureInstruction 0xfa)
    -- The ranges are the input and the output ranges of memory.
    let ranges := [(call.inputStart, call.inputSize), (call.outputStart, call.outputSize)]
    -- The growth of memory covers both ranges.
    let growth := extendMemory evm.memory.size ranges
    -- The access to the address is cold or warm.
    let (targetAccessKind, evm) := accessAddress evm call.address
    -- The known price is the access, the price of the value and the growth of memory.
    let known := callBaseCost fork targetAccessKind + callValueCost fork call.value + growth.cost
    -- From Glamsterdam, the frame must hold that price before it reads the address.
    checkGas evm known
    -- The read of the address is recorded for EIP-7928.
    let evm := recordAccountRead evm call.address
    -- A halt from here on keeps the reads of the frame.
    keepReads evm .next do
      -- The access to a delegate, if the address designates one, gives the callee.
      let (callee, evm) ← accessDelegation evm call.address known
      -- A halt from here on also keeps the read of a delegate.
      keepReads evm .next do
        -- The extra price covers the accesses, the value, and the account that CALL may create.
        let extraGas := callExtraGas fork kind evm.state call targetAccessKind callee
        -- The state gas `newAccount` is that of an account that CALL creates, from Glamsterdam.
        let newAccount := callNewAccountStateGas fork kind evm.state call
        -- The call pays, which gives the gas `subCall` of the callee and the frame after.
        let (subCall, evm) ← payCall kind call growth.cost extraGas newAccount evm
        -- The paid call finishes, and memory grows by the bytes that it paid for.
        finishCall kind call callee subCall newAccount growth.expandBy evm) := by
  -- Both sides pop the same operands.
  unfold callStep callStepUsing
  apply bind_congr
  rintro ⟨call, before⟩
  dsimp only
  -- The static check fails on both sides alike.
  split
  · rfl
  -- EIP-8141: the pure-context check fails on both sides alike.
  split
  · rfl
  -- The gas check passes on both sides alike.
  apply bind_congr
  intro _
  -- The delegation with a continuation is the access, then the rest.
  rw [bindDelegation_eq]
  -- The same delegation, then the same rest for each callee and frame.
  congr 1
  apply bind_congr
  rintro ⟨callee, frame⟩
  -- The extra price and the finish unfold to the same terms on both sides.
  dsimp only [callExtraGas, finishCall]
  congr 1
  -- The payment with a continuation is the payment, then the finish.
  exact payCallUsing_eq
    (fun subCall => finishCall kind call callee subCall
      (callNewAccountStateGas fork kind frame.state call)
      (extendMemory before.memory.size
        [(call.inputStart, call.inputSize), (call.outputStart, call.outputSize)]).expandBy)
    _ _ _ _ _ _

/-- Dispatch the call opcodes to `run` at the forks that define them (H.2, EIP-7, EIP-214). -/
@[inline] def callInstructionFor {α : Type} (run : CallKind → α) (fork : Fork) : Op → Option α
  -- `0xf1` CALL, from Frontier (Appendix H.2).
  | .call => some (run .call)
  -- `0xf2` CALLCODE, from Frontier (Appendix H.2).
  | .callcode => some (run .callcode)
  -- `0xf4` DELEGATECALL, from Homestead (EIP-7).
  | .delegatecall => if .homestead ≤ fork then some (run .delegatecall) else none
  -- `0xfa` STATICCALL, from Byzantium (EIP-214).
  | .staticcall => if .byzantium ≤ fork then some (run .staticcall) else none
  -- Every other opcode is no call.
  | _ => none

/-- The step of a call opcode at fork `fork`, or none for no call there (Appendix H.2). -/
def callInstruction (fork : Fork) :
    Op → Option (Evm fork Meter → Except EvmError (StepResult fork Meter)) :=
  -- Each call opcode runs the plain step of its kind.
  callInstructionFor callStep fork

/-- The step of a call opcode at fork `fork` with its charges, or none (Appendix H.2). -/
def callInstructionWithCharges (fork : Fork) :
    Op → Option (Evm fork Meter → Except EvmError (StepResult fork Meter × Option CallCharge)) :=
  -- Each call opcode runs the step of its kind that gives its charges.
  callInstructionFor callStepWithCharges fork

/-! ## Each call lowers the measure of the frame

A callee gets less gas than the call pays, so each call lowers the measure of the frame. -/

/-- The pops of the operands of a call pay nothing. -/
theorem popCallOperands_pays {kind : CallKind} {evm after : Evm fork Meter}
    {call : CallOperands} (h : popCallOperands kind evm = .ok (call, after)) :
    Pays 0 evm after := by
  -- The seven pops, in order, give the frames `e1` to `e7`.
  obtain ⟨⟨_, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e3⟩, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e4⟩, h4, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e5⟩, h5, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e6⟩, h6, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e7⟩, h7, h⟩ := Base.bind_ok_iff.mp h
  cases h
  -- The pop of the value pays nothing, or keeps the frame when there is no value.
  have p3 : Pays 0 e2 e3 := by
    unfold popCallValue at h3
    split at h3
    · exact popWord_pays h3
    · cases h3
      exact .of_eq rfl rfl
  -- Each pop pays nothing, so all seven do.
  exact (((((((popWord_pays h1).trans (popWord_pays h2)).trans p3).trans (popWord_pays h4)).trans
    (popWord_pays h5)).trans (popWord_pays h6)).trans (popWord_pays h7)).mono

/-- A successful access keeps the frame, or accesses the delegate and records its read. -/
theorem accessDelegation_steps {evm after : Evm fork Meter} {address : Address} {known : Nat}
    {callee : Callee} (h : accessDelegation evm address known = .ok (callee, after)) :
    -- With no delegate, the frame is the one it started with.
    callee.delegated = false ∧ after = evm ∨
      -- With a delegate, the frame has accessed it and recorded its read.
      callee.delegated = true ∧
        after = recordAccountRead (accessAddress evm callee.codeAddress).2 callee.codeAddress := by
  -- The read of the code at the address.
  obtain ⟨code, -, h⟩ := Base.bind_ok_iff.mp h
  dsimp only at h
  split at h
  -- With a delegate, the gas check and the read of its code leave the frame as the access left it.
  · obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    cases h
    exact .inr ⟨rfl, rfl⟩
  -- With no delegate, the frame does not change.
  · cases h
    exact .inl ⟨rfl, rfl⟩

/-- The access to a delegate pays nothing. -/
theorem accessDelegation_pays {evm after : Evm fork Meter} {address : Address} {known : Nat}
    {callee : Callee} (h : accessDelegation evm address known = .ok (callee, after)) :
    Pays 0 evm after := by
  -- The access keeps the frame, or accesses and reads the delegate.
  rcases accessDelegation_steps h with ⟨-, rfl⟩ | ⟨-, rfl⟩
  -- With no delegate, the frame is the same.
  · exact .of_eq rfl rfl
  -- With a delegate, neither the access nor the read of the delegate pays.
  · exact (accessAddress_pays _ _).trans (recordAccountRead_pays _ _)

/-- A call that runs no message gets back exactly its gas, and keeps running. -/
theorem skipCall_gasHeld [LawfulGasMeter Meter] {evm after : Evm fork Meter}
    {gas reservoir : Nat} (h : skipCall evm gas reservoir = .ok after) :
    GasMeter.gasHeld after.gas = GasMeter.gasHeld evm.gas + gas ∧ after.running = evm.running := by
  -- The push of 0 and the move of the program counter.
  obtain ⟨_, h1, h⟩ := Base.bind_ok_iff.mp h
  cases h
  obtain ⟨_, -, h1⟩ := Base.bind_ok_iff.mp h1
  cases h1
  -- The credit adds `gas` to the gas held, and the frame keeps running.
  exact ⟨LawfulGasMeter.gasHeld_credit _ _ _, rfl⟩

/-- The caller gets back at most the gas that its callee holds, and keeps running. -/
theorem resumeCall_gasHeld [LawfulGasMeter Meter] {caller child after : Evm fork Meter}
    {newAccount : Nat} {outputStart outputSize : U256}
    (h : resumeCall fork caller newAccount outputStart outputSize child = .ok after) :
    GasMeter.gasHeld after.gas ≤ GasMeter.gasHeld caller.gas + GasMeter.gasHeld child.gas ∧
      after.running = caller.running := by
  -- The push of the flag and the write of the output.
  obtain ⟨_, h1, h⟩ := Base.bind_ok_iff.mp h
  cases h
  obtain ⟨_, -, h1⟩ := Base.bind_ok_iff.mp h1
  cases h1
  -- The caller takes back the gas that the child holds, and keeps running.
  have g := gasHeld_incorporateChild caller child
  have r := running_incorporateChild caller child
  dsimp only
  split
  -- A child that succeeded refills nothing.
  · exact ⟨Nat.le_of_eq g, r⟩
  -- A child that failed refills the state gas, which the gas held already counts.
  · exact ⟨Nat.le_trans (LawfulGasMeter.gasHeld_refill _ _) (Nat.le_of_eq g), r⟩

/-- A call that runs no message after it paid more than its gas lowers the measure. -/
theorem skipCall_measure_lt [LawfulGasMeter Meter] {before evm after : Evm fork Meter}
    {gas reservoir cost : Nat} (paid : Pays cost before evm) (lt : gas < cost)
    (running : before.running = true) (h : skipCall evm gas reservoir = .ok after) :
    measure after < measure before := by
  -- The frame paid `cost` and got back less, and it keeps running.
  have := paid.gasHeld
  obtain ⟨g, r⟩ := skipCall_gasHeld h
  exact Pays.measure_lt ⟨by omega, r.trans paid.running⟩ running

/-- A frame that has paid has still paid once it is the calling frame of a call. -/
theorem Pays.callerFrame [LawfulGasMeter Meter] {before evm : Evm fork Meter} {cost : Nat}
    (paid : Pays cost before evm) (expandBy : Nat) : Pays cost before (callerFrame evm expandBy) :=
  -- The drain of the reservoir keeps the gas held, and the read and memory change no gas.
  ⟨by simpa only [Evm.callerFrame, recordAccountRead, LawfulGasMeter.gasHeld_drain] using
    paid.gasHeld, paid.running⟩

/-- A call that paid more than the gas of its message lowers the measure of the frame. -/
private theorem genericCall_decreases [LawfulGasMeter Meter] {before evm : Evm fork Meter}
    {message : Message fork} {newAccount : Nat} {outputStart outputSize : U256} {cost : Nat}
    {result : StepResult fork Meter} (paid : Pays cost before evm) (lt : message.gas < cost)
    (running : before.running = true)
    (h : genericCall evm message newAccount outputStart outputSize = .ok result) :
    result.Decreases before := by
  -- The frame paid `cost`; the depth decides whether a child runs.
  have := paid.gasHeld
  unfold genericCall at h
  split at h
  -- At the depth limit, the frame gets back the gas of the message, which is less than it paid.
  · cases hs : skipCall (refillStateGas evm newAccount) message.gas message.reservoir with
    | error => simp [hs, Functor.map, Except.map] at h
    | ok after =>
      simp only [hs, Functor.map, Except.map, Except.ok.injEq] at h
      subst h
      exact skipCall_measure_lt ((paid.trans (refillStateGas_pays _ _)).mono
        (Nat.le_add_right _ _)) lt running hs
  -- Below it, the child gets less than the frame paid, and the caller resumes with at most that.
  · cases h
    refine ⟨by omega, fun child after used resumed => ?_⟩
    obtain ⟨g, r⟩ := resumeCall_gasHeld resumed
    exact Pays.measure_lt ⟨by omega, r.trans paid.running⟩ running

/-- A call that paid more than the gas it passes on lowers the measure of the frame. -/
private theorem finishCall_decreases [LawfulGasMeter Meter] {kind : CallKind} {call : CallOperands}
    {callee : Callee} {subCall newAccount expandBy cost : Nat} {before evm : Evm fork Meter}
    {result : StepResult fork Meter} (paid : Pays cost before evm) (lt : subCall < cost)
    (running : before.running = true)
    (h : finishCall kind call callee subCall newAccount expandBy evm = .ok result) :
    result.Decreases before := by
  -- The static check, then the check of the balance.
  unfold finishCall finishCallUsing at h
  split at h
  -- The static check is an error, so it gives no result.
  · cases h
  · dsimp only at h
    -- The calling frame has paid as much.
    have caller := paid.callerFrame expandBy
    split at h
    -- A frame that lacks the value gets back less than it paid.
    · cases hs : skipCall (refillStateGas (callerFrame evm expandBy) newAccount) subCall
          (GasMeter.reservoir evm.gas) with
      | error => simp [hs, Functor.map, Except.map] at h
      | ok after =>
        simp only [hs, Functor.map, Except.map, Except.ok.injEq] at h
        subst h
        exact skipCall_measure_lt ((caller.trans (refillStateGas_pays _ _)).mono
          (Nat.le_add_right _ _)) lt running hs
    -- Otherwise the message gets less than the frame paid.
    · exact genericCall_decreases caller lt running h

/-- The price of the access of a call is at least 1 at every fork. -/
private theorem one_le_callBaseCost (fork : Fork) (access : AccessKind) :
    1 ≤ callBaseCost fork access := by
  -- Each price of the access, at each fork and of either kind, is a positive constant.
  unfold callBaseCost accountAccessCost
  repeat' split
  all_goals decide

/-- The extra price of a call is positive, and exceeds the stipend when the call sends value. -/
theorem callExtraGas_bounds {kind : CallKind} {state : State.TransactionState}
    {call : CallOperands} {access : AccessKind} {callee : Callee} :
    0 < callExtraGas fork kind state call access callee ∧
      (call.value ≠ 0 →
        GasCosts.CALL_STIPEND < callExtraGas fork kind state call access callee) := by
  -- The access alone costs at least 1.
  have := one_le_callBaseCost fork access
  refine ⟨by unfold callExtraGas; omega, fun hv => ?_⟩
  -- With a value, the price of the value alone exceeds the stipend.
  have := stipend_lt_callValueCost (fork := fork) hv
  unfold callExtraGas
  omega

/-- A call with a positive extra price, above the stipend for a value, pays more than it grants. -/
theorem payCall_pays [LawfulGasMeter Meter] {kind : CallKind} {call : CallOperands}
    {memoryCost extraGas newAccount subCall : Nat} {evm after : Evm fork Meter}
    (pos : 0 < extraGas) (above : call.value ≠ 0 → GasCosts.CALL_STIPEND < extraGas)
    (h : payCall kind call memoryCost extraGas newAccount evm = .ok (subCall, after)) :
    ∃ cost, subCall < cost ∧ Pays cost evm after := by
  -- The payment made the charges of one of its two branches.
  rcases payCall_steps h with ⟨-, e1, e2, h1, h2, h3, rfl⟩ | ⟨-, h1, rfl⟩
  -- From Glamsterdam, CALL pays `C_EXTRA` first, more than the stipend it gives.
  · refine ⟨_, ?_, ((chargeGas_pays h1).trans (chargeStateGas_pays h2)).trans (chargeGas_pays h3)⟩
    -- The callee gets the price of the message gas plus any stipend.
    rw [subCall_eq_cost_add_stipend]
    -- With no value there is no stipend; with a value, `C_EXTRA` exceeds it.
    split
    · omega
    · have := above ‹_›
      omega
  -- Otherwise the one charge exceeds the grant and the stipend.
  · refine ⟨_, ?_, chargeGas_pays h1⟩
    have := subCall_lt_cost (fork := fork) (gas := call.gas.toNat)
      (gasLeft := GasMeter.gasLeft evm.gas) (memoryCost := memoryCost)
      (stipend := GasCosts.CALL_STIPEND) pos above
    omega

/-- Each call lowers the measure of a running frame. -/
theorem callStep_decreases [LawfulGasMeter Meter] {kind : CallKind} {evm : Evm fork Meter}
    {result : StepResult fork Meter} (running : evm.running = true)
    (h : callStep kind evm = .ok result) : result.Decreases evm := by
  -- The step is the program of the call.
  rw [callStep_eq] at h
  -- The pops give the frame `e1`.
  obtain ⟨⟨call, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  dsimp only at h
  split at h
  -- The static check is an error, so it gives no result.
  · cases h
  -- EIP-8141: the pure-context check is an error, so it gives no result.
  split at h
  · cases h
  -- The access to the address gives the frame `e2`, and pays nothing.
  rcases hacc : accessAddress e1 call.address with ⟨access, e2⟩
  have p2 : Pays 0 e1 e2 := by
    have := accessAddress_pays e1 call.address
    rwa [hacc] at this
  rw [hacc] at h
  dsimp only at h
  -- The gas check passes.
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  -- A halt ends the frame, which lowers its measure.
  have halted : ∀ (x : Evm fork Meter) e, (StepResult.next (exceptionalHalt x e)).Decreases evm :=
    fun x e => by
      show measure _ < measure evm
      rw [measure_exceptionalHalt]
      simp [measure, running]
  -- After the read of the address, the rest succeeds or halts with its reads.
  rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
  -- The access to a delegate gives the frame `e3`.
  · obtain ⟨⟨callee, e3⟩, h3, h⟩ := Base.bind_ok_iff.mp h
    -- After the access to a delegate, the rest succeeds or halts with its reads.
    rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
    -- The payment gives the frame `e4`, and pays more than the callee gets.
    · obtain ⟨⟨subCall, e4⟩, h4, h⟩ := Base.bind_ok_iff.mp h
      obtain ⟨pos, above⟩ := callExtraGas_bounds (fork := fork) (kind := kind) (state := e3.state)
        (call := call) (access := access) (callee := callee)
      obtain ⟨cost, lt, p4⟩ := payCall_pays pos above h4
      -- From the start of the step, the frame has paid at least that much.
      have paid := ((((popCallOperands_pays h1).trans p2).trans
        (recordAccountRead_pays _ call.address)).trans (accessDelegation_pays h3)).trans p4
      exact finishCall_decreases (paid.mono (by omega)) lt running h
    -- A halt after the access to a delegate.
    · exact halted _ _
  -- A halt after the read of the address.
  · exact halted _ _

end EthLib.Execution.Evm
