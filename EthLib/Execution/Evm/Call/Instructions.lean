module

public import EthLib.Execution.Evm.Gas.CallGas
public import EthLib.Execution.Evm.Call.Child
public import EthLib.Execution.Evm.Delegation
public import EthLib.Execution.Evm.Measure
public import EthLib.Execution.Evm.Precompiles.Table
public import EthLib.Execution.Evm.ProtocolVerifiers

/-!
# `Evm.Call.Instructions`

The four instructions that call an account: CALL, CALLCODE, DELEGATECALL and STATICCALL.

Appendix H.2 of the Yellow Paper, Shanghai version, defines these instructions.

Source: [`Paper.tex` at `efc5f9a`][yp] of the Yellow Paper.

The step comments write the paper's formulas in ASCII: `mu_s[i]` is the `i`-th stack item.

The EIPs that add or change an instruction define it:

- [EIP-7][eip7], DELEGATECALL
- [EIP-211][eip211], the return data of a call
- [EIP-214][eip214], STATICCALL
- [EIP-2929][eip2929], the cold and warm accesses
- [EIP-7702][eip7702], the delegation indicator
- [EIP-8037][eip8037], the state gas of a new account, in Last Call

[yp]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex
[eip7]: https://eips.ethereum.org/EIPS/eip-7#specification
[eip211]: https://eips.ethereum.org/EIPS/eip-211#specification
[eip214]: https://eips.ethereum.org/EIPS/eip-214#specification
[eip2929]: https://eips.ethereum.org/EIPS/eip-2929#specification
[eip7702]: https://eips.ethereum.org/EIPS/eip-7702#delegation-indicator
[eip8037]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#gas-accounting-for-new-accounts
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Fork U256 toAddressMasked)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-! ## The instructions -/

/-- The four instructions that call an account. -/
inductive CallKind where
  /-- CALL: run the code of an account on that account. -/
  | call
  /-- CALLCODE: run the code of an account on the current account, so it creates no account. -/
  | callcode
  /-- DELEGATECALL: as CALLCODE, with the sender and the value of the current message. -/
  | delegatecall
  /-- STATICCALL: as CALL with no value, and the callee must not change the state. -/
  | staticcall
  deriving DecidableEq, Repr

/-- Whether the instruction pops a value to send: CALL and CALLCODE do. -/
def CallKind.sendsValue : CallKind → Bool
  | .call | .callcode => true
  | .delegatecall | .staticcall => false

/-- The charge for access to a call's target or delegate. -/
structure CallAccessCharge where
  /-- The gas charged for the access.

  From Berlin, it is the warm or cold price of an account access, by EIP-2929.

  Before Tangerine Whistle, the target access costs 40, and 700 from it until Berlin. -/
  cost : Nat
  /-- Whether the access was cold, by EIP-2929.

  Before Berlin it is false, and the cost does not depend on it. -/
  cold : Bool

/-- The code that a call runs, once it follows a delegation. -/
structure Callee where
  /-- The account whose code runs. -/
  codeAddress : Address
  /-- The code that runs. -/
  code : ByteArray
  /-- Whether the code is that of a delegate, so a precompile at its address does not run. -/
  delegated : Bool
  /-- The price of the access to the delegate, or 0 with no delegation. -/
  accessCost : Nat

/-- Resolve and pass the callee, frame, and coldness of any delegate access to `next`. -/
@[inline] def bindDelegation {α : Type}
    (next : Callee → Evm fork Meter → Bool → Except EvmError α)
    (evm : Evm fork Meter) (address : Address) (known : Nat) : Except EvmError α := do
  -- The code of the account at the address.
  let code ← (evm.state.getAccountCode address).mapError .state
  -- From Pectra, a code that is a delegation indicator names a delegate; else none, at no cost.
  --
  -- From Hegotá, an indicator at a protocol verifier names none: a call to it halts, by EIP-8141.
  let delegate :=
    if fork ≥ .pectra ∧ !isProtocolVerifier fork address then delegatedAddress fork code else none
  match delegate with
  | some delegate =>
    -- The access to the delegate costs a warm access if the delegate is accessed, else a cold one.
    let (cold, evm) := accessAddress evm delegate
    let cost := accountAccessCost fork cold
    -- From Glamsterdam, the frame must hold the known price and that access first.
    --
    -- Only then does it read the delegate, which EIP-7928 records.
    --
    -- Before Glamsterdam the source has no such check.
    --
    -- The later charge is at least as large, so this check fails only where that charge fails.
    --
    -- The delegate joins the accessed set before the check; a halt discards the set either way.
    checkGas evm (known + cost)
    let evm := recordAccountRead evm delegate
    -- The code of the delegate, one delegation deep only, even when that code is an indicator too.
    let code ← (evm.state.getAccountCode delegate).mapError .state
    next ⟨delegate, code, true, cost⟩ evm cold
  -- With no delegation, and before Pectra, the call runs the code of the account at the address.
  | none => next ⟨address, code, false, 0⟩ evm false

/-- The code that a call to `address` runs, and the frame after the access to a delegate.

From Pectra, the code of a delegated account is a delegation indicator.

The call then runs the code of the delegate.

`known` is the price that the call knows before it reads the state. -/
def accessDelegation (evm : Evm fork Meter) (address : Address) (known : Nat) :
    Except EvmError (Callee × Evm fork Meter) :=
  bindDelegation (fun callee frame _ => pure (callee, frame)) evm address known

private theorem bindDelegation_eq {α : Type} (next : Callee → Evm fork Meter → Except EvmError α)
    (evm : Evm fork Meter) (address : Address) (known : Nat) :
    bindDelegation (fun callee frame _ => next callee frame) evm address known =
      (accessDelegation evm address known >>= fun (callee, frame) => next callee frame) := by
  simp only [bindDelegation, accessDelegation, bind_assoc]
  apply bind_congr
  intro code
  split <;> simp only [bind_assoc, pure_bind]

/-- The frame after a call that runs no message: it gets back `gas` and `reservoir`, and pushes 0.

The return data is empty. -/
def skipCall (evm : Evm fork Meter) (gas reservoir : Nat) : Except EvmError (Evm fork Meter) := do
  -- The paper's otherwise case: `(sigma, C_CALLGAS(sigma, mu, A), A*, 0, ())`, so `x = 0`.
  --
  -- From Glamsterdam, the reservoir comes back too.
  let evm ←
    pushWord { evm with gas := GasMeter.credit evm.gas gas reservoir, returnData := .empty } 0
  return advance evm

/-- The calling frame `caller` once its callee ends with the frame `child`.

It pushes 1 when the callee succeeded, and 0 when it failed or reverted. -/
def resumeCall (fork : Fork) (caller : Evm fork Meter) (newAccount : Nat)
    (outputStart outputSize : U256) (child : Evm fork Meter) :
    Except EvmError (Evm fork Meter) := do
  -- The caller takes back the gas of the callee, the paper's `mu'_g = mu_g - C_CALLGAS + g'`.
  let evm := incorporateChild fork caller child
  -- A callee that failed creates no account, so the caller gets back the state gas it paid.
  --
  -- EIP-8037: if the child frame reverts or halts exceptionally, the state gas is refilled.
  let evm := if child.error.isNone then evm else refillStateGas evm newAccount
  -- The output of the callee becomes the return data, the paper's `mu'_o = o`.
  let evm := { evm with returnData := child.output }
  -- `mu'_s[0] = x`: 1 when the callee succeeded, 0 when it failed.
  let evm ← pushWord evm (if child.error.isNone then 1 else 0)
  -- The start of the output fills the output range of memory, as far as either goes.
  --
  -- `n = min(mu_s[6], ||o||)` and `mu'_m[mu_s[5] .. mu_s[5] + n - 1] = o[0 .. n - 1]`.
  let output := child.output.extract 0 (min outputSize.toNat child.output.size)
  return advance { evm with memory := memoryWrite evm.memory outputStart.toNat output }

/-- The calling frame of a call that has paid, as it waits for its message.

Its memory grows by `expandBy` bytes, and it passes on its whole reservoir.

It records the read of its own account, and its return data is empty. -/
def callerFrame (evm : Evm fork Meter) (expandBy : Nat) : Evm fork Meter :=
  recordAccountRead
    { evm with
      memory := memoryExtend evm.memory expandBy
      gas := GasMeter.drain evm.gas
      returnData := .empty }
    evm.message.currentTarget

/-- The step of a call from its calling frame: run `message` first, unless the depth forbids it.

A frame at the greatest depth runs no message.

It gets back the gas and the reservoir of the message, and the `newAccount` state gas it paid. -/
def genericCall (evm : Evm fork Meter) (message : Message fork) (newAccount : Nat)
    (outputStart outputSize : U256) : Except EvmError (StepResult fork Meter) :=
  -- The paper runs `Theta` only if `I_e < 1024`.
  --
  -- EIP-8037 also refills the state gas when the depth stops the call, from Glamsterdam.
  if evm.message.depth + 1 > STACK_DEPTH_LIMIT then
    .next <$> skipCall (refillStateGas evm newAccount) message.gas message.reservoir
  else .ok (.child evm message (resumeCall fork evm newAccount outputStart outputSize))

/-- The operands of a call. -/
structure CallOperands where
  /-- The gas that the call asks to pass on. -/
  gas : U256
  /-- The account called, or whose code runs for CALLCODE and DELEGATECALL. -/
  address : Address
  /-- The value to send, which is 0 for DELEGATECALL and STATICCALL. -/
  value : U256
  /-- The start of the input in memory. -/
  inputStart : U256
  /-- The size of the input. -/
  inputSize : U256
  /-- The start of the output range in memory. -/
  outputStart : U256
  /-- The size of the output range. -/
  outputSize : U256

/-- The value that a call of kind `kind` pops: CALL and CALLCODE pop one, and others take 0. -/
def popCallValue (kind : CallKind) (evm : Evm fork Meter) :
    Except EvmError (U256 × Evm fork Meter) :=
  if kind.sendsValue then popWord evm else .ok (0, evm)

/-- The operands that a call of kind `kind` pops, and the frame after the pops.

The value comes third. -/
def popCallOperands (kind : CallKind) (evm : Evm fork Meter) :
    Except EvmError (CallOperands × Evm fork Meter) := do
  -- The operands are, in order: gas, to, value, in offset, in size, out offset and out size.
  --
  -- DELEGATECALL and STATICCALL pop no value; `mu_s[3]` to `mu_s[6]` become `mu_s[2]` to `mu_s[5]`.
  let (gas, evm) ← popWord evm
  -- `t = mu_s[1] mod 2^160`.
  let (address, evm) ← popWord evm
  let (value, evm) ← popCallValue kind evm
  let (inputStart, evm) ← popWord evm
  let (inputSize, evm) ← popWord evm
  let (outputStart, evm) ← popWord evm
  let (outputSize, evm) ← popWord evm
  return (⟨gas, toAddressMasked address, value, inputStart, inputSize, outputStart, outputSize⟩,
    evm)

/-- The execution gas of the account that a CALL creates. -/
def callNewAccountExecutionGas (fork : Fork) (kind : CallKind) (state : State.TransactionState)
    (call : CallOperands) : Nat :=
  -- `C_NEW` is `G_newaccount` if `DEAD(sigma, t)` and `mu_s[2] > 0`, for CALL only.
  --
  -- The paper's CALLCODE inherits `C_NEW`; only CALL pays it here, as CALLCODE creates no account.
  if kind = .call then callNewAccountCost fork state call.address call.value else 0

/-- The extra price of a call at fork `fork`, on top of the gas it passes on.

It adds the access to the address, the access to a delegate, and the price of the value.

CALL to an account that the value would create pays for that account too. -/
def callExtraGas (fork : Fork) (kind : CallKind) (state : State.TransactionState)
    (call : CallOperands) (cold : Bool) (callee : Callee) : Nat :=
  -- `C_EXTRA = C_aaccess(t, A) + C_XFER(mu) + C_NEW(sigma, mu)`, plus the access to a delegate.
  callBaseCost fork cold + callee.accessCost + callNewAccountExecutionGas fork kind state call +
    callValueCost fork call.value

/-- The state gas that a call of kind `kind` pays for the account it creates, at fork `fork`.

From Glamsterdam, CALL with value to a dead account pays the state gas of a new account.

Other calls, and calls before Glamsterdam, pay none. -/
def callNewAccountStateGas (fork : Fork) (kind : CallKind) (state : State.TransactionState)
    (call : CallOperands) : Nat :=
  -- From Glamsterdam, CALL with a nonzero value to an account that is not alive pays it.
  if fork ≥ .glamsterdam ∧ kind = .call ∧ call.value ≠ 0 ∧ ¬state.isAccountAlive call.address then
    GasCosts.NEW_ACCOUNT_STATE_GAS
  else 0

/-- The message that a call of kind `kind` sends from its calling frame `evm`.

It carries `subCall` gas, the reservoir `reservoir`, and the bytes of the input range as calldata.

CALL and STATICCALL run on the address, and CALLCODE and DELEGATECALL on the current account. -/
def callMessage (kind : CallKind) (call : CallOperands) (callee : Callee) (subCall reservoir : Nat)
    (evm : Evm fork Meter) : Message fork :=
  -- The arguments of `Theta`: CALL and STATICCALL run on `t`, CALLCODE and DELEGATECALL on `I_a`.
  --
  -- The sender is `I_a`, or `I_s` for DELEGATECALL, with its value `I_v`.
  --
  -- `i = mu_m[mu_s[3] .. mu_s[3] + mu_s[4] - 1]`, the data.
  --
  -- STATICCALL passes `bot` as the last argument, so its callee is static.
  let current := evm.message.currentTarget
  let to := if kind = .call ∨ kind = .staticcall then call.address else current
  { blockEnv := evm.message.blockEnv
    txEnv := evm.message.txEnv
    -- DELEGATECALL keeps the sender of the current message.
    caller := if kind = .delegatecall then evm.message.caller else current
    target := some to
    currentTarget := to
    gas := subCall
    reservoir
    -- DELEGATECALL keeps the value of the current message.
    value := if kind = .delegatecall then evm.message.value else call.value
    calldata := memoryReadBytes evm.memory call.inputStart.toNat call.inputSize.toNat
    codeAddress := some callee.codeAddress
    code := callee.code
    depth := evm.message.depth + 1
    -- DELEGATECALL moves no value.
    shouldTransferValue := kind != .delegatecall
    -- The message is static for STATICCALL, and otherwise when the frame is.
    isStatic := kind == .staticcall || evm.message.isStatic
    -- The message runs no precompile when its code is that of a delegate.
    disablePrecompiles := callee.delegated
    -- CALLCODE moves the value from the current account to itself.
    isCallCode := kind == .callcode
    -- EIP-7851: DELEGATECALL and CALLCODE keep the current account, and whether it is created.
    creating := (kind == .delegatecall || kind == .callcode) && evm.message.creating }

/-- Finish a call that has paid and pass the reservoir and outcome to `result`. -/
@[inline] def finishCallUsing {α : Type}
    (result : Nat → Except EvmError (StepResult fork Meter) → Except EvmError α)
    (kind : CallKind) (call : CallOperands) (callee : Callee)
    (subCall newAccount expandBy : Nat) (evm : Evm fork Meter) : Except EvmError α :=
  -- The paper halts when the frame is static, `w` is CALL and `mu_s[2] > 0`, here after the charge.
  if kind = .call ∧ evm.message.isStatic ∧ call.value ≠ 0 then .error .writeInStaticContext
  else
    -- The message takes the whole state gas reservoir of the frame.
    let reservoir := GasMeter.reservoir evm.gas
    -- Memory grows by the `expandBy` bytes that the call paid for.
    let evm := callerFrame evm expandBy
    -- The paper runs `Theta` only if `mu_s[2] <= sigma[I_a]_b`.
    --
    -- A frame that lacks the value runs no message.
    --
    -- It gets back the gas, the reservoir, and the state gas of a new account that it paid.
    if (evm.state.getAccount evm.message.currentTarget).balance < call.value then
      result reservoir (.next <$> skipCall (refillStateGas evm newAccount) subCall reservoir)
    else
      result reservoir (genericCall evm (callMessage kind call callee subCall reservoir evm)
        newAccount call.outputStart call.outputSize)

/-- The step of a call that has paid and grants `subCall` gas including any stipend.

CALL with a value fails in a frame that must not change the state. -/
def finishCall (kind : CallKind) (call : CallOperands) (callee : Callee)
    (subCall newAccount expandBy : Nat) (evm : Evm fork Meter) :
    Except EvmError (StepResult fork Meter) :=
  finishCallUsing (fun _ result => result) kind call callee subCall newAccount expandBy evm

/-- Pay the call charges and pass the execution grant, stipend, and paying frame to `next`. -/
@[inline] def payCallUsing {α : Type}
    (next : Nat → Nat → Evm fork Meter → Except EvmError α)
    (kind : CallKind) (call : CallOperands) (memoryCost extraGas newAccount : Nat)
    (evm : Evm fork Meter) : Except EvmError α := do
  if fork ≥ .glamsterdam ∧ kind = .call then
    -- First the extra price and the growth of memory.
    let evm ← chargeGas evm (extraGas + memoryCost)
    -- Then the state gas of a new account, if the call creates one.
    --
    -- EIP-8037 charges it only when the target account does not exist, with a positive value.
    --
    -- From Paris no account is empty, by EIP-7523, so an account that is not alive does not exist.
    let evm ← chargeStateGas evm newAccount
    -- Then the gas of the message, from the execution gas left.
    --
    -- Its memory cost and extra gas are 0, since both are paid already.
    --
    -- So state gas that spills into execution gas lowers the gas passed on.
    messageCallGasUsing fork call.value call.gas.toNat (GasMeter.gasLeft evm.gas) 0 0
        GasCosts.CALL_STIPEND fun cost grant stipend => do
      -- The frame pays that gas.
      let evm ← chargeGas evm cost
      next grant stipend evm
  else
    -- `C_CALL = C_GASCAP + C_EXTRA`, with the memory cost of `M(M(mu_i, ...), ...)`.
    messageCallGasUsing fork call.value call.gas.toNat (GasMeter.gasLeft evm.gas)
        memoryCost extraGas GasCosts.CALL_STIPEND fun cost grant stipend => do
      -- The frame pays `C_CALL` and the growth of memory in one charge.
      let evm ← chargeGas evm (cost + memoryCost)
      next grant stipend evm

/-- The gas that the callee gets and the frame after a call of kind `kind` pays.

The call pays its extra price `extraGas`, the growth of memory, and the gas it passes on.

From Glamsterdam, CALL pays its extra price and memory first, then `newAccount` state gas.

The gas it passes on is then a part of the execution gas left after both. -/
def payCall (kind : CallKind) (call : CallOperands) (memoryCost extraGas newAccount : Nat)
    (evm : Evm fork Meter) : Except EvmError (Nat × Evm fork Meter) :=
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
  rw [payCall_eq] at h
  split at h
  · obtain ⟨e1, h1, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨e2, h2, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
    cases h
    exact .inl ⟨‹_›, e1, e2, h1, h2, h3, rfl⟩
  · obtain ⟨e1, h1, h⟩ := Base.bind_ok_iff.mp h
    cases h
    exact .inr ⟨‹_›, h1, rfl⟩

private theorem payCallUsing_eq {α : Type} (next : Nat → Evm fork Meter → Except EvmError α)
    (kind : CallKind) (call : CallOperands) (memoryCost extraGas newAccount : Nat)
    (evm : Evm fork Meter) :
    payCallUsing (fun grant stipend frame => next (grant + stipend) frame)
        kind call memoryCost extraGas newAccount evm =
      (payCall kind call memoryCost extraGas newAccount evm >>= fun (subCall, frame) =>
        next subCall frame) := by
  unfold payCall payCallUsing
  split <;> simp only [messageCallGasUsing, bind_assoc, pure_bind]

/-- The charges of a CALL-family step that starts a child or returns the grant. -/
structure CallCharge where
  /-- The charge for access to the target address. -/
  targetAccess : CallAccessCharge
  /-- The charge for access to the delegate, when the target designates one. -/
  delegateAccess : Option CallAccessCharge
  /-- The execution gas charged for sending value. -/
  valueCost : Nat
  /-- The execution gas charged for a new target account. -/
  newAccountExecutionGas : Nat
  /-- The state gas charged for a new target account.

  A call that starts no child, or whose child fails, gets it back. -/
  newAccountStateGas : Nat
  /-- The execution gas requested by the stack operand. -/
  requestedGas : Nat
  /-- The execution grant after the EIP-150 cap where it applies, before the stipend. -/
  grantedGas : Nat
  /-- The gas added to the grant when the value operand is nonzero. -/
  stipend : Nat
  /-- The reservoir returned with the grant, when the balance or the depth stops the child.

  It is none when a child runs. -/
  returnedReservoir : Option Nat

/-- Whether a verifier in the pure context may call `address`.

It may call an active precompile that reads no state.

From Hegotá, ECRECOVER reads the code of the account that signed, by EIP-8151. -/
def pureCallee (fork : Fork) (address : Base.Address) : Bool :=
  let number := address.toU256.toNat
  Precompiles.isPrecompile fork number && !(fork ≥ .hegota && number = 0x01)

/-- Step a call, with a handler for the halt and one for the outcome of a paid call. -/
@[inline] def callStepUsing {α : Type}
    (halted : Evm fork Meter → α)
    (finished : Except EvmError (StepResult fork Meter) → (StepResult fork Meter → CallCharge) →
      Except EvmError α)
    (kind : CallKind) (evm : Evm fork Meter) : Except EvmError α := do
  -- The operands, from the stack.
  let (call, evm) ← popCallOperands kind evm
  -- From Glamsterdam, first, CALL with a nonzero value in a static frame fails.
  --
  -- It fails right after its pops.
  if fork ≥ .glamsterdam ∧ kind = .call ∧ evm.message.isStatic ∧ call.value ≠ 0 then
    throw .writeInStaticContext
  -- EIP-8141, Pure Context: a verifier calls only a precompile that reads no state.
  --
  -- It fails right after its pops, before it reads the address.
  --
  -- The pure context runs no other call, so the call is a STATICCALL, opcode `0xfa`.
  if evm.message.txEnv.pure ∧ !pureCallee fork call.address then
    throw (.impureInstruction 0xfa)
  -- The growth of memory for the input and the output ranges, which needs no state.
  let ranges := [(call.inputStart, call.inputSize), (call.outputStart, call.outputSize)]
  let growth := extendMemory evm.memory.size ranges
  -- The access is cold when `t` is not in `A_a`, and then `A*_a = A_a union {t}`.
  --
  -- The address joins the accessed set before the check; a halt discards the set either way.
  let (cold, evm) := accessAddress evm call.address
  -- From Glamsterdam, the frame must hold the price it knows before it reads the address.
  --
  -- That price is the access, the price of the value and the growth of memory, by EIP-7928.
  let targetCost := callBaseCost fork cold
  let valueCost := callValueCost fork call.value
  let known := targetCost + valueCost + growth.cost
  -- Before Glamsterdam the source has no such check.
  --
  -- The later charge is at least as large, so this check fails only where that charge fails.
  checkGas evm known
  -- The read of `t`, which EIP-7928 records.
  let evm := recordAccountRead evm call.address
  -- The reads of the address and of a delegate stay even when the call then halts.
  keepReads evm halted <|
    bindDelegation (fun callee evm delegateCold => keepReads evm halted do
      let newAccountExecution := callNewAccountExecutionGas fork kind evm.state call
      let extraGas := callExtraGas fork kind evm.state call cold callee
      let newAccount := callNewAccountStateGas fork kind evm.state call
      payCallUsing (fun grant stipend evm =>
        finishCallUsing (fun reservoir outcome =>
          finished outcome fun result => {
            targetAccess := ⟨targetCost, cold⟩
            delegateAccess := if callee.delegated then some ⟨callee.accessCost, delegateCold⟩
              else none
            valueCost
            newAccountExecutionGas := newAccountExecution
            newAccountStateGas := newAccount
            requestedGas := call.gas.toNat
            grantedGas := grant
            stipend
            -- A successful finish without a child returned the grant, stipend and reservoir.
            returnedReservoir := match result with
              | .next _ => some reservoir
              | .child .. => none })
          kind call callee (grant + stipend) newAccount growth.expandBy evm)
        kind call growth.cost extraGas newAccount evm) evm call.address known

/-- Step a call and give its charges when it starts a child or returns the grant. -/
def callStepWithCharges (kind : CallKind) (evm : Evm fork Meter) :
    Except EvmError (StepResult fork Meter × Option CallCharge) :=
  callStepUsing (fun frame => (.next frame, none))
    (fun outcome charge => (fun result => (result, some (charge result))) <$> outcome) kind evm

/-- The step of a call of kind `kind`.

It pops its operands, accesses the address and a delegate, and pays.

It pays its extra price, the gas it passes on, and the growth of memory for both ranges. -/
def callStep (kind : CallKind) (evm : Evm fork Meter) :
    Except EvmError (StepResult fork Meter) :=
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
    -- The access to the address gives the flag `cold`, which says whether that access is cold.
    let (cold, evm) := accessAddress evm call.address
    -- The known price is the access, the price of the value and the growth of memory.
    let known := callBaseCost fork cold + callValueCost fork call.value + growth.cost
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
        let extraGas := callExtraGas fork kind evm.state call cold callee
        -- The state gas `newAccount` is that of an account that CALL creates, from Glamsterdam.
        let newAccount := callNewAccountStateGas fork kind evm.state call
        -- The call pays, which gives the gas `subCall` of the callee and the frame after.
        let (subCall, evm) ← payCall kind call growth.cost extraGas newAccount evm
        -- The paid call finishes, and memory grows by the bytes that it paid for.
        finishCall kind call callee subCall newAccount growth.expandBy evm) := by
  unfold callStep callStepUsing
  apply bind_congr
  rintro ⟨call, before⟩
  dsimp only
  split
  · rfl
  split
  · rfl
  apply bind_congr
  intro _
  rw [bindDelegation_eq]
  congr 1
  apply bind_congr
  rintro ⟨callee, frame⟩
  dsimp only [callExtraGas, finishCall]
  congr 1
  exact payCallUsing_eq
    (fun subCall => finishCall kind call callee subCall
      (callNewAccountStateGas fork kind frame.state call)
      (extendMemory before.memory.size
        [(call.inputStart, call.inputSize), (call.outputStart, call.outputSize)]).expandBy)
    _ _ _ _ _ _

/-- Dispatch the CALL family at the forks that define each instruction. -/
@[inline] def callInstructionFor {α : Type} (run : CallKind → α) (fork : Fork) : Op → Option α
  -- `0xf1` CALL, `0xf2` CALLCODE, `0xf4` DELEGATECALL of EIP-7 and `0xfa` STATICCALL of EIP-214.
  | .call => some (run .call)
  | .callcode => some (run .callcode)
  | .delegatecall => if .homestead ≤ fork then some (run .delegatecall) else none
  | .staticcall => if .byzantium ≤ fork then some (run .staticcall) else none
  | _ => none

/-- The instruction of a call opcode at fork `fork`.

Other opcodes give none, and so do DELEGATECALL before Homestead and STATICCALL before Byzantium. -/
def callInstruction (fork : Fork) :
    Op → Option (Evm fork Meter → Except EvmError (StepResult fork Meter)) :=
  callInstructionFor callStep fork

/-- The instruction of a call opcode, with its charge evidence. -/
def callInstructionWithCharges (fork : Fork) :
    Op → Option (Evm fork Meter → Except EvmError (StepResult fork Meter × Option CallCharge)) :=
  callInstructionFor callStepWithCharges fork

/-! ## Each call lowers the measure of the frame

A callee gets less gas than the call pays, so each call lowers the measure of the frame. -/

/-- The pops of the operands of a call pay nothing. -/
theorem popCallOperands_pays {kind : CallKind} {evm after : Evm fork Meter}
    {call : CallOperands} (h : popCallOperands kind evm = .ok (call, after)) :
    Pays 0 evm after := by
  obtain ⟨⟨_, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e3⟩, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e4⟩, h4, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e5⟩, h5, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e6⟩, h6, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e7⟩, h7, h⟩ := Base.bind_ok_iff.mp h
  cases h
  have p3 : Pays 0 e2 e3 := by
    unfold popCallValue at h3
    split at h3
    · exact popWord_pays h3
    · cases h3
      exact .of_eq rfl rfl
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
  obtain ⟨code, -, h⟩ := Base.bind_ok_iff.mp h
  dsimp only at h
  split at h
  -- With a delegate, the gas check and the read of its code leave the frame as the access left it.
  · obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    cases h
    exact .inr ⟨rfl, rfl⟩
  · cases h
    exact .inl ⟨rfl, rfl⟩

/-- The access to a delegate pays nothing. -/
theorem accessDelegation_pays {evm after : Evm fork Meter} {address : Address} {known : Nat}
    {callee : Callee} (h : accessDelegation evm address known = .ok (callee, after)) :
    Pays 0 evm after := by
  rcases accessDelegation_steps h with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact .of_eq rfl rfl
  · exact (accessAddress_pays _ _).trans (recordAccountRead_pays _ _)

/-- A call that runs no message gets back exactly its gas, and keeps running. -/
theorem skipCall_gasHeld [LawfulGasMeter Meter] {evm after : Evm fork Meter}
    {gas reservoir : Nat} (h : skipCall evm gas reservoir = .ok after) :
    GasMeter.gasHeld after.gas = GasMeter.gasHeld evm.gas + gas ∧ after.running = evm.running := by
  obtain ⟨_, h1, h⟩ := Base.bind_ok_iff.mp h
  cases h
  obtain ⟨_, -, h1⟩ := Base.bind_ok_iff.mp h1
  cases h1
  exact ⟨LawfulGasMeter.gasHeld_credit _ _ _, rfl⟩

/-- The caller gets back at most the gas that its callee holds, and keeps running. -/
theorem resumeCall_gasHeld [LawfulGasMeter Meter] {caller child after : Evm fork Meter}
    {newAccount : Nat} {outputStart outputSize : U256}
    (h : resumeCall fork caller newAccount outputStart outputSize child = .ok after) :
    GasMeter.gasHeld after.gas ≤ GasMeter.gasHeld caller.gas + GasMeter.gasHeld child.gas ∧
      after.running = caller.running := by
  obtain ⟨_, h1, h⟩ := Base.bind_ok_iff.mp h
  cases h
  obtain ⟨_, -, h1⟩ := Base.bind_ok_iff.mp h1
  cases h1
  have g := gasHeld_incorporateChild caller child
  have r := running_incorporateChild caller child
  dsimp only
  split
  · exact ⟨Nat.le_of_eq g, r⟩
  · exact ⟨Nat.le_trans (LawfulGasMeter.gasHeld_refill _ _) (Nat.le_of_eq g), r⟩

/-- A call that runs no message after it paid more than its gas lowers the measure. -/
theorem skipCall_measure_lt [LawfulGasMeter Meter] {before evm after : Evm fork Meter}
    {gas reservoir cost : Nat} (paid : Pays cost before evm) (lt : gas < cost)
    (running : before.running = true) (h : skipCall evm gas reservoir = .ok after) :
    measure after < measure before := by
  have := paid.gasHeld
  obtain ⟨g, r⟩ := skipCall_gasHeld h
  exact Pays.measure_lt ⟨by omega, r.trans paid.running⟩ running

/-- A frame that has paid has still paid once it is the calling frame of a call. -/
theorem Pays.callerFrame [LawfulGasMeter Meter] {before evm : Evm fork Meter} {cost : Nat}
    (paid : Pays cost before evm) (expandBy : Nat) : Pays cost before (callerFrame evm expandBy) :=
  ⟨by simpa only [Evm.callerFrame, recordAccountRead, LawfulGasMeter.gasHeld_drain] using
    paid.gasHeld, paid.running⟩

/-- A call that paid more than the gas of its message lowers the measure of the frame. -/
theorem genericCall_decreases [LawfulGasMeter Meter] {before evm : Evm fork Meter}
    {message : Message fork} {newAccount : Nat} {outputStart outputSize : U256} {cost : Nat}
    {result : StepResult fork Meter} (paid : Pays cost before evm) (lt : message.gas < cost)
    (running : before.running = true)
    (h : genericCall evm message newAccount outputStart outputSize = .ok result) :
    result.Decreases before := by
  have := paid.gasHeld
  unfold genericCall at h
  split at h
  · cases hs : skipCall (refillStateGas evm newAccount) message.gas message.reservoir with
    | error => simp [hs, Functor.map, Except.map] at h
    | ok after =>
      simp only [hs, Functor.map, Except.map, Except.ok.injEq] at h
      subst h
      exact skipCall_measure_lt ((paid.trans (refillStateGas_pays _ _)).mono
        (Nat.le_add_right _ _)) lt running hs
  · cases h
    refine ⟨by omega, fun child after used resumed => ?_⟩
    obtain ⟨g, r⟩ := resumeCall_gasHeld resumed
    exact Pays.measure_lt ⟨by omega, r.trans paid.running⟩ running

/-- A call that paid more than the gas it passes on lowers the measure of the frame. -/
theorem finishCall_decreases [LawfulGasMeter Meter] {kind : CallKind} {call : CallOperands}
    {callee : Callee} {subCall newAccount expandBy cost : Nat} {before evm : Evm fork Meter}
    {result : StepResult fork Meter} (paid : Pays cost before evm) (lt : subCall < cost)
    (running : before.running = true)
    (h : finishCall kind call callee subCall newAccount expandBy evm = .ok result) :
    result.Decreases before := by
  unfold finishCall finishCallUsing at h
  split at h
  · cases h
  · dsimp only at h
    have caller := paid.callerFrame expandBy
    split at h
    · cases hs : skipCall (refillStateGas (callerFrame evm expandBy) newAccount) subCall
          (GasMeter.reservoir evm.gas) with
      | error => simp [hs, Functor.map, Except.map] at h
      | ok after =>
        simp only [hs, Functor.map, Except.map, Except.ok.injEq] at h
        subst h
        exact skipCall_measure_lt ((caller.trans (refillStateGas_pays _ _)).mono
          (Nat.le_add_right _ _)) lt running hs
    · exact genericCall_decreases caller lt running h

/-- The price of the access of a call is at least 1 at every fork. -/
theorem one_le_callBaseCost (fork : Fork) (cold : Bool) : 1 ≤ callBaseCost fork cold := by
  unfold callBaseCost accountAccessCost
  dsimp only [gasSchedule]
  repeat' split
  all_goals decide

/-- The extra price of a call is positive, and exceeds the stipend when the call sends value. -/
theorem callExtraGas_bounds {kind : CallKind} {state : State.TransactionState}
    {call : CallOperands} {cold : Bool} {callee : Callee} :
    0 < callExtraGas fork kind state call cold callee ∧
      (call.value ≠ 0 → GasCosts.CALL_STIPEND < callExtraGas fork kind state call cold callee) := by
  have := one_le_callBaseCost fork cold
  refine ⟨by unfold callExtraGas; omega, fun hv => ?_⟩
  have := stipend_lt_callValueCost (fork := fork) hv
  unfold callExtraGas
  omega

/-- A call pays more than the gas it passes on, at every fork and for every kind of call.

That holds when its extra price is positive, and exceeds the stipend of a call with value. -/
theorem payCall_pays [LawfulGasMeter Meter] {kind : CallKind} {call : CallOperands}
    {memoryCost extraGas newAccount subCall : Nat} {evm after : Evm fork Meter}
    (pos : 0 < extraGas) (above : call.value ≠ 0 → GasCosts.CALL_STIPEND < extraGas)
    (h : payCall kind call memoryCost extraGas newAccount evm = .ok (subCall, after)) :
    ∃ cost, subCall < cost ∧ Pays cost evm after := by
  rcases payCall_steps h with ⟨-, e1, e2, h1, h2, h3, rfl⟩ | ⟨-, h1, rfl⟩
  · refine ⟨_, ?_, ((chargeGas_pays h1).trans (chargeStateGas_pays h2)).trans (chargeGas_pays h3)⟩
    rw [subCall_eq_cost_add_stipend]
    split
    · omega
    · have := above ‹_›
      omega
  · refine ⟨_, ?_, chargeGas_pays h1⟩
    have := subCall_lt_cost (fork := fork) (gas := call.gas.toNat)
      (gasLeft := GasMeter.gasLeft evm.gas) (memoryCost := memoryCost)
      (stipend := GasCosts.CALL_STIPEND) pos above
    omega

/-- Each call lowers the measure of a running frame. -/
theorem callStep_decreases [LawfulGasMeter Meter] {kind : CallKind} {evm : Evm fork Meter}
    {result : StepResult fork Meter} (running : evm.running = true)
    (h : callStep kind evm = .ok result) : result.Decreases evm := by
  rw [callStep_eq] at h
  obtain ⟨⟨call, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  rcases hacc : accessAddress e1 call.address with ⟨cold, e2⟩
  have p2 : Pays 0 e1 e2 := by
    have := accessAddress_pays e1 call.address
    rwa [hacc] at this
  rw [hacc] at h
  dsimp only at h
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  have halted : ∀ (x : Evm fork Meter) e, (StepResult.next (exceptionalHalt x e)).Decreases evm :=
    fun x e => by
      show measure _ < measure evm
      rw [measure_exceptionalHalt]
      simp [measure, running]
  rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
  · obtain ⟨⟨callee, e3⟩, h3, h⟩ := Base.bind_ok_iff.mp h
    rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
    · obtain ⟨⟨subCall, e4⟩, h4, h⟩ := Base.bind_ok_iff.mp h
      obtain ⟨pos, above⟩ := callExtraGas_bounds (fork := fork) (kind := kind) (state := e3.state)
        (call := call) (cold := cold) (callee := callee)
      obtain ⟨cost, lt, p4⟩ := payCall_pays pos above h4
      have paid := ((((popCallOperands_pays h1).trans p2).trans
        (recordAccountRead_pays _ call.address)).trans (accessDelegation_pays h3)).trans p4
      exact finishCall_decreases (paid.mono (by omega)) lt running h
    · exact halted _ _
  · exact halted _ _

end EthLib.Execution.Evm
