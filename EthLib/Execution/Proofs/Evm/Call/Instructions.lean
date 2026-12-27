module

public import EthLib.Execution.Evm.Call.Instructions
public import EthLib.Execution.Proofs.Evm.Call.MessageCall
public import EthLib.Execution.Proofs.Evm.Gas.StateGas
public import EthLib.Execution.Proofs.Evm.Instructions.AccountData
public import EthLib.Execution.Proofs.Evm.Machine.Memory
public import EthLib.Execution.Proofs.Evm.Step

/-!
# Proofs: `Evm.Call.Instructions`

The theorems below cover the prices, the refill, the output and the failures of a call.

They also cover the memory that a call leaves.

From Glamsterdam, CALL with value to a dead account pays state gas instead of execution gas.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Fork U256 byteAtOrZero byteAtOrZero_eq_getD)
open EthLib.Execution.State (TransactionState)
open GasCosts

variable {fork : Fork} {Meter : Type}

/-! ## The delegate that a message follows -/

/-- Without the flag of the transaction, no address runs its precompile over a delegation.

A block always does so, and a call that `eth_call` runs too. -/
theorem precompileOverDelegation_of_flag {txEnv : TransactionEnvironment fork}
    {address : Base.Address}
    -- The transaction runs no precompile over a delegation.
    (h : txEnv.precompilesOverDelegations = false) :
    -- The check is false at `address`.
    precompileOverDelegation txEnv address = false := by
  simp [precompileOverDelegation, h]

/-- An address that the transaction does not map to itself runs no precompile over a delegation.

So a call to the address that a move takes a precompile to follows its delegate, whatever the flag.
-/
theorem precompileOverDelegation_of_moved {txEnv : TransactionEnvironment fork}
    {address : Base.Address}
    -- The transaction maps `address` to no precompile, or to the precompile of another address.
    (h : txEnv.precompiles address ≠ some address) :
    -- The check is false at `address`.
    precompileOverDelegation txEnv address = false := by
  simp [precompileOverDelegation, h]

/-- Where no precompile runs over the delegation, a message follows the delegate the code names.

This is the delegate of EIP-7702 from Pectra, which a block always follows. -/
theorem delegateOf_of_not_precompileOverDelegation {txEnv : TransactionEnvironment fork}
    {address : Base.Address} {code : ByteArray}
    -- No precompile runs over the delegation at `address`.
    (h : precompileOverDelegation txEnv address = false) :
    -- The delegate is the one that the code names, from Pectra.
    delegateOf txEnv address code = if fork ≥ .pectra then delegatedAddress code else none := by
  simp [delegateOf, h]

/-- Where a precompile runs over the delegation, a message follows no delegate, whatever the code.
-/
theorem delegateOf_of_precompileOverDelegation {txEnv : TransactionEnvironment fork}
    {address : Base.Address} {code : ByteArray}
    -- The precompile at `address` runs over the delegation.
    (h : precompileOverDelegation txEnv address = true) :
    -- The message follows no delegate.
    delegateOf txEnv address code = none := by
  simp [delegateOf, h]

/-- A message follows a delegate only from Pectra, and only one that its code names. -/
theorem delegateOf_eq_some {txEnv : TransactionEnvironment fork} {address delegate : Base.Address}
    {code : ByteArray}
    -- The message follows the delegate `delegate`.
    (h : delegateOf txEnv address code = some delegate) :
    -- The fork is Pectra or later, and the code names `delegate`.
    fork ≥ .pectra ∧ delegatedAddress code = some delegate := by
  unfold delegateOf at h
  split at h
  · exact ⟨(by assumption : fork ≥ .pectra ∧ _).1, h⟩
  · cases h

/-- A message follows no delegate at code that names none. -/
theorem delegateOf_eq_none {txEnv : TransactionEnvironment fork} {address : Base.Address}
    {code : ByteArray}
    -- The code names no delegate.
    (h : delegatedAddress code = none) :
    -- The message follows none.
    delegateOf txEnv address code = none := by
  unfold delegateOf
  split <;> simp [h]

/-! ## Prices -/

/-- The state gas of a new account is 120 bytes at 1530 gas each.

It is `GAS_NEW_ACCOUNT` of EIP-8037 §Parameter changes, `STATE_BYTES_PER_NEW_ACCOUNT x CPSB`. -/
theorem newAccountStateGas_eq : NEW_ACCOUNT_STATE_GAS = 183600 := rfl

/-- From Glamsterdam, sending value with a call costs 11300 execution gas. -/
theorem callValueCost_of_glamsterdam (h : fork ≥ .glamsterdam) {value : U256} (hv : value ≠ 0) :
    callValueCost fork value = 11300 := by
  simp only [callValueCost, hv, h, ite_false, ite_true]
  rfl

/-- From Glamsterdam, a new account costs a call no execution gas. -/
theorem callNewAccountCost_of_glamsterdam (h : fork ≥ .glamsterdam)
    (state : State.TransactionState) (to : Base.Address) (value : U256) :
    callNewAccountCost fork state to value = 0 := by
  simp only [callNewAccountCost, h, ite_true]

/-- Before Glamsterdam, no call pays state gas. -/
theorem callNewAccountStateGas_of_lt (h : fork < .glamsterdam) (kind : CallKind)
    (state : State.TransactionState) (call : CallOperands) :
    callNewAccountStateGas fork kind state call = 0 := by
  have : ¬fork ≥ .glamsterdam := Nat.not_le_of_lt h
  simp only [callNewAccountStateGas, this, false_and, ite_false]

/-- From Glamsterdam, a call pays state gas exactly when it is CALL with value to a dead account.

It then pays the state gas of a new account. -/
theorem callNewAccountStateGas_of_glamsterdam (h : fork ≥ .glamsterdam) (kind : CallKind)
    (state : State.TransactionState) (call : CallOperands) :
    callNewAccountStateGas fork kind state call =
      if kind = .call ∧ call.value ≠ 0 ∧ ¬state.isAccountAlive call.address then
        NEW_ACCOUNT_STATE_GAS
      else 0 := by
  simp only [callNewAccountStateGas, h, true_and]

/-! ## The refill -/

/-- A callee that fails gives the caller back `newAccount` state gas, after its own gas. -/
theorem resumeCall_gas_of_error [GasMeter Meter] {caller child after : Evm fork Meter}
    {newAccount : Nat} {outputStart outputSize : U256} (failed : child.error.isSome)
    (h : resumeCall fork caller newAccount outputStart outputSize child = .ok after) :
    after.gas = GasMeter.refill (GasMeter.absorb caller.gas child.gas false) newAccount := by
  obtain ⟨_, h1, h⟩ := Base.bind_ok_iff.mp h
  cases h
  obtain ⟨_, -, h1⟩ := Base.bind_ok_iff.mp h1
  cases h1
  have hn : child.error.isNone = false := by
    cases e : child.error <;> simp_all
  simp only [advance, hn, Bool.false_eq_true, ite_false, refillStateGas, incorporateChild_eq]

/-- A callee that succeeds gives the caller back its gas, and no state gas. -/
theorem resumeCall_gas_of_success [GasMeter Meter] {caller child after : Evm fork Meter}
    {newAccount : Nat} {outputStart outputSize : U256} (ok : child.error = none)
    (h : resumeCall fork caller newAccount outputStart outputSize child = .ok after) :
    after.gas = GasMeter.absorb caller.gas child.gas true := by
  obtain ⟨_, h1, h⟩ := Base.bind_ok_iff.mp h
  cases h
  obtain ⟨_, -, h1⟩ := Base.bind_ok_iff.mp h1
  cases h1
  simp only [advance, ok, Option.isNone_none, ite_true, incorporateChild_eq]

/-- A call that lacks the value runs no message. -/
theorem finishCall_of_balance_lt [GasMeter Meter] {kind : CallKind} {call : CallOperands}
    -- The callee, the message gas, the state gas of a new account, the memory growth and the frame.
    {callee : Callee} {subCall newAccount expandBy : Nat} {evm : Evm fork Meter}
    -- The result of the step that ends the call.
    {result : StepResult fork Meter}
    -- The current account holds less than the value of the call.
    (low : (evm.state.getAccount evm.message.currentTarget).balance < call.value)
    -- The end of the call succeeds with `result`.
    (h : finishCall kind call callee subCall newAccount expandBy evm = .ok result) :
    -- The frame goes on with a state `after`.
    ∃ after, result = .next after ∧
      -- It drains the reservoir, refills `newAccount` state gas, then credits `subCall` and it.
      after.gas = GasMeter.credit (GasMeter.refill (GasMeter.drain evm.gas) newAccount) subCall
        (GasMeter.reservoir evm.gas) := by
  unfold finishCall finishCallUsing at h
  split at h
  · cases h
  · dsimp only at h
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by exact low))] at h
    cases hs : skipCall (refillStateGas (callerFrame evm expandBy) newAccount) subCall
        (GasMeter.reservoir evm.gas) with
    | error => simp [hs, Functor.map, Except.map] at h
    | ok after =>
      simp only [hs, Functor.map, Except.map, Except.ok.injEq] at h
      refine ⟨after, h.symm, ?_⟩
      obtain ⟨_, h1, h2⟩ := Base.bind_ok_iff.mp hs
      cases h2
      obtain ⟨_, -, h1⟩ := Base.bind_ok_iff.mp h1
      cases h1
      rfl

/-! ## The net state gas of a call, with the meter of EIP-8037 -/

namespace StateGasMeter

/-- A failed callee gives the caller back the net state gas it had before the call.

The caller `meter` charges `amount` state gas, pays `gas`, and passes on its reservoir.

The callee then fails, and rolls back to the reservoir it got, with no spill.

The caller absorbs it and refills `amount`. -/
theorem stateGasUsed_call_of_error {meter charged paid child : StateGasMeter} {amount gas : Nat}
    (hc : meter.chargeState amount = .ok charged) (hp : charged.charge gas = .ok paid)
    -- The failed callee has rolled back, as every failed message does.
    (reservoir : child.reservoir = paid.reservoir) (spill : child.spill = 0) :
    ((paid.drain.absorb child false).refill amount).stateGasUsed = meter.stateGasUsed := by
  have hu := stateGasUsed_chargeState hc
  unfold charge at hp
  split at hp
  · cases hp
  · cases hp
    dsimp only at reservoir
    rw [stateGasUsed_refill]
    simp only [absorb, drain, Bool.false_eq_true, ite_false, stateGasUsed] at hu ⊢
    omega

/-- A call that runs no message gives the caller back the net state gas it had before the call.

The caller `meter` charges `amount` state gas, pays `gas`, and passes on its reservoir.

It then refills `amount`, and gets back `subCall` execution gas and its reservoir. -/
theorem stateGasUsed_call_of_skip {meter charged paid : StateGasMeter} {amount gas subCall : Nat}
    (hc : meter.chargeState amount = .ok charged) (hp : charged.charge gas = .ok paid) :
    ((paid.drain.refill amount).cancel (start subCall paid.reservoir)).stateGasUsed =
      meter.stateGasUsed := by
  have hu := stateGasUsed_chargeState hc
  unfold charge at hp
  split at hp
  · cases hp
  · cases hp
    simp only [cancel, refill, drain, start, stateGasUsed] at hu ⊢
    omega

end StateGasMeter

/-! ## The output in memory -/

/-- The caller's memory after a call holds the start of the output of the child in its range. -/
theorem byteAtOrZero_resumeCall [GasMeter Meter] {caller child after : Evm fork Meter}
    -- The state gas of a new account and the output range of the call.
    {newAccount : Nat} {outputStart outputSize : U256}
    -- The output range fits in the caller's memory when `outputSize` is not zero.
    (fit : outputSize ≠ 0 → outputStart.toNat + outputSize.toNat ≤ caller.memory.size)
    -- The caller resumes after the child with the state `after`, and `i` is a memory position.
    (h : resumeCall fork caller newAccount outputStart outputSize child = .ok after) (i : Nat) :
    -- The byte at `i` of the memory after the call is the following byte.
    byteAtOrZero after.memory i =
      -- The position `i` is at or after `outputStart`.
      if outputStart.toNat ≤ i ∧
          -- It is less than `outputStart` plus the smaller of `outputSize` and the output size.
          i < outputStart.toNat + min outputSize.toNat child.output.size then
        -- Inside the copy, it is the byte of the output at the same offset.
        byteAtOrZero child.output (i - outputStart.toNat)
      -- The caller keeps every other byte.
      else byteAtOrZero caller.memory i := by
  obtain ⟨e, h1, h⟩ := Base.bind_ok_iff.mp h
  cases h
  obtain ⟨_, -, h1⟩ := Base.bind_ok_iff.mp h1
  cases h1
  have hm : (incorporateChild fork caller child).memory = caller.memory := by
    rw [incorporateChild_eq]
  have hm' : (if child.error.isNone then incorporateChild fork caller child
      else refillStateGas (incorporateChild fork caller child) newAccount).memory =
      caller.memory := by
    split <;> exact hm
  simp only [advance]
  rw [hm']
  have hsize : (child.output.extract 0 (min outputSize.toNat child.output.size)).size =
      min outputSize.toNat child.output.size := by
    simp only [ByteArray.size_extract]
    omega
  by_cases hz : min outputSize.toNat child.output.size = 0
  · have hw : memoryWrite caller.memory outputStart.toNat
        (child.output.extract 0 (min outputSize.toNat child.output.size)) = caller.memory := by
      unfold memoryWrite
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by rw [hsize, hz]))]
    rw [hw, hz, ite_eq_right_iff.mpr (fun hc => absurd hc.2 (by omega))]
  · have hnz : outputSize ≠ 0 := by
      rintro rfl
      exact hz (by simp)
    have := fit hnz
    rw [byteAtOrZero_memoryWrite (by rw [hsize]; omega), hsize]
    split
    · rename_i hin
      simp only [byteAtOrZero_eq_getD, ByteArray.data_extract, Array.getD_eq_getD_getElem?,
        Array.getElem?_extract]
      simp
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    · rfl

/-! ## The message and the calling frame of a call, field by field -/

section Fields

variable {evm : Evm fork Meter}

variable {kind : CallKind} {call : CallOperands} {callee : Callee} {subCall reservoir : Nat}

@[simp] theorem blockEnv_callMessage :
    (callMessage kind call callee subCall reservoir evm).blockEnv = evm.message.blockEnv := rfl

@[simp] theorem txEnv_callMessage :
    (callMessage kind call callee subCall reservoir evm).txEnv = evm.message.txEnv := rfl

@[simp] theorem caller_callMessage :
    (callMessage kind call callee subCall reservoir evm).caller =
      if kind = .delegatecall then evm.message.caller else evm.message.currentTarget := rfl

@[simp] theorem target_callMessage :
    (callMessage kind call callee subCall reservoir evm).target =
      some (if kind = .call ∨ kind = .staticcall then call.address
        else evm.message.currentTarget) := rfl

@[simp] theorem currentTarget_callMessage :
    (callMessage kind call callee subCall reservoir evm).currentTarget =
      if kind = .call ∨ kind = .staticcall then call.address else evm.message.currentTarget := rfl

@[simp] theorem gas_callMessage :
    (callMessage kind call callee subCall reservoir evm).gas = subCall := rfl

@[simp] theorem reservoir_callMessage :
    (callMessage kind call callee subCall reservoir evm).reservoir = reservoir := rfl

@[simp] theorem value_callMessage :
    (callMessage kind call callee subCall reservoir evm).value =
      if kind = .delegatecall then evm.message.value else call.value := rfl

@[simp] theorem calldata_callMessage :
    (callMessage kind call callee subCall reservoir evm).calldata =
      memoryReadBytes evm.memory call.inputStart.toNat call.inputSize.toNat := rfl

@[simp] theorem codeAddress_callMessage :
    (callMessage kind call callee subCall reservoir evm).codeAddress =
      some callee.codeAddress := rfl

@[simp] theorem code_callMessage :
    (callMessage kind call callee subCall reservoir evm).code = callee.code := rfl

@[simp] theorem depth_callMessage :
    (callMessage kind call callee subCall reservoir evm).depth = evm.message.depth + 1 := rfl

@[simp] theorem shouldTransferValue_callMessage :
    (callMessage kind call callee subCall reservoir evm).shouldTransferValue =
      (kind != .delegatecall) := rfl

@[simp] theorem isStatic_callMessage :
    (callMessage kind call callee subCall reservoir evm).isStatic =
      (kind == .staticcall || evm.message.isStatic) := rfl

@[simp] theorem disablePrecompiles_callMessage :
    (callMessage kind call callee subCall reservoir evm).disablePrecompiles =
      callee.delegated := rfl

variable [GasMeter Meter] {expandBy : Nat}

@[simp] theorem pc_callerFrame : (callerFrame evm expandBy).pc = evm.pc := rfl

@[simp] theorem stack_callerFrame : (callerFrame evm expandBy).stack = evm.stack := rfl

@[simp] theorem memory_callerFrame :
    (callerFrame evm expandBy).memory = memoryExtend evm.memory expandBy := rfl

@[simp] theorem code_callerFrame : (callerFrame evm expandBy).code = evm.code := rfl

@[simp] theorem validJumpDestinations_callerFrame :
    (callerFrame evm expandBy).validJumpDestinations = evm.validJumpDestinations := rfl

@[simp] theorem gas_callerFrame : (callerFrame evm expandBy).gas = GasMeter.drain evm.gas := rfl

@[simp] theorem running_callerFrame : (callerFrame evm expandBy).running = evm.running := rfl

@[simp] theorem message_callerFrame : (callerFrame evm expandBy).message = evm.message := rfl

@[simp] theorem output_callerFrame : (callerFrame evm expandBy).output = evm.output := rfl

@[simp] theorem returnData_callerFrame : (callerFrame evm expandBy).returnData = .empty := rfl

@[simp] theorem state_callerFrame :
    (callerFrame evm expandBy).state = evm.state.recordAccountRead evm.message.currentTarget := rfl

@[simp] theorem substate_callerFrame : (callerFrame evm expandBy).substate = evm.substate := rfl

@[simp] theorem error_callerFrame : (callerFrame evm expandBy).error = evm.error := rfl

end Fields

section Failures

variable [GasMeter Meter]

/-! ## The failures of a call -/

omit [GasMeter Meter] in
/-- The pops of a call fail exactly on a stack that holds too few words, with an underflow.

CALL and CALLCODE pop 7 words, and DELEGATECALL and STATICCALL pop 6. -/
theorem popCallOperands_eq_error_iff {kind : CallKind} {evm : Evm fork Meter} {e : EvmError} :
    popCallOperands kind evm = .error e ↔
      evm.stack.val.length < (if kind.sendsValue then 7 else 6) ∧ e = .stackUnderflow := by
  rcases evm with ⟨pc, ⟨l, hl⟩, memory, code, valid, gas, running, message, output, returnData,
    state, substate, error⟩
  rcases l with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, l⟩⟩⟩⟩⟩⟩⟩ <;>
    cases kind <;>
    simp [popCallOperands, popCallValue, CallKind.sendsValue, popWord, Stack.pop, bind,
      Except.bind, pure, Except.pure, eq_comm]
  all_goals intros; omega

omit [GasMeter Meter] in
/-- The pops of a call change only the stack of the frame. -/
theorem popCallOperands_eq_ok {kind : CallKind} {evm after : Evm fork Meter}
    {call : CallOperands} (h : popCallOperands kind evm = .ok (call, after)) :
    after = { evm with stack := after.stack } := by
  obtain ⟨⟨_, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e3⟩, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e4⟩, h4, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e5⟩, h5, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e6⟩, h6, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e7⟩, h7, h⟩ := Base.bind_ok_iff.mp h
  cases h
  have pw : ∀ {a b : Evm fork Meter} {x : U256}, popWord a = .ok (x, b) →
      b = { a with stack := b.stack } := by
    intro a b x hp
    obtain ⟨⟨y, st⟩, -, hp⟩ := Base.bind_ok_iff.mp hp
    cases hp
    rfl
  have p3 : e3 = { e2 with stack := e3.stack } := by
    unfold popCallValue at h3
    split at h3
    · exact pw h3
    · cases h3
      rfl
  rw [pw h7, pw h6, pw h5, pw h4, p3, pw h2, pw h1]

omit [GasMeter Meter] in
/-- Whether an access to an address is cold does not depend on the stack.

The access keeps the gas of the frame. -/
theorem accessAddress_of_stack (evm : Evm fork Meter) (stack : Stack) (address : Base.Address) :
    (accessAddress { evm with stack } address).1 = (accessAddress evm address).1 ∧
      (accessAddress { evm with stack } address).2.gas = evm.gas := by
  unfold accessAddress
  split <;> exact ⟨rfl, rfl⟩

omit [GasMeter Meter] in
/-- The access to an address keeps the message of the frame. -/
theorem accessAddress_message (evm : Evm fork Meter) (address : Base.Address) :
    (accessAddress evm address).2.message = evm.message := by
  obtain ⟨_, h⟩ := accessAddress_snd evm address
  rw [h]

/-- The access to a delegate keeps the message of the frame. -/
theorem accessDelegation_message {evm after : Evm fork Meter} {address : Base.Address}
    {known : Nat} {callee : Callee} (h : accessDelegation evm address known = .ok (callee, after)) :
    after.message = evm.message := by
  rcases accessDelegation_steps h with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · rfl
  · exact accessAddress_message _ _

/-- The payment of a call keeps the message of the frame. -/
theorem payCall_message {kind : CallKind} {call : CallOperands}
    {memoryCost extraGas newAccount subCall : Nat} {evm after : Evm fork Meter}
    (h : payCall kind call memoryCost extraGas newAccount evm = .ok (subCall, after)) :
    after.message = evm.message := by
  rcases payCall_steps h with ⟨-, e1, e2, h1, h2, h3, rfl⟩ | ⟨-, h1, rfl⟩
  · exact (chargeGas_sameContext h3).message.trans
      ((chargeStateGas_sameContext h2).message.trans (chargeGas_sameContext h1).message)
  · exact (chargeGas_sameContext h1).message

/-- A call fails with an error that does not abort the run in three cases only, in this order. -/
theorem callStep_eq_error_iff {kind : CallKind} {evm : Evm fork Meter} {e : EvmError}
    -- The error `e` does not abort the run.
    (halts : e.aborts = false) :
    -- The step fails with `e` exactly in three cases; a later such error halts the frame instead.
    callStep kind evm = .error e ↔
      -- First, the stack holds fewer words than the call pops, and the error is an underflow.
      (evm.stack.val.length < (if kind.sendsValue then 7 else 6) ∧ e = .stackUnderflow) ∨
      -- Otherwise the operands `call` pop, and `after` is the frame after the pop.
      ∃ call after, popCallOperands kind evm = .ok (call, after) ∧
        -- Second, from Glamsterdam, the call is CALL with value in a static frame.
        ((fork ≥ .glamsterdam ∧ kind = .call ∧ evm.message.isStatic ∧ call.value ≠ 0 ∧
            -- The error is a write in a static context.
            e = .writeInStaticContext) ∨
          -- Third, the call is not CALL with value in a static frame.
          (¬(kind = .call ∧ evm.message.isStatic ∧ call.value ≠ 0) ∧
            -- The fork is Glamsterdam or later.
            fork ≥ .glamsterdam ∧
            -- The frame holds less gas than the price that the call knows before it reads.
            GasMeter.gasLeft evm.gas <
              -- The price is the access to the address.
              callBaseCost fork (accessAddress evm call.address).1 +
                -- It adds the price of the value.
                callValueCost fork call.value +
                -- It adds the growth of memory.
                (extendMemory evm.memory.size
                  [(call.inputStart, call.inputSize), (call.outputStart, call.outputSize)]).cost ∧
            -- The error is out of gas.
            e = .outOfGas)) := by
  rcases hp : popCallOperands kind evm with e' | ⟨call, after⟩
  · have under := popCallOperands_eq_error_iff.mp hp
    simp only [callStep_eq]
    simp only [hp, bind, Except.bind, Except.error.injEq, reduceCtorEq, false_and, exists_false,
      or_false]
    constructor
    · rintro rfl
      exact under
    · rintro ⟨-, rfl⟩
      exact under.2
  · have long : ¬evm.stack.val.length < (if kind.sendsValue then 7 else 6) := fun lt => by
      have := popCallOperands_eq_error_iff.mpr ⟨lt, rfl⟩
      rw [hp] at this
      cases this
    have key : ∀ P : CallOperands → Prop,
        (∃ c a, (.ok (call, after) : Except EvmError (CallOperands × Evm fork Meter)) =
          .ok (c, a) ∧ P c) ↔ P call := fun P => by
      constructor
      · rintro ⟨c, a, h, hc⟩
        cases h
        exact hc
      · exact fun hc => ⟨_, _, rfl, hc⟩
    rw [key, or_iff_right (fun h => long h.1)]
    obtain ⟨s, rfl⟩ : ∃ s, after = { evm with stack := s } := ⟨_, popCallOperands_eq_ok hp⟩
    simp only [callStep_eq]
    simp only [hp, bind, Except.bind]
    obtain ⟨access, gas⟩ := accessAddress_of_stack evm s call.address
    rw [access]
    by_cases hs : fork ≥ .glamsterdam ∧ kind = .call ∧ evm.message.isStatic ∧ call.value ≠ 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hs)]
      rw [show (throw .writeInStaticContext : Except EvmError Unit) = .error .writeInStaticContext
        from rfl]
      dsimp only
      constructor
      · intro h
        cases h
        exact .inl ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2, rfl⟩
      · rintro (⟨-, -, -, -, rfl⟩ | ⟨hn, -⟩)
        · rfl
        · exact absurd hs.2 hn
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]
      by_cases hg : fork ≥ .glamsterdam ∧ GasMeter.gasLeft evm.gas <
          callBaseCost fork (accessAddress evm call.address).1 + callValueCost fork call.value +
            (extendMemory evm.memory.size
              [(call.inputStart, call.inputSize), (call.outputStart, call.outputSize)]).cost
      · rw [checkGas, gas, ite_eq_left_of_eq_true _ _ (eq_true hg),
          show (throw .outOfGas : Except EvmError Unit) = .error .outOfGas from rfl]
        dsimp only
        constructor
        · intro h
          cases h
          exact .inr ⟨fun h => hs ⟨hg.1, h⟩, hg.1, hg.2, rfl⟩
        · rintro (h | ⟨-, -, -, rfl⟩)
          · exact absurd ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩ hs
          · rfl
      · rw [checkGas, gas, ite_eq_right_of_eq_false _ _ (eq_false hg),
          show (pure () : Except EvmError Unit) = .ok () from rfl]
        dsimp only
        rw [keepReads_eq_error, halts]
        constructor
        · rintro ⟨-, h⟩
          cases h
        · rintro (h | ⟨-, h1, h2, -⟩)
          · exact absurd ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩ hs
          · exact absurd ⟨h1, h2⟩ hg

/-- A static CALL with value runs no message, at every fork.

When its step succeeds, it gives a halted frame. -/
theorem callStep_of_static_value {evm after : Evm fork Meter} {call : CallOperands}
    {result : StepResult fork Meter} (hp : popCallOperands .call evm = .ok (call, after))
    (static : evm.message.isStatic = true) (hv : call.value ≠ 0)
    (h : callStep .call evm = .ok result) :
    ∃ halted e, result = .next (exceptionalHalt halted e) := by
  rw [callStep_eq] at h
  obtain ⟨⟨call', e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  rw [hp] at h1
  cases h1
  have m1 : after.message = evm.message := by rw [popCallOperands_eq_ok hp]
  dsimp only at h
  split at h
  · cases h
  have m2 := (accessAddress_message after call.address).trans m1
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
  · obtain ⟨⟨callee, e3⟩, h3, h⟩ := Base.bind_ok_iff.mp h
    rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
    · obtain ⟨⟨subCall, e4⟩, h4, h⟩ := Base.bind_ok_iff.mp h
      have m4 : e4.message = evm.message :=
        (payCall_message h4).trans ((accessDelegation_message h3).trans m2)
      unfold finishCall finishCallUsing at h
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, m4 ▸ static, hv⟩)] at h
      cases h
    · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

/-- From Glamsterdam, a static CALL with value fails right after its pops.

The error holds no frame, so the run halts the frame from before the step.

That frame holds no read of the call. -/
theorem callStep_of_static_value_of_glamsterdam {evm after : Evm fork Meter}
    {call : CallOperands} (glamsterdam : fork ≥ .glamsterdam)
    (hp : popCallOperands .call evm = .ok (call, after)) (static : evm.message.isStatic = true)
    (hv : call.value ≠ 0) : callStep .call evm = .error .writeInStaticContext :=
  (callStep_eq_error_iff rfl).mpr (.inr ⟨call, after, hp, .inl ⟨glamsterdam, rfl, static, hv, rfl⟩⟩)

/-! ## A call that runs no message -/

/-- A call that runs no message pushes 0, moves the program counter, and empties the return data.

It gets back `gas` and `reservoir`, and keeps memory, the state and the substate. -/
theorem skipCall_eq_ok {evm after : Evm fork Meter} {gas reservoir : Nat}
    (h : skipCall evm gas reservoir = .ok after) :
    ∃ stack : Stack, stack.val = 0 :: evm.stack.val ∧
      after = advance { evm with
        gas := GasMeter.credit evm.gas gas reservoir, returnData := .empty, stack } := by
  obtain ⟨_, h1, h⟩ := Base.bind_ok_iff.mp h
  cases h
  obtain ⟨stack, hs, h1⟩ := Base.bind_ok_iff.mp h1
  cases h1
  exact ⟨stack, (Stack.push_eq_ok_iff.mp hs).2, rfl⟩

/-- A call that lacks the value, or that the depth limit stops, ends as one that runs no message. -/
theorem finishCall_eq_skip {kind : CallKind} {call : CallOperands}
    -- The callee, the message gas, the state gas of a new account, the memory growth and the frame.
    {callee : Callee} {subCall newAccount expandBy : Nat} {evm : Evm fork Meter}
    -- The call is no CALL with a value from a static frame.
    (allowed : ¬(kind = .call ∧ evm.message.isStatic = true ∧ call.value ≠ 0))
    -- The current account holds less than the value, or the call goes past the depth limit.
    (skip : (evm.state.getAccount evm.message.currentTarget).balance < call.value ∨
      STACK_DEPTH_LIMIT < evm.message.depth + 1) :
    -- The calling frame refills the state gas of a new account, then skips the message.
    finishCall kind call callee subCall newAccount expandBy evm =
      .next <$> skipCall (refillStateGas (callerFrame evm expandBy) newAccount) subCall
        (GasMeter.reservoir evm.gas) := by
  unfold finishCall finishCallUsing
  rw [ite_eq_right_of_eq_false _ _ (eq_false allowed)]
  by_cases low : (evm.state.getAccount evm.message.currentTarget).balance < call.value
  · simp [callerFrame, recordAccountRead, low]
  · simp [callerFrame, recordAccountRead, low, genericCall, skip.resolve_left low]

/-- A call that lacks the value, or that the depth limit stops, runs no message. -/
theorem finishCall_of_skip {kind : CallKind} {call : CallOperands}
    -- The callee, the message gas, the state gas of a new account, the memory growth and the frame.
    {callee : Callee} {subCall newAccount expandBy : Nat} {evm : Evm fork Meter}
    -- The result of the step that ends the call.
    {result : StepResult fork Meter}
    -- The current account holds less than the value, or the call goes past the depth limit.
    (skip : (evm.state.getAccount evm.message.currentTarget).balance < call.value ∨
      evm.message.depth + 1 > STACK_DEPTH_LIMIT)
    -- The end of the call succeeds with `result`.
    (h : finishCall kind call callee subCall newAccount expandBy evm = .ok result) :
    -- The frame goes on with a state `after`.
    ∃ after stack, result = .next after ∧
      -- The new stack is the old one with 0 pushed.
      stack.val = 0 :: evm.stack.val ∧
      -- The frame moves the program counter, and its substate stays.
      after = advance { evm with
        -- Its memory grows by `expandBy`.
        memory := memoryExtend evm.memory expandBy
        -- It drains the reservoir, refills `newAccount` state gas, then credits `subCall` and it.
        gas := GasMeter.credit (GasMeter.refill (GasMeter.drain evm.gas) newAccount) subCall
          (GasMeter.reservoir evm.gas)
        -- Its state records a read of the current account.
        state := evm.state.recordAccountRead evm.message.currentTarget
        -- Its return data is empty.
        returnData := .empty
        -- It takes the new stack.
        stack } := by
  by_cases allowed : kind = .call ∧ evm.message.isStatic = true ∧ call.value ≠ 0
  · unfold finishCall finishCallUsing at h
    rw [ite_eq_left_of_eq_true _ _ (eq_true allowed)] at h
    cases h
  rw [finishCall_eq_skip allowed skip] at h
  cases hs : skipCall (refillStateGas (callerFrame evm expandBy) newAccount) subCall
      (GasMeter.reservoir evm.gas) with
  | error => rw [hs] at h; cases h
  | ok after =>
    rw [hs] at h
    cases h
    obtain ⟨stack, hst, rfl⟩ := skipCall_eq_ok hs
    exact ⟨_, stack, rfl, hst, rfl⟩

/-- The end of a paid call that returns a result either runs no message, or sends its message.

The call is then no CALL with a value from a static frame.

It runs no message exactly when the current account lacks the value or the depth limit stops it. -/
theorem finishCall_eq_ok {kind : CallKind} {call : CallOperands}
    -- The callee, the message gas, the state gas of a new account, the memory growth and the frame.
    {callee : Callee} {subCall newAccount expandBy : Nat} {evm : Evm fork Meter}
    -- The result of the step that ends the call.
    {result : StepResult fork Meter}
    -- The end of the call returns `result`.
    (h : finishCall kind call callee subCall newAccount expandBy evm = .ok result) :
    -- The call is no CALL with a value from a static frame.
    ¬(kind = .call ∧ evm.message.isStatic = true ∧ call.value ≠ 0) ∧
    -- The step sends no message, and the frame goes on with a state `after`.
    ((∃ after, result = .next after ∧
      -- The current account lacks the value, or the call goes past the depth limit.
      ((evm.state.getAccount evm.message.currentTarget).balance < call.value ∨
        evm.message.depth + 1 > STACK_DEPTH_LIMIT) ∧
      -- The calling frame gets back the message gas, the reservoir and the new account state gas.
      skipCall (refillStateGas (callerFrame evm expandBy) newAccount) subCall
        (GasMeter.reservoir evm.gas) = .ok after) ∨
      -- Or the current account holds the value, and the call stays within the depth limit.
      (call.value ≤ (evm.state.getAccount evm.message.currentTarget).balance ∧
        evm.message.depth + 1 ≤ STACK_DEPTH_LIMIT ∧
        -- The step sends the message of the call from the calling frame, and resumes that frame.
        result = .child (callerFrame evm expandBy)
          (callMessage kind call callee subCall (GasMeter.reservoir evm.gas)
            (callerFrame evm expandBy))
          (resumeCall fork (callerFrame evm expandBy) newAccount call.outputStart
            call.outputSize))) := by
  unfold finishCall finishCallUsing at h
  split at h
  · cases h
  rename_i allowed
  refine ⟨allowed, ?_⟩
  dsimp only at h
  split at h
  · rename_i balance
    obtain ⟨after, returned, rfl⟩ := Base.map_ok_iff.mp h
    exact .inl ⟨after, rfl, .inl balance, returned⟩
  · rename_i funded
    unfold genericCall at h
    split at h
    · rename_i depth
      obtain ⟨after, returned, rfl⟩ := Base.map_ok_iff.mp h
      exact .inl ⟨after, rfl, .inr depth, returned⟩
    · rename_i within
      cases h
      exact .inr ⟨Nat.le_of_not_lt funded, Nat.le_of_not_lt within, rfl⟩

/-! ## The caller after a callee that fails -/

/-- The caller after a callee that fails or reverts. -/
theorem resumeCall_of_error {caller child after : Evm fork Meter}
    -- The state gas of a new account and the output range of the call.
    {newAccount : Nat} {outputStart outputSize : U256}
    -- The callee ended with an error.
    (failed : child.error.isSome)
    -- The caller resumes after the callee with the state `after`.
    (h : resumeCall fork caller newAccount outputStart outputSize child = .ok after) :
    -- The new stack is the old one with 0 pushed.
    ∃ stack : Stack, stack.val = 0 :: caller.stack.val ∧
      -- The caller moves the program counter.
      after = advance { caller with
        -- It absorbs the failed meter of the callee and gets back `newAccount` state gas.
        gas := GasMeter.refill (GasMeter.absorb caller.gas child.gas false) newAccount
        -- It takes the state of the callee.
        state := child.state
        -- Its substate changes only in the touched accounts.
        substate := { caller.substate with
          touchedAccounts := touchedOnError fork caller child }
        -- The output of the callee becomes the return data.
        returnData := child.output
        -- It takes the new stack.
        stack
        -- The start of the output fills the output range.
        memory := memoryWrite caller.memory outputStart.toNat
          (child.output.extract 0 (min outputSize.toNat child.output.size)) } := by
  have hn : child.error.isNone = false := by
    cases e : child.error <;> simp_all
  obtain ⟨_, h1, h⟩ := Base.bind_ok_iff.mp h
  cases h
  obtain ⟨stack, hs, h1⟩ := Base.bind_ok_iff.mp h1
  cases h1
  simp only [hn, Bool.false_eq_true, ite_false] at hs ⊢
  have hst := (Stack.push_eq_ok_iff.mp hs).2
  simp only [incorporateChild_eq, hn, Bool.false_eq_true, ite_false, refillStateGas] at hst
  refine ⟨stack, hst, ?_⟩
  simp only [incorporateChild_eq, hn, Bool.false_eq_true, ite_false, refillStateGas]

/-- After a message that fails, the caller has the writes of its state before the call. -/
theorem resumeCall_processMessage_of_error [LawfulGasMeter Meter] {message : Message fork}
    -- The substate the message starts from, the caller, the callee and the caller after the call.
    {substate : Substate} {caller child after : Evm fork Meter}
    -- The callee holds at most the gas of the message.
    {used : GasMeter.gasHeld child.gas ≤ message.gas}
    -- The state gas of a new account and the output range of the call.
    {newAccount : Nat} {outputStart outputSize : U256}
    -- The message runs from the caller's state and ends with the frame `child`.
    (ran : processMessage fork message caller.state substate = .ok ⟨child, used⟩)
    -- The callee ended with an error.
    (failed : child.error.isSome)
    -- The caller resumes after the callee with the state `after`.
    (h : resumeCall fork caller newAccount outputStart outputSize child = .ok after) :
    -- The state after is a rollback of a state `ended` to the state of the caller.
    ∃ ended : TransactionState, after.state = ended.restoreTxState caller.state ∧
      -- The state after has the writes of the caller's state.
      SameWrites after.state caller.state ∧
      -- The state after has the account reads of `ended`.
      after.state.accountReads = ended.accountReads ∧
      -- The state after has the storage reads of `ended`.
      after.state.storageReads = ended.storageReads := by
  obtain ⟨ended, he⟩ := processMessage_state_of_error ran failed
  obtain ⟨stack, -, rfl⟩ := resumeCall_of_error failed h
  exact ⟨ended, he, he ▸ sameWrites_restoreTxState _ _, he ▸ rfl, he ▸ rfl⟩

end Failures

section Memory

variable [GasMeter Meter]

/-! ## The size of memory -/

/-- The caller's memory after a call has the size it had before the callee ran.

The output range must fit in the caller's memory when `outputSize` is not zero. -/
theorem size_resumeCall {caller child after : Evm fork Meter} {newAccount : Nat}
    {outputStart outputSize : U256}
    (fit : outputSize ≠ 0 → outputStart.toNat + outputSize.toNat ≤ caller.memory.size)
    (h : resumeCall fork caller newAccount outputStart outputSize child = .ok after) :
    after.memory.size = caller.memory.size := by
  obtain ⟨e, h1, h⟩ := Base.bind_ok_iff.mp h
  cases h
  obtain ⟨_, -, h1⟩ := Base.bind_ok_iff.mp h1
  cases h1
  have hc : (incorporateChild fork caller child).memory = caller.memory := by
    rw [incorporateChild_eq]
  have hm : (if child.error.isNone then incorporateChild fork caller child
      else refillStateGas (incorporateChild fork caller child) newAccount).memory =
      caller.memory := by
    split <;> exact hc
  simp only [advance]
  rw [hm]
  refine size_memoryWrite_of_fit fun hz => ?_
  have hsize : (child.output.extract 0 (min outputSize.toNat child.output.size)).size =
      min outputSize.toNat child.output.size := by
    simp only [ByteArray.size_extract]
    omega
  have hnz : outputSize ≠ 0 := by
    rintro rfl
    exact hz (by rw [hsize]; simp)
  have := fit hnz
  omega

/-- The access to a delegate keeps memory. -/
theorem memory_accessDelegation {evm after : Evm fork Meter} {address : Base.Address}
    {known : Nat} {callee : Callee} (h : accessDelegation evm address known = .ok (callee, after)) :
    after.memory = evm.memory := by
  rcases accessDelegation_steps h with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · rfl
  · exact memory_accessAddress _ _

/-- The payment of a call keeps memory. -/
theorem memory_payCall {kind : CallKind} {call : CallOperands}
    {memoryCost extraGas newAccount subCall : Nat} {evm after : Evm fork Meter}
    (h : payCall kind call memoryCost extraGas newAccount evm = .ok (subCall, after)) :
    after.memory = evm.memory := by
  rcases payCall_steps h with ⟨-, e1, e2, h1, h2, h3, rfl⟩ | ⟨-, h1, rfl⟩
  · rw [memory_chargeGas h3, memory_chargeStateGas h2, memory_chargeGas h1]
  · exact memory_chargeGas h1

/-- A call pays the gas it passes on and the price of the growth of memory.

A call with value also pays the part of the price of the value beyond the stipend.

The extra price must cover the price of the value. -/
theorem payCall_gasHeld_le [LawfulGasMeter Meter] {kind : CallKind} {call : CallOperands}
    {memoryCost extraGas newAccount subCall : Nat} {evm after : Evm fork Meter}
    (above : callValueCost fork call.value ≤ extraGas)
    (h : payCall kind call memoryCost extraGas newAccount evm = .ok (subCall, after)) :
    GasMeter.gasHeld after.gas + subCall + memoryCost +
        (if call.value = 0 then 0 else callValueCost fork call.value - CALL_STIPEND) ≤
      GasMeter.gasHeld evm.gas := by
  rcases payCall_steps h with ⟨-, e1, e2, h1, h2, h3, rfl⟩ | ⟨-, h1, rfl⟩
  · have paid := (((chargeGas_pays h1).trans (chargeStateGas_pays h2)).trans
      (chargeGas_pays h3)).gasHeld
    rw [subCall_eq_cost_add_stipend]
    by_cases hv : call.value = 0
    · simp only [hv, ↓reduceIte] at paid ⊢
      omega
    · have := stipend_lt_callValueCost (fork := fork) hv
      simp only [hv, ↓reduceIte] at paid ⊢
      omega
  · have paid := (chargeGas_pays h1).gasHeld
    simp only [messageCallGas, messageCallGasUsing] at paid ⊢
    by_cases hv : call.value = 0
    · simp only [hv, ↓reduceIte] at paid ⊢
      omega
    · have := stipend_lt_callValueCost (fork := fork) hv
      simp only [hv, ↓reduceIte] at paid ⊢
      omega

/-- A call keeps the size of memory a multiple of 32, and so does the caller after the callee.

The call grows memory for its input and output ranges before the callee runs.

So the output that the caller copies back fits in memory, whatever frame ends the callee. -/
theorem memoryAligned_callStep {kind : CallKind} {evm : Evm fork Meter}
    {result : StepResult fork Meter} (hmod : evm.memory.size % 32 = 0)
    (h : callStep kind evm = .ok result) : result.MemoryAligned := by
  rw [callStep_eq] at h
  obtain ⟨⟨call, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  have m1 : e1.memory = evm.memory := by rw [popCallOperands_eq_ok h1]
  dsimp only at h
  split at h
  · cases h
  let e2 := (accessAddress e1 call.address).2
  have m2 : e2.memory = evm.memory := (memory_accessAddress e1 call.address).trans m1
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  refine memoryAligned_keepReads (evm := recordAccountRead e2 call.address)
    (show e2.memory.size % 32 = 0 by rw [m2]; exact hmod) (fun r hr => ?_) h
  obtain ⟨⟨callee, e3⟩, h3, hr⟩ := Base.bind_ok_iff.mp hr
  have m3 : e3.memory = evm.memory := (memory_accessDelegation h3).trans (by exact m2)
  refine memoryAligned_keepReads (show e3.memory.size % 32 = 0 by rw [m3]; exact hmod)
    (fun r hr => ?_) hr
  obtain ⟨⟨subCall, e4⟩, h4, hr⟩ := Base.bind_ok_iff.mp hr
  have m4 : e4.memory = e1.memory := ((memory_payCall h4).trans m3).trans m1.symm
  have hmod1 : e1.memory.size % 32 = 0 := by rw [m1]; exact hmod
  -- Memory grows for both ranges, from a size that is a multiple of 32.
  have grown : (memoryExtend e4.memory (extendMemory e1.memory.size
      [(call.inputStart, call.inputSize), (call.outputStart, call.outputSize)]).expandBy).size %
        32 = 0 := by
    rw [m4]
    exact size_memoryExtend_mod hmod1 _
  rcases finishCall_eq_ok hr with ⟨-, ⟨after, rfl, -, hs⟩ | ⟨-, -, rfl⟩⟩
  · -- The call is skipped: the frame keeps the memory of the caller, grown for both ranges.
    obtain ⟨stack, -, rfl⟩ := skipCall_eq_ok hs
    exact grown
  intro child after hresume
  rw [size_resumeCall (fun hnz => ?_) hresume]
  · exact grown
  simp only [memory_callerFrame, size_memoryExtend, m4]
  exact le_add_expandBy_of_mod hmod1 _ (call.outputStart, call.outputSize) (by simp) hnz

end Memory

/-- The access to a delegate keeps the gas. -/
theorem gas_accessDelegation [GasMeter Meter] {evm after : Evm fork Meter}
    {address : Base.Address} {known : Nat} {callee : Callee}
    (h : accessDelegation evm address known = .ok (callee, after)) : after.gas = evm.gas := by
  rcases accessDelegation_steps h with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · rfl
  · exact (accessAddress_of_stack _ _ _).2

/-- A call delegated to an address that the transaction maps to a precompile runs no code. -/
theorem processMessage_callMessage_of_delegatedPrecompile [GasMeter Meter] [LawfulGasMeter Meter]
    -- The call, its callee, and the gas and the reservoir that it passes on.
    {kind : CallKind} {call : CallOperands} {callee : Callee} {subCall reservoir : Nat}
    -- The calling frame, and the state, substate and meter that the message starts with.
    {evm : Evm fork Meter} {state : TransactionState} {substate : Substate} {meter : Meter}
    -- The meter holds at most the gas of the message.
    {held : GasMeter.gasHeld meter ≤ (callMessage kind call callee subCall reservoir evm).gas}
    -- The frame at the end of the message, which holds at most the gas of the message.
    {ended : { after : Evm fork Meter //
      GasMeter.gasHeld after.gas ≤ (callMessage kind call callee subCall reservoir evm).gas }}
    -- The callee is a delegation, and `precompile` is an address.
    {precompile : Base.Address} (hdel : callee.delegated = true)
    -- The transaction maps the code address of the callee to the address `precompile`.
    (hmap : evm.message.txEnv.precompiles callee.codeAddress = some precompile)
    -- The address `precompile` is a precompile of the fork.
    (hpre : Precompiles.isPrecompile fork precompile.toU256.toNat = true)
    -- The message of the call runs and ends with the frame `ended`.
    (h : processMessage fork (callMessage kind call callee subCall reservoir evm) state substate
      meter held = .ok ended) :
    -- The message ends with no error.
    ended.val.error = none ∧
      -- The output is empty.
      ended.val.output = .empty ∧
      -- The meter is the one it started with.
      ended.val.gas = meter :=
  processMessage_of_disablePrecompiles (precompileAddress_of_precompiles rfl hmap hpre) hdel h

end EthLib.Execution.Evm
