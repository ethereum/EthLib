module

public import EthLib.Execution.Proofs.Evm.Call.Create
public import EthLib.Execution.Proofs.State.Tracker

/-!
# Proofs: the reads of call and creation preparation

The results describe the next frame or the caller before its child runs.

[EIP-7928][bal] keeps the reads of a call target and of the delegate that it resolves.

They stay even when the call then fails its balance or depth check.

[EIP-7928][halt] also keeps every account read when the frame then halts.

[bal]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#eip-7702-delegation
[halt]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#edge-cases-normative
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Fork U256)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-! ## The calls -/

/-- Resolving a delegation adds exactly its delegate's account read. -/
theorem state_accessDelegation {evm after : Evm fork Meter} {address : Address} {known : Nat}
    {callee : Callee}
    -- Resolving the delegation at `address` succeeds with `callee` and the frame `after`.
    (h : accessDelegation evm address known = .ok (callee, after)) :
    -- The state of `after` is the following one.
    after.state =
      match (generalizing := false) (if fork ≥ .pectra ∧ !isProtocolVerifier fork address then
        ((evm.state.getAccountCode address).mapError EvmError.state).toOption.bind (
          delegatedAddress fork) else none) with
      -- Only the delegate is recorded, once its gas check passes.
      | some delegate => evm.state.recordAccountRead delegate
      -- With no delegate, it keeps the transaction state.
      | none => evm.state := by
  unfold accessDelegation at h
  obtain ⟨code, hcode, h⟩ := Base.bind_ok_iff.mp h
  simp only [hcode, Except.toOption, Option.bind_some]
  dsimp only at h
  cases hd : (if fork ≥ .pectra ∧ !isProtocolVerifier fork address then
      delegatedAddress fork code else none) with
  | none =>
    simp only [hd] at h ⊢
    cases h
    rfl
  | some delegate =>
    simp only [hd] at h ⊢
    obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    cases h
    change (accessAddress evm delegate).2.state.recordAccountRead delegate = _
    rw [state_accessAddress]

/-- Resolving a delegation halts its frame only from Glamsterdam, when the frame lacks the gas.

That gas is the price known before and the price of the access to the delegate.

Every other failure aborts the whole execution. -/
theorem accessDelegation_halt {evm : Evm fork Meter} {address : Address} {known : Nat}
    {e : EvmError}
    -- The resolution of the delegation fails with `e`.
    (h : accessDelegation evm address known = .error e)
    -- The error `e` halts the frame rather than the whole execution.
    (keep : e.aborts = false) :
    -- The fork is Glamsterdam or later, and the frame ran out of gas.
    fork ≥ .glamsterdam ∧ e = .outOfGas ∧
      ∃ delegate, (if fork ≥ .pectra ∧ !isProtocolVerifier fork address then
          ((evm.state.getAccountCode address).mapError EvmError.state).toOption.bind (
            delegatedAddress fork)
        else none) = some delegate ∧
        -- The gas left is below the known price plus the access to the delegate.
        GasMeter.gasLeft (accessAddress evm delegate).2.gas <
          known + accountAccessCost fork (accessAddress evm delegate).1 := by
  unfold accessDelegation at h
  rcases Base.bind_eq_error h with h | ⟨code, hcode, h⟩
  · rw [aborts_of_getAccountCode h] at keep
    cases keep
  simp only [hcode, Except.toOption, Option.bind_some]
  dsimp only at h
  cases hd : (if fork ≥ .pectra ∧ !isProtocolVerifier fork address then
      delegatedAddress fork code else none) with
  | none =>
    simp only [hd] at h
    cases h
  | some delegate =>
    simp only [hd] at h
    rcases Base.bind_eq_error h with h | ⟨_, -, h⟩
    · unfold checkGas at h
      split at h
      · rename_i glamsterdam
        cases h
        exact ⟨glamsterdam.1, rfl, delegate, rfl, glamsterdam.2⟩
      · cases h
    · rcases Base.bind_eq_error h with h | ⟨_, -, h⟩
      · rw [aborts_of_getAccountCode h] at keep
        cases keep
      · cases h

/-! ## The delegated branch -/

-- The callee and frame of a call to a delegated account, from the definition.
private theorem accessDelegation_of_delegate {evm after : Evm fork Meter} {address : Address}
    -- The price known before the state is read, and the resolved callee.
    {known : Nat} {callee : Callee}
    -- Resolving the delegation of `address` succeeds with the callee and the frame `after`.
    (h : accessDelegation evm address known = .ok (callee, after))
    -- The fork is Pectra or later.
    (pectra : fork ≥ .pectra)
    -- From Hegotá a protocol verifier is not resolved through its delegation.
    (verifier : isProtocolVerifier fork address = false)
    -- The account at `address` holds the code `code`.
    {code : ByteArray} (hc : evm.state.getCode (evm.state.getAccount address).codeHash = .ok code)
    {delegate : Address} (hd : delegatedAddress fork code = some delegate) :
    -- The delegate holds a code `delegateCode`.
    ∃ delegateCode, (evm.state.getAccountCode delegate).mapError EvmError.state = .ok delegateCode ∧
      -- The callee runs that code at the delegate, as delegated, at the price of its access.
      callee = ⟨delegate, delegateCode, true,
        accountAccessCost fork (accessAddress evm delegate).1⟩ ∧
      -- The frame is the frame after the access to the delegate, with its account read recorded.
      after = recordAccountRead (accessAddress evm delegate).2 delegate := by
  unfold accessDelegation at h
  obtain ⟨read, hread, h⟩ := Base.bind_ok_iff.mp h
  have hsame : read = code := by
    unfold TransactionState.getAccountCode at hread
    rw [hc] at hread
    exact (Except.ok.inj hread).symm
  subst hsame
  dsimp only at h
  simp only [pectra, verifier, hd, Bool.not_false, and_self, ite_true] at h
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨delegateCode, hdc, h⟩ := Base.bind_ok_iff.mp h
  cases h
  refine ⟨delegateCode, ?_, rfl, rfl⟩
  rw [← hdc]
  unfold TransactionState.getAccountCode recordAccountRead
  rw [state_accessAddress]
  rfl

/-- From Pectra, a call to an account whose code delegates runs the code at the delegate.

The address is not a protocol verifier. -/
theorem accessDelegation_codeAddress_of_delegate {evm after : Evm fork Meter}
    {address : Address} {known : Nat} {callee : Callee}
    (h : accessDelegation evm address known = .ok (callee, after)) (pectra : fork ≥ .pectra)
    -- From Hegotá a protocol verifier is not resolved through its delegation.
    (verifier : isProtocolVerifier fork address = false)
    {code : ByteArray} (hc : evm.state.getCode (evm.state.getAccount address).codeHash = .ok code)
    {delegate : Address} (hd : delegatedAddress fork code = some delegate) :
    callee.codeAddress = delegate := by
  obtain ⟨_, -, rfl, -⟩ := accessDelegation_of_delegate h pectra verifier hc hd
  rfl

/-- From Pectra, a call to an account whose code delegates is marked delegated.

So a precompile at the delegate does not run.

The address is not a protocol verifier. -/
theorem accessDelegation_delegated_of_delegate {evm after : Evm fork Meter}
    {address : Address} {known : Nat} {callee : Callee}
    (h : accessDelegation evm address known = .ok (callee, after)) (pectra : fork ≥ .pectra)
    -- From Hegotá a protocol verifier is not resolved through its delegation.
    (verifier : isProtocolVerifier fork address = false)
    {code : ByteArray} (hc : evm.state.getCode (evm.state.getAccount address).codeHash = .ok code)
    {delegate : Address} (hd : delegatedAddress fork code = some delegate) :
    callee.delegated = true := by
  obtain ⟨_, -, rfl, -⟩ := accessDelegation_of_delegate h pectra verifier hc hd
  rfl

/-- From Pectra, a call to an account whose code delegates runs the code that the delegate holds.

That code is read one level deep: when it is a delegation indicator too, it is not followed.

The address is not a protocol verifier. -/
theorem accessDelegation_code_of_delegate {evm after : Evm fork Meter}
    {address : Address} {known : Nat} {callee : Callee}
    (h : accessDelegation evm address known = .ok (callee, after)) (pectra : fork ≥ .pectra)
    -- From Hegotá a protocol verifier is not resolved through its delegation.
    (verifier : isProtocolVerifier fork address = false)
    {code : ByteArray} (hc : evm.state.getCode (evm.state.getAccount address).codeHash = .ok code)
    {delegate : Address} (hd : delegatedAddress fork code = some delegate)
    {delegateCode : ByteArray}
    (hdc : evm.state.getCode (evm.state.getAccount delegate).codeHash = .ok delegateCode) :
    callee.code = delegateCode := by
  obtain ⟨read, hread, rfl, -⟩ := accessDelegation_of_delegate h pectra verifier hc hd
  unfold TransactionState.getAccountCode at hread
  rw [hdc] at hread
  exact (Except.ok.inj hread).symm

/-- From Pectra, a call to an account whose code delegates prices the access to the delegate.

It is the warm price when the delegate is in the accessed addresses, else the cold price.

The address is not a protocol verifier. -/
theorem accessDelegation_accessCost_of_delegate {evm after : Evm fork Meter}
    {address : Address} {known : Nat} {callee : Callee}
    (h : accessDelegation evm address known = .ok (callee, after)) (pectra : fork ≥ .pectra)
    -- From Hegotá a protocol verifier is not resolved through its delegation.
    (verifier : isProtocolVerifier fork address = false)
    {code : ByteArray} (hc : evm.state.getCode (evm.state.getAccount address).codeHash = .ok code)
    {delegate : Address} (hd : delegatedAddress fork code = some delegate) :
    callee.accessCost =
      accountAccessCost fork (decide (delegate ∉ evm.substate.accessedAddresses)) := by
  obtain ⟨_, -, rfl, -⟩ := accessDelegation_of_delegate h pectra verifier hc hd
  rw [← accessAddress_fst (Nat.le_trans (by decide) pectra)]

/-- From Pectra, a call to an account whose code delegates adds the delegate to the accessed set.

The address is not a protocol verifier.
-/
theorem mem_accessedAddresses_accessDelegation_of_delegate {evm after : Evm fork Meter}
    {address : Address} {known : Nat} {callee : Callee}
    (h : accessDelegation evm address known = .ok (callee, after)) (pectra : fork ≥ .pectra)
    -- From Hegotá a protocol verifier is not resolved through its delegation.
    (verifier : isProtocolVerifier fork address = false)
    {code : ByteArray} (hc : evm.state.getCode (evm.state.getAccount address).codeHash = .ok code)
    {delegate : Address} (hd : delegatedAddress fork code = some delegate) :
    delegate ∈ after.substate.accessedAddresses := by
  obtain ⟨_, -, -, rfl⟩ := accessDelegation_of_delegate h pectra verifier hc hd
  exact mem_accessAddress (Nat.le_trans (by decide) pectra) evm delegate

/-- Paying for a call keeps the whole transaction state, including every read. -/
theorem state_payCall {kind : CallKind} {call : CallOperands}
    {memoryCost extraGas newAccount subCall : Nat} {evm after : Evm fork Meter}
    (h : payCall kind call memoryCost extraGas newAccount evm = .ok (subCall, after)) :
    after.state = evm.state := by
  rcases payCall_steps h with ⟨-, e1, e2, h1, h2, h3, rfl⟩ | ⟨-, h1, rfl⟩
  · exact (chargeGas_sameContext h3).state.trans
      ((chargeStateGas_sameContext h2).state.trans (chargeGas_sameContext h1).state)
  · exact (chargeGas_sameContext h1).state

private theorem state_skipCall {evm after : Evm fork Meter} {gas reservoir : Nat}
    (h : skipCall evm gas reservoir = .ok after) : after.state = evm.state := by
  obtain ⟨_, -, rfl⟩ := skipCall_eq_ok h
  rfl

/-- A call that has paid keeps the transaction state, whether it runs a message or not. -/
theorem state_genericCall {evm : Evm fork Meter} {message : Message fork}
    {newAccount : Nat} {outputStart outputSize : Base.U256} {result : StepResult fork Meter}
    (h : genericCall evm message newAccount outputStart outputSize = .ok result) :
    match (generalizing := false) result with
    | .next after | .child after _ _ => after.state = evm.state := by
  unfold genericCall at h
  split at h
  · obtain ⟨after, hs, rfl⟩ := Base.map_ok_iff.mp h
    have same := state_skipCall hs
    exact same
  · cases h
    rfl

/-- Finishing a call adds exactly the current account's read, before its balance and depth checks.
-/
theorem state_finishCall {kind : CallKind} {call : CallOperands} {callee : Callee}
    {subCall newAccount expandBy : Nat} {evm : Evm fork Meter} {result : StepResult fork Meter}
    (h : finishCall kind call callee subCall newAccount expandBy evm = .ok result) :
    match (generalizing := false) result with
    | .next after | .child after _ _ =>
      after.state = evm.state.recordAccountRead evm.message.currentTarget := by
  unfold finishCall finishCallUsing at h
  split at h
  · cases h
  dsimp only at h
  split at h
  · obtain ⟨after, hs, rfl⟩ := Base.map_ok_iff.mp h
    have same := state_skipCall hs
    exact same
  · exact state_genericCall h

/-- A call records its target, a resolved delegate, and then the current account.

Call preparation only adds account reads. -/
theorem state_callStep {kind : CallKind} {evm popped : Evm fork Meter} {call : CallOperands}
    -- The result of the step.
    {result : StepResult fork Meter}
    -- Popping the operands of the call gives `call` and the frame `popped`.
    (pop : popCallOperands kind evm = .ok (call, popped))
    -- The call step succeeds with `result`.
    (h : callStep kind evm = .ok result) :
    let resolved := if fork ≥ .pectra ∧ !isProtocolVerifier fork call.address then
      ((evm.state.getAccountCode call.address).mapError EvmError.state).toOption.bind (
        delegatedAddress fork) else none
    -- A call records its target, once its gas check passes, before resolving a delegation.
    let target := evm.state.recordAccountRead call.address
    -- The state with the target read and the read of any resolved delegate.
    let delegated := match (generalizing := false) resolved with
      | some delegate => target.recordAccountRead delegate
      | none => target
    match (generalizing := false) result with
    | .next after =>
      -- A halt on the gas check of a delegate, before it is read, needs Glamsterdam.
      (fork ≥ .glamsterdam ∧
        -- A delegate is resolved.
        (∃ delegate, resolved = some delegate) ∧
        -- The halt keeps the target read alone.
        after.state = target ∧
        -- The error is out of gas.
        after.error = some .outOfGas) ∨
      -- A halt after delegation keeps any delegate read too.
      (after.state = delegated ∧
        -- Its error does not abort the execution.
        ∃ e, e.aborts = false ∧ after.error = some e) ∨
      -- Then it reads the current account's balance, before deciding whether to run a message.
      after.state = delegated.recordAccountRead evm.message.currentTarget
    -- A child is sent only after the current account is read.
    | .child caller _ _ =>
      caller.state = delegated.recordAccountRead evm.message.currentTarget := by
  have pstate : popped.state = evm.state := by rw [popCallOperands_eq_ok pop]
  have pmessage : popped.message = evm.message := by rw [popCallOperands_eq_ok pop]
  have accessedState : (accessAddress popped call.address).2.state = evm.state :=
    (state_accessAddress _ _).trans pstate
  have accessedMessage : (accessAddress popped call.address).2.message = evm.message :=
    (accessAddress_message _ _).trans pmessage
  let read := recordAccountRead (accessAddress popped call.address).2 call.address
  have readState : read.state = evm.state.recordAccountRead call.address := by
    change ((accessAddress popped call.address).2.state.recordAccountRead call.address) = _
    rw [accessedState]
  have readMessage : read.message = evm.message := accessedMessage
  have readCode : (read.state.getAccountCode call.address).mapError EvmError.state =
      (evm.state.getAccountCode call.address).mapError EvmError.state := by
    simp only [TransactionState.getAccountCode, read, recordAccountRead,
      State.TransactionState.getAccount_recordAccountRead,
      State.TransactionState.getCode_recordAccountRead, accessedState]
  rw [callStep_eq] at h
  simp only [pop, bind, Except.bind] at h
  split at h
  · simp only [throw, throwThe, MonadExceptOf.throw] at h
    cases h
  -- A pure context fails a call to an impure callee.
  split at h
  · simp only [throw, throwThe, MonadExceptOf.throw] at h
    cases h
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  rcases keepReads_eq_ok_halt h with h | ⟨e, he, keep, rfl⟩
  · obtain ⟨⟨callee, resolved⟩, hd, h⟩ := Base.bind_ok_iff.mp h
    have resolvedState := state_accessDelegation hd
    change resolved.state = _ at resolvedState
    rw [readCode, readState] at resolvedState
    have resolvedMessage : resolved.message = evm.message :=
      (accessDelegation_message hd).trans readMessage
    dsimp only at h
    rcases keepReads_eq_ok_halt h with h | ⟨e, -, keep, rfl⟩
    · obtain ⟨⟨subCall, paid⟩, hp, h⟩ := Base.bind_ok_iff.mp h
      have state := state_finishCall h
      have paidState := (state_payCall hp).trans resolvedState
      have paidMessage := (payCall_message hp).trans resolvedMessage
      cases result with
      | next after => exact .inr (.inr (by simpa only [paidState, paidMessage] using state))
      | child caller message resume =>
        simpa only [paidState, paidMessage] using state
    · exact .inr (.inl ⟨resolvedState, e, keep, rfl⟩)
  · rcases Base.bind_eq_error (α := Callee × Evm fork Meter) (β := StepResult fork Meter) he with
      he | ⟨⟨_, _⟩, -, he⟩
    · obtain ⟨glamsterdam, outOfGas, delegate, hd, -⟩ := accessDelegation_halt he keep
      rw [readCode] at hd
      subst outOfGas
      exact .inl ⟨glamsterdam, ⟨delegate, hd⟩, readState, rfl⟩
    · dsimp only at he
      rw [(keepReads_eq_error.mp he).2] at keep
      cases keep

/-! ## The creations -/

/-- A creation that has paid reads its sender first, before the checks on the sender and the depth.
-/
theorem state_launchCreate {evm : Evm fork Meter} {value : U256} {initCode : ByteArray}
    -- The optional salt of CREATE2, and the result of the step.
    {salt : Option U256} {result : StepResult fork Meter}
    -- Launching the creation succeeds with `result`.
    (h : launchCreate evm value initCode salt = .ok result) :
    -- The current account, which is the sender.
    let current := evm.message.currentTarget
    -- The account of the sender.
    let sender := evm.state.getAccount current
    -- The state with the read of the sender.
    let senderRead := evm.state.recordAccountRead current
    -- The value exceeds the balance, the nonce is maximal, or the child depth exceeds the limit.
    ((sender.balance < value ∨ sender.nonce = MAX_NONCE ∨
        evm.message.depth + 1 > STACK_DEPTH_LIMIT) ∧
      -- The step then runs no message and keeps only the read of the sender.
      ∃ after, result = .next after ∧ after.state = senderRead) ∨
    -- Otherwise the value is at most the balance.
    (value ≤ sender.balance ∧
      -- The nonce of the sender is not maximal.
      sender.nonce ≠ MAX_NONCE ∧
      -- The child depth is at most the limit.
      evm.message.depth + 1 ≤ STACK_DEPTH_LIMIT ∧
      -- The step derives the new address.
      ∃ address, creationAddress current sender.nonce salt initCode = .ok address ∧
        -- The state with the reads of the sender and of the new address.
        let both := senderRead.recordAccountRead address
        match (generalizing := false) result with
        | .next after =>
          -- A halt keeps both reads, with an error that does not abort the execution.
          (after.state = both ∧ ∃ e, e.aborts = false ∧ after.error = some e) ∨
          -- At an address that is not deployable, it runs no message.
          (evm.state.accountDeployable address = false ∧
            -- It keeps both reads and the new nonce.
            both.incrementNonce fork current = .ok after.state)
        -- At a deployable address, it sends a message.
        | .child caller _ _ =>
          evm.state.accountDeployable address = true ∧
            -- The caller keeps both reads and the new nonce.
            both.incrementNonce fork current = .ok caller.state) := by
  dsimp only
  by_cases fails : (evm.state.getAccount evm.message.currentTarget).balance < value ∨
      (evm.state.getAccount evm.message.currentTarget).nonce = MAX_NONCE ∨
      evm.message.depth + 1 > STACK_DEPTH_LIMIT
  · obtain ⟨after, rfl, hstate, -⟩ := launchCreate_of_preflight fails h
    exact .inl ⟨fails, after, rfl, hstate⟩
  · have hbal : value ≤ (evm.state.getAccount evm.message.currentTarget).balance :=
      BitVec.not_lt.mp fun hlt => fails (.inl hlt)
    have hnonce : (evm.state.getAccount evm.message.currentTarget).nonce ≠ MAX_NONCE :=
      fun hn => fails (.inr (.inl hn))
    have hdepth : evm.message.depth + 1 ≤ STACK_DEPTH_LIMIT :=
      Nat.not_lt.mp fun hd => fails (.inr (.inr hd))
    unfold launchCreate launchCreateUsing at h
    dsimp only at h
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by exact fails))] at h
    obtain ⟨address, haddr, h⟩ := Base.bind_ok_iff.mp h
    let read := recordAccountRead (accessAddress
      (recordAccountRead { evm with returnData := .empty } evm.message.currentTarget) address).2
      address
    have readState : read.state =
        (evm.state.recordAccountRead evm.message.currentTarget).recordAccountRead address := by
      change (accessAddress _ _).2.state.recordAccountRead address = _
      rw [state_accessAddress]
      rfl
    rcases keepReads_eq_ok_halt h with hr | ⟨e, -, keep, rfl⟩
    · obtain ⟨e1, h1, hr⟩ := Base.bind_ok_iff.mp hr
      obtain ⟨e2, h2, hr⟩ := Base.bind_ok_iff.mp hr
      obtain ⟨state, hinc, hr⟩ := Base.bind_ok_iff.mp hr
      have s2 : e2.state =
          (evm.state.recordAccountRead evm.message.currentTarget).recordAccountRead address :=
        (chargeGas_sameContext h2).state.trans
          ((chargeStateGas_sameContext h1).state.trans readState)
      have hinc' :
          ((evm.state.recordAccountRead evm.message.currentTarget).recordAccountRead
            address).incrementNonce fork evm.message.currentTarget = .ok state :=
        s2 ▸ Base.mapError_ok_iff.mp hinc
      have hdep : e2.state.accountDeployable address = evm.state.accountDeployable address := by
        rw [s2]
        rfl
      split at hr
      · rename_i dep
        cases hr
        exact .inr ⟨hbal, hnonce, hdepth, address, haddr, hdep ▸ dep, hinc'⟩
      · rename_i ndep
        obtain ⟨e3, h3, hr⟩ := Base.bind_ok_iff.mp hr
        cases hr
        have hdepFalse : evm.state.accountDeployable address = false :=
          Bool.eq_false_iff.mpr (hdep ▸ ndep)
        have s3 : (advance e3).state = state := (pushWord_sameContext h3).state
        exact .inr ⟨hbal, hnonce, hdepth, address, haddr, .inr ⟨hdepFalse, s3 ▸ hinc'⟩⟩
    · exact .inr ⟨hbal, hnonce, hdepth, address, haddr, .inl ⟨readState, e, keep, rfl⟩⟩

private theorem reads_incrementNonce_recordAccountRead {tx state : State.TransactionState}
    {current address : Address}
    (h : ((tx.recordAccountRead current).recordAccountRead address).incrementNonce
      fork current = .ok state) :
    state.accountReads = (tx.accountReads.insert current).insert address ∧
      state.storageReads = tx.storageReads := by
  obtain ⟨ha, hs⟩ := State.TransactionState.reads_incrementNonce h
  refine ⟨?_, hs⟩
  rw [ha]
  ext a
  simp [State.TransactionState.recordAccountRead, Std.ExtTreeSet.mem_insert, or_left_comm]

/-- A creation that has paid adds its sender to the account reads, and keeps the storage reads. -/
theorem reads_launchCreate {evm : Evm fork Meter} {value : U256} {initCode : ByteArray}
    -- The optional salt of CREATE2, and the result of the step.
    {salt : Option U256} {result : StepResult fork Meter}
    -- Launching the creation succeeds with `result`.
    (h : launchCreate evm value initCode salt = .ok result) :
    -- The current account, which is the sender.
    let current := evm.message.currentTarget
    -- The account of the sender.
    let sender := evm.state.getAccount current
    -- The value exceeds the balance, the nonce is maximal, or the child depth exceeds the limit.
    ((sender.balance < value ∨ sender.nonce = MAX_NONCE ∨
        evm.message.depth + 1 > STACK_DEPTH_LIMIT) ∧
      -- The step then goes on in the same frame.
      ∃ after, result = .next after ∧
        -- The sender joins the account reads.
        after.state.accountReads = evm.state.accountReads.insert current ∧
        -- The storage reads stay.
        after.state.storageReads = evm.state.storageReads) ∨
    -- Otherwise the value is at most the balance.
    (value ≤ sender.balance ∧
      -- The nonce of the sender is not maximal.
      sender.nonce ≠ MAX_NONCE ∧
      -- The child depth is at most the limit.
      evm.message.depth + 1 ≤ STACK_DEPTH_LIMIT ∧
      -- The step derives the new address.
      ∃ address, creationAddress current sender.nonce salt initCode = .ok address ∧
        -- The step may halt, find a collision at the new address, or send a message.
        match (generalizing := false) result with
        | .next after | .child after _ _ =>
          -- The sender and the new address join the account reads.
          after.state.accountReads = (evm.state.accountReads.insert current).insert address ∧
            -- The storage reads stay.
            after.state.storageReads = evm.state.storageReads) := by
  rcases state_launchCreate h with ⟨fails, after, rfl, hstate⟩ |
      ⟨hbal, hnonce, hdepth, address, haddr, hres⟩
  · exact .inl ⟨fails, after, rfl, by rw [hstate]; rfl, by rw [hstate]; rfl⟩
  · refine .inr ⟨hbal, hnonce, hdepth, address, haddr, ?_⟩
    cases result with
    | next after =>
      dsimp only
      rcases hres with ⟨hstate, -⟩ | ⟨-, hinc⟩
      · rw [hstate]
        exact ⟨rfl, rfl⟩
      · exact reads_incrementNonce_recordAccountRead hinc
    | child caller message resume =>
      dsimp only
      exact reads_incrementNonce_recordAccountRead hres.2

/-- CREATE and CREATE2 read the sender first, before the checks on the sender and the depth. -/
theorem state_createStep {create2 : Bool} {evm : Evm fork Meter} {value start size : U256}
    -- The salt of CREATE2, the rest of the stack, and the result of the step.
    {salt : U256} {rest : List U256} {result : StepResult fork Meter}
    -- The stack holds the value, the start and size of the init code, CREATE2's salt, and `rest`.
    (hs : evm.stack.val = value :: start :: size :: ((if create2 then [salt] else []) ++ rest))
    -- The creation step succeeds with `result`.
    (h : createStep create2 evm = .ok result) :
    -- The current account, which is the sender.
    let current := evm.message.currentTarget
    -- The account of the sender.
    let sender := evm.state.getAccount current
    -- The state with the read of the sender.
    let senderRead := evm.state.recordAccountRead current
    -- CREATE2 hashes the init code that it reads from the grown memory.
    let initCode := memoryReadBytes
      (memoryExtend evm.memory (extendMemory evm.memory.size [(start, size)]).expandBy)
      start.toNat size.toNat
    -- The salt for CREATE2, and none for CREATE.
    let saltOption := if create2 then some salt else none
    -- The value exceeds the balance, the nonce is maximal, or the child depth exceeds the limit.
    ((sender.balance < value ∨ sender.nonce = MAX_NONCE ∨
        evm.message.depth + 1 > STACK_DEPTH_LIMIT) ∧
      -- They then run no message and keep only the read of the sender.
      ∃ after, result = .next after ∧ after.state = senderRead) ∨
    -- Otherwise the value is at most the balance.
    (value ≤ sender.balance ∧
      -- The nonce of the sender is not maximal.
      sender.nonce ≠ MAX_NONCE ∧
      -- The child depth is at most the limit.
      evm.message.depth + 1 ≤ STACK_DEPTH_LIMIT ∧
      -- They derive the new address.
      ∃ address, creationAddress current sender.nonce saltOption initCode = .ok address ∧
        -- The state with the reads of the sender and of the new address.
        let both := senderRead.recordAccountRead address
        match (generalizing := false) result with
        | .next after =>
          -- A halt keeps both reads, with an error that does not abort the execution.
          (after.state = both ∧ ∃ e, e.aborts = false ∧ after.error = some e) ∨
          -- At an address that is not deployable, they run no message.
          (evm.state.accountDeployable address = false ∧
            -- They keep both reads and the new nonce.
            both.incrementNonce fork current = .ok after.state)
        -- At a deployable address, they send a message.
        | .child caller _ _ =>
          evm.state.accountDeployable address = true ∧
            -- The caller keeps both reads and the new nonce.
            both.incrementNonce fork current = .ok caller.state) := by
  obtain ⟨paid, sc, hlaunch⟩ := launchCreate_of_createStep hs h
  have hstate := state_launchCreate hlaunch
  simpa only [sc.state, sc.message] using hstate

/-- CREATE and CREATE2 add the sender to the account reads, and keep the storage reads. -/
theorem reads_createStep {create2 : Bool} {evm : Evm fork Meter} {value start size : U256}
    -- The salt of CREATE2, the rest of the stack, and the result of the step.
    {salt : U256} {rest : List U256} {result : StepResult fork Meter}
    -- The stack holds the value, the start and size of the init code, CREATE2's salt, and `rest`.
    (hs : evm.stack.val = value :: start :: size :: ((if create2 then [salt] else []) ++ rest))
    -- The creation step succeeds with `result`.
    (h : createStep create2 evm = .ok result) :
    -- The current account, which is the sender.
    let current := evm.message.currentTarget
    -- The account of the sender.
    let sender := evm.state.getAccount current
    -- The init code, read from the grown memory.
    let initCode := memoryReadBytes
      (memoryExtend evm.memory (extendMemory evm.memory.size [(start, size)]).expandBy)
      start.toNat size.toNat
    -- The salt for CREATE2, and none for CREATE.
    let saltOption := if create2 then some salt else none
    -- The value exceeds the balance, the nonce is maximal, or the child depth exceeds the limit.
    ((sender.balance < value ∨ sender.nonce = MAX_NONCE ∨
        evm.message.depth + 1 > STACK_DEPTH_LIMIT) ∧
      -- The step then goes on in the same frame.
      ∃ after, result = .next after ∧
        -- The sender joins the account reads.
        after.state.accountReads = evm.state.accountReads.insert current ∧
        -- The storage reads stay.
        after.state.storageReads = evm.state.storageReads) ∨
    -- Otherwise the value is at most the balance.
    (value ≤ sender.balance ∧
      -- The nonce of the sender is not maximal.
      sender.nonce ≠ MAX_NONCE ∧
      -- The child depth is at most the limit.
      evm.message.depth + 1 ≤ STACK_DEPTH_LIMIT ∧
      -- The step derives the new address.
      ∃ address, creationAddress current sender.nonce saltOption initCode = .ok address ∧
        -- The step may halt, find a collision at the new address, or send a message.
        match (generalizing := false) result with
        | .next after | .child after _ _ =>
          -- The sender and the new address join the account reads.
          after.state.accountReads = (evm.state.accountReads.insert current).insert address ∧
            -- The storage reads stay.
            after.state.storageReads = evm.state.storageReads) := by
  obtain ⟨paid, sc, hlaunch⟩ := launchCreate_of_createStep hs h
  have hreads := reads_launchCreate hlaunch
  simpa only [sc.state, sc.message] using hreads

end EthLib.Execution.Evm
