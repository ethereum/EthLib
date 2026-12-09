module

public import EthLib.Execution.Proofs.Transactions.Unfold
public import EthLib.Execution.Proofs.Evm.Call.NoAccount
public import EthLib.Execution.Proofs.Transactions.Process

/-!
# Proofs: no transaction writes storage at an address with no account

The first message never fails for a write of storage at an address with no account.

The other steps of a transaction write no storage.
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base (Address Fork Hash32)
open EthLib.Execution.Evm
open EthLib.Execution.State (BlockState TransactionState)

section

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- A read of code never fails for no account. -/
theorem getCode_ne_noAccount (state : TransactionState) (codeHash : Hash32)
    (address : Address) : state.getCode codeHash ≠ .error (.noAccount address) := fun h => by
  cases State.TransactionState.error_getCode h

/-- Code that is not empty is read at a hash other than that of empty code. -/
private theorem codeHash_ne_of_getCode {state : TransactionState} {codeHash : Hash32}
    {code : ByteArray} (h : state.getCode codeHash = .ok code) (size : code.size ≠ 0) :
    codeHash ≠ State.EMPTY_CODE_HASH := by
  rintro rfl
  unfold State.TransactionState.getCode at h
  simp only [↓reduceIte, Except.ok.injEq] at h
  subst h
  exact size rfl

/-- A call that runs at the address it calls runs code only at an account that holds code.

That code is its own, or a delegation indicator. -/
theorem codeHash_prepareFirstFrame {chainId : Nat} {message : Message fork}
    {state : TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    (target : message.target = some message.currentTarget)
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first) :
    first.message.code.size ≠ 0 →
      (first.state.getAccount first.message.currentTarget).codeHash ≠ State.EMPTY_CODE_HASH := by
  obtain ⟨run, rfl⟩ := prepareFirstFrame_call_steps target h
  -- The first message of a call runs the code of its target, or of the delegate of its target.
  --
  -- When that code is not empty, the target holds code: its own, or a delegation indicator.
  refine run.result_of (fun _ => ?_) fun delegate _ hd => ?_
  · exact fun size => codeHash_ne_of_getCode run.codeOk size
  · -- The code of the recipient names the delegate, so it is a delegation indicator.
    have size : run.code.size ≠ 0 := by
      split at hd
      · exact size_ne_zero_of_delegatedAddress hd
      · cases hd
    exact fun _ => codeHash_ne_of_getCode run.codeOk size

/-- A call that runs at the address it calls starts any code at a settled address. -/
theorem hosts_prepareFirstFrame {chainId : Nat} {message : Message fork}
    {state : TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    (target : message.target = some message.currentTarget)
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first) :
    Hosts fork first.message first.state :=
  fun size => settled_of_getAccount (.inr (codeHash_prepareFirstFrame target h size))

/-- An authorization that sets the code of its authority keeps every settled account.

The authority ends with a nonce, whatever code it held. -/
private theorem settledLe_delegate {state state' : TransactionState} {authority : Address}
    {auth : Authorization} {refund : Nat}
    (h : delegate fork state authority auth = .ok (state', refund)) :
    SettledLe fork state state' := by
  obtain ⟨coded, hcode, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨bumped, hnonce, h⟩ := Base.bind_ok_iff.mp h
  cases h
  intro other hs
  by_cases hne : other = authority
  · -- The raise of the nonce comes last, so the authority has a nonce.
    subst hne
    obtain ⟨hself, -⟩ := State.TransactionState.getAccount_incrementNonce hnonce
    exact settled_of_getAccount (.inl (by rw [hself]; exact Nat.succ_ne_zero _))
  · obtain ⟨-, hother⟩ := State.TransactionState.getAccount_setCode hcode
    obtain ⟨account, ha, hp⟩ := hs
    exact settledLe_incrementNonce hnonce other ⟨account, (hother other hne).trans ha, hp⟩

/-- One authorization keeps every settled account. -/
private theorem settledLe_applyAuthorization {chainId : Nat} {done done' : Delegations Meter}
    {auth : Authorization} (h : applyAuthorization fork chainId done auth = .ok done') :
    SettledLe fork done.state done'.state := by
  rcases applyAuthorization_cases h with rfl | ⟨authority, -, -, ⟨-, rfl⟩ |
    ⟨-, paid, state, refund, hpay, hdelegate, rfl⟩⟩
  · exact .refl _
  · exact .of_getAccountOptional fun _ => rfl
  · obtain ⟨hstate, -, -⟩ := state_payAuthorization hpay
    rw [hstate] at hdelegate
    -- The read of the authority changes no account.
    exact (SettledLe.of_getAccountOptional (tx' := done.state.recordAccountRead authority)
      fun _ => rfl).trans (settledLe_delegate hdelegate)

/-- The first frame of a message keeps every settled account.

Its authorizations raise the nonce of each authority, and its reads change no account. -/
theorem settledLe_prepareFirstFrame {chainId : Nat} {message : Message fork}
    {state : TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first) :
    SettledLe fork state first.state := by
  cases htgt : message.target with
  | none =>
    obtain ⟨-, -, -, rfl⟩ := prepareFirstFrame_create_eq_ok htgt h
    exact .of_getAccountOptional fun _ => rfl
  | some target =>
    obtain ⟨done, hdone, s1, _, code, hs1, -, -, hframe⟩ := prepareFirstFrame_call_eq_ok htgt h
    have hdone' : SettledLe fork state done.state :=
      Base.foldlM_ok_rel (fun a b : Delegations Meter => SettledLe fork a.state b.state)
        (fun _ => .refl _) (fun one two => one.trans two)
        (fun _ _ _ h => settledLe_applyAuthorization h) (b := ⟨state, _, 0, _, paid, ∅⟩) hdone
    -- The reads of the recipient and of the delegate change no account.
    have hread : ∀ s : TransactionState, ∀ address,
        SettledLe fork s (s.recordAccountRead address) :=
      fun _ _ => .of_getAccountOptional fun _ => rfl
    have h1 : SettledLe fork state s1 := by
      rw [hs1]
      split
      · exact hdone'.trans (hread _ _)
      · exact hdone'
    rcases hframe with ⟨-, rfl⟩ | ⟨delegate, _, _, -, -, -, rfl⟩
    · exact h1.trans (hread _ _)
    · exact (h1.trans (hread _ _)).trans (hread _ _)

/-- A message that runs at the address it calls never fails for a storage write with no account.

Nor does a creation.

In a frame transaction with nonce keys, APPROVE writes the slots of the nonce manager, by EIP-8250.

That write fails with no account there.

So the theorem assumes that the first frame then finds the nonce manager settled. -/
theorem processMessageCall_ne_noAccount [LawfulGasMeter Meter]
    {chainId : Nat} {message : Message fork} {state : TransactionState} {substate : Substate}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address}
    (target : ∀ to, message.target = some to → to = message.currentTarget)
    (hosted : ∀ first, prepareFirstFrame (Meter := Meter) chainId message state substate auths
      paid = .ok first → ApproveHosted fork message.txEnv first.state) (address : Address) :
    processMessageCall (Meter := Meter) chainId message state substate auths paid ≠
      .error (.state (.noAccount address)) := by
  intro h
  rw [processMessageCall_unfold] at h
  rcases hprep : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid
    with ⟨e, read⟩ | first
  · rw [hprep] at h
    dsimp only at h
    split at h
    · cases h
      exact prepareFirstFrame_ne_state (fun _ h => by cases h) read hprep
    · cases h
  · rw [hprep] at h
    dsimp only at h
    -- The first frame keeps the transaction of the message.
    have hready : ApproveHosted fork first.message.txEnv first.state := by
      rw [txEnv_prepareFirstFrame hprep]
      exact hosted first hprep
    split at h
    -- A creation needs nothing: its new address gets an account when the creation starts.
    · rcases Base.bind_eq_error h with h | ⟨_, -, h⟩
      · exact processCreateMessage_ne_noAccount hready address h
      · cases h
    · rename_i to hto
      rcases Base.bind_eq_error h with h | ⟨_, -, h⟩
      · rw [target to hto] at hto
        exact processMessage_ne_noAccount hready (hosts_prepareFirstFrame hto hprep)
          address h
      · cases h

/-- A message that runs at the address it calls never fails for a storage write with no account.

Nor does a creation.

With nonce keys, the state it starts from must find the nonce manager settled. -/
theorem processMessageCall_ne_noAccount_of_hosted [LawfulGasMeter Meter]
    {chainId : Nat} {message : Message fork} {state : TransactionState} {substate : Substate}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address}
    (target : ∀ to, message.target = some to → to = message.currentTarget)
    (hosted : ApproveHosted fork message.txEnv state) (address : Address) :
    processMessageCall (Meter := Meter) chainId message state substate auths paid ≠
      .error (.state (.noAccount address)) :=
  -- The first frame keeps every settled account, so it keeps the condition.
  processMessageCall_ne_noAccount target
    (fun _ h => hosted.mono (settledLe_prepareFirstFrame h)) address

/-- A run of a transaction never fails for a write of storage with no account. -/
private theorem runTransaction_ne_noAccount [LawfulGasMeter Meter]
    {env : BlockEnvironment fork} {block : BlockState} {included : Included} {tx : Transaction}
    (address : Address) :
    runTransaction Meter env block included tx ≠ .error (.state (.noAccount address)) := by
  intro h
  rw [runTransaction_unfold] at h
  rcases Base.bind_eq_error h with h | ⟨target, htarget, h⟩
  · unfold messageTarget at h
    split at h
    · cases h
    · obtain ⟨e, -, he⟩ := Base.mapError_eq_error h
      cases he
  -- The purchase of gas, the authorizations, the settlement and the deletions write no storage.
  rcases Base.bind_eq_error h with h | ⟨bought, -, h⟩
  · obtain ⟨e, he, hee⟩ := Base.mapError_eq_error h
    cases hee
    cases error_buyGas he
  rcases Base.bind_eq_error h with h | ⟨message, hmsg, h⟩
  · unfold transactionMessage at h
    split at h <;> cases h
  have own : ∀ to, message.target = some to → to = message.currentTarget := by
    intro to hto
    unfold transactionMessage at hmsg
    unfold messageTarget at htarget
    split at hmsg
    · rename_i to' hto'
      rw [hto'] at htarget
      cases htarget
      cases hmsg
      simp only [hto', Option.some.injEq] at hto
      exact hto.symm
    · rename_i hnone
      cases hmsg
      simp [hnone] at hto
  rcases Base.bind_eq_error h with h | ⟨output, -, h⟩
  · exact processMessageCall_ne_noAccount (message := { message with
      reservoir := (allocateGas fork tx included.intrinsicGas).reservoir }) own
      (fun _ _ => .of_none (by show message.txEnv.frame = none; rw [txEnv_transactionMessage hmsg]))
      address h
  rcases Base.bind_eq_error h with h | ⟨⟨settled, used⟩, -, h⟩
  · obtain ⟨e, he, hee⟩ := Base.mapError_eq_error h
    cases hee
    obtain ⟨_, he⟩ := error_settleGas he
    cases he
  rcases Base.bind_eq_error h with h | ⟨deleted, -, h⟩
  · obtain ⟨e, he, hee⟩ := Base.mapError_eq_error h
    cases hee
    exact deleteAccounts_ne_error _ _ _ he
  · cases h

end

/-- No transaction fails with the state error for a write of storage with no account. -/
theorem processTransaction_ne_noAccount {fork : Fork} {env : BlockEnvironment fork}
    {block : BlockState} {included : Included} {tx : Transaction} (address : Address) :
    processTransaction env block included tx ≠ .error (.state (.noAccount address)) := by
  rw [processTransaction_unfold]
  split
  · exact runTransaction_ne_noAccount address
  · exact runTransaction_ne_noAccount address

end EthLib.Execution.Transactions
