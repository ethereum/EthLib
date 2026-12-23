module

public import EthLib.Execution.Proofs.Evm.Call.Codes
public import EthLib.Execution.Proofs.Evm.Call.StorageAt
public import EthLib.Execution.Proofs.Evm.Call.StorageAway
public import EthLib.Execution.Proofs.Transactions.Deletion
public import EthLib.Execution.Proofs.Transactions.NoninterferenceRun
public import EthLib.Execution.Proofs.Transactions.FirstFrameRel

/-!
# Proofs: a transaction keeps the storage of an account it does not read

Outside its message, each step of a transaction keeps or wipes the storage of every address.

Its message keeps or wipes the storage of an account, unless it reads the account.

When no frame of the message runs at the account, it keeps it, or wipes it from an empty account.
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State.TransactionState

variable {fork : Fork} {Meter : Type} [GasMeter Meter] {address : Address}

/-! ## The steps outside the message -/

/-- The first frame of a message keeps or wipes every storage of the state before it.

Only its authorizations write; the rest records reads. -/
theorem keptOrWiped_prepareFirstFrame {chainId : Nat} {message : Message fork}
    {state : State.TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first) :
    KeptOrWiped address state first.state :=
  rel_prepareFirstFrame (KeptOrWiped.refl address) KeptOrWiped.trans
    (fun _ _ => .of_eq fun _ => rfl) keptOrWiped_modifyState keptOrWiped_setCode h

/-- The purchase of gas keeps or wipes every storage: it raises a nonce and takes a fee. -/
theorem keptOrWiped_buyGas {env : BlockEnvironment fork} {state bought : State.TransactionState}
    {sender : Address} {tx : Transaction} {lifted : LiftedRules}
    (h : buyGas env state sender tx lifted = .ok bought) :
    KeptOrWiped address state bought := by
  unfold buyGas at h
  obtain ⟨mid, h1, h2⟩ := bind_ok_iff.mp h
  exact (keptOrWiped_incrementNonce h1).trans (keptOrWiped_modifyState h2)

/-- The settlement of gas keeps or wipes every storage: it credits the sender and the beneficiary.

Before Paris, it may delete an empty beneficiary. -/
theorem keptOrWiped_settleGas {env : BlockEnvironment fork} {state settled : State.TransactionState}
    {sender : Address} {tx : Transaction} {gasLeft refundCounter gasUsed : Nat}
    {lifted : LiftedRules}
    (h : settleGas env state sender tx gasLeft refundCounter lifted = .ok (settled, gasUsed)) :
    KeptOrWiped address state settled := by
  have credit : ∀ {s s' : State.TransactionState} {other : Address} {amount : Nat},
      creditEther fork s other amount = .ok s' → KeptOrWiped address s s' := by
    intro s s' other amount hc
    exact keptOrWiped_createEther (creditEther_eq_ok hc).2
  obtain ⟨mid, h1, h2, rfl⟩ := settleGas_eq_ok_iff.mp h
  refine (credit h1).trans ?_
  rcases payBeneficiary_eq_ok_iff.mp h2 with ⟨-, -, -, rfl⟩ | ⟨-, h2⟩
  · split
    · exact keptOrWiped_destroyAccount _
    · exact .refl _ _
  · exact credit h2

/-- The deletions at the end of a transaction keep or wipe every storage. -/
theorem keptOrWiped_deleteAccounts {state state' : State.TransactionState} {output : CallOutput}
    (h : deleteAccounts fork state output = .ok state') : KeptOrWiped address state state' := by
  have fold : ∀ (l : List Address) (init final : State.TransactionState),
      l.foldlM (fun state address =>
        if fork ≥ .glamsterdam then state.clearAccountPreservingBalance fork address
        else pure (state.destroyAccount address)) init = .ok final →
      KeptOrWiped address init final := by
    intro l
    induction l with
    | nil =>
      intro init final h
      cases h
      exact .refl _ _
    | cons other rest ih =>
      intro init final h
      obtain ⟨mid, hmid, h⟩ := bind_ok_iff.mp h
      refine KeptOrWiped.trans ?_ (ih mid final h)
      split at hmid
      · exact keptOrWiped_clearAccountPreservingBalance hmid
      · cases hmid
        exact keptOrWiped_destroyAccount _
  unfold deleteAccounts deleteMarkedAccounts at h
  obtain ⟨deleted, hdeleted, h⟩ := bind_ok_iff.mp h
  cases h
  rw [Std.ExtTreeSet.foldlM_eq_foldlM_toList] at hdeleted
  exact (fold _ _ _ hdeleted).trans (keptOrWiped_destroyTouchedEmptyAccounts _)

/-- The purchase of gas keeps the storage of `address`, or wipes an empty account.

The sender ends with a nonce, and the account at `address` keeps its code. -/
theorem keptOrWipedEmpty_buyGas {env : BlockEnvironment fork}
    {state bought : State.TransactionState} {sender : Address} {tx : Transaction}
    {lifted : LiftedRules}
    -- The nonce of the sender is not the greatest nonce of EIP-2681.
    (guard : (state.getAccount sender).nonce ≠ State.MAX_NONCE)
    -- The sender buys the gas, which gives the state `bought`.
    (h : buyGas env state sender tx lifted = .ok bought) :
    KeptOrWipedEmpty address state bought ∧ (bought.getAccount sender).nonce ≠ 0 ∧
      (bought.getAccount address).codeHash = (state.getAccount address).codeHash := by
  unfold buyGas at h
  obtain ⟨mid, h1, h2⟩ := bind_ok_iff.mp h
  -- The rise of the nonce leaves the sender with a nonce.
  have hmid : mid.getAccount sender =
      { state.getAccount sender with nonce := (state.getAccount sender).nonce + 1 } :=
    getAccount_modifyState_of_nonce h1 rfl (State.nonce_add_one_ne_zero guard)
  -- The fee keeps that nonce.
  obtain ⟨account, hf, -⟩ := modifyState_eq_ok_iff.mp h2
  have hfee : account.nonce = (mid.getAccount sender).nonce ∧
      account.codeHash = (mid.getAccount sender).codeHash := by
    split at hf
    · cases hf
      exact ⟨rfl, rfl⟩
    · cases hf
  have hn : account.nonce ≠ 0 := by
    rw [hfee.1, hmid]
    exact State.nonce_add_one_ne_zero guard
  have hbought := getAccount_modifyState_of_nonce h2 hf hn
  refine ⟨(keptOrWipedEmpty_incrementNonce guard h1).trans
    (keptOrWipedEmpty_modifyState h2 fun hs account' hf' hn' _ _ => ?_), ?_, ?_⟩
  · subst hs
    rw [hf] at hf'
    cases hf'
    exact absurd hn' hn
  · rw [hbought]
    exact hn
  · by_cases hs : sender = address
    · subst hs
      rw [hbought, hfee.2, hmid]
    · have hout : address ∉ [sender] := by simpa using Ne.symm hs
      rw [(sameOutside_modifyState h2).getAccount_eq hout,
        (sameOutside_incrementNonce h1).getAccount_eq hout]

/-- The settlement of gas keeps the storage of `address`, or wipes an empty account.

Before Paris, it may delete an empty beneficiary. -/
theorem keptOrWipedEmpty_settleGas {env : BlockEnvironment fork}
    {state settled : State.TransactionState} {sender : Address} {tx : Transaction}
    {gasLeft refundCounter gasUsed : Nat} {lifted : LiftedRules}
    (h : settleGas env state sender tx gasLeft refundCounter lifted = .ok (settled, gasUsed)) :
    KeptOrWipedEmpty address state settled := by
  have credit : ∀ {s s' : State.TransactionState} {other : Address} {amount : Nat},
      creditEther fork s other amount = .ok s' → KeptOrWipedEmpty address s s' := by
    intro s s' other amount hc
    exact keptOrWipedEmpty_createEther (creditEther_eq_ok hc).2
  obtain ⟨mid, h1, h2, rfl⟩ := settleGas_eq_ok_iff.mp h
  refine (credit h1).trans ?_
  rcases payBeneficiary_eq_ok_iff.mp h2 with ⟨-, -, -, rfl⟩ | ⟨-, h2⟩
  · split
    · rename_i hx
      exact keptOrWipedEmpty_destroyAccount fun ho => ho ▸ emptyAt_of_accountExistsAndIsEmpty hx
    · exact .refl _ _
  · exact credit h2

/-- The deletions at the end of a transaction keep the storage of `address`, or wipe it.

They wipe it only from an empty account, if the transaction does not mark the account. -/
theorem keptOrWipedEmpty_deleteAccounts {state state' : State.TransactionState}
    {output : CallOutput} (h : deleteAccounts fork state output = .ok state')
    (unmarked : address ∉ output.accountsToDelete) : KeptOrWipedEmpty address state state' := by
  have fold : ∀ (l : List Address), address ∉ l → ∀ (init final : State.TransactionState),
      l.foldlM (fun state other =>
        if fork ≥ .glamsterdam then state.clearAccountPreservingBalance fork other
        else pure (state.destroyAccount other)) init = .ok final →
      KeptOrWipedEmpty address init final := by
    intro l
    induction l with
    | nil =>
      intro _ init final h
      cases h
      exact .refl _ _
    | cons other rest ih =>
      intro hl init final h
      obtain ⟨mid, hmid, h⟩ := bind_ok_iff.mp h
      have hout : address ∉ [other] := fun hx => hl (by simp_all)
      refine KeptOrWipedEmpty.trans ?_ (ih (fun hx => hl (List.mem_cons_of_mem _ hx)) mid final h)
      split at hmid
      · exact .of_sameOutside (sameOutside_clearAccountPreservingBalance hmid) hout
      · cases hmid
        exact .of_sameOutside (sameOutside_destroyAccount _ _) hout
  unfold deleteAccounts deleteMarkedAccounts at h
  obtain ⟨deleted, hdeleted, h⟩ := bind_ok_iff.mp h
  cases h
  rw [Std.ExtTreeSet.foldlM_eq_foldlM_toList] at hdeleted
  exact (fold _ (by simpa using unmarked) _ _ hdeleted).trans
    (keptOrWipedEmpty_destroyTouchedEmptyAccounts _)

/-- An assumption: an authorization from `address` at nonce 0 finds no code there in `state`.

It asks for no code at all, and so excludes a delegation indicator at nonce 0.

No authorization makes such an indicator, but a genesis state can hold one. -/
def CodelessAtZero (address : Address) (state : State.TransactionState)
    (auths : List Authorization) : Prop :=
  ∀ auth ∈ auths, recoverAuthority auth = some address → auth.nonce = 0 →
    (state.getAccount address).codeHash = State.EMPTY_CODE_HASH

/-- The delegation of an authority keeps the storage of `address`, or wipes an empty account.

At `address`, the account must hold no code while its nonce is 0. -/
theorem keptOrWipedEmpty_delegate {state state' : State.TransactionState} {refund : Nat}
    {authority : Address} {auth : Authorization}
    (h : delegate fork state authority auth = .ok (state', refund))
    -- The nonce of the authority is not the greatest nonce of EIP-2681.
    (guard : (state.getAccount authority).nonce ≠ State.MAX_NONCE)
    (keeps : authority = address → (state.getAccount address).nonce = 0 →
      (state.getAccount address).codeHash = State.EMPTY_CODE_HASH) :
    KeptOrWipedEmpty address state state' := by
  obtain ⟨coded, hcode, h⟩ := bind_ok_iff.mp h
  obtain ⟨bumped, hnonce, h⟩ := bind_ok_iff.mp h
  cases h
  have guard' : (coded.getAccount authority).nonce ≠ State.MAX_NONCE := by
    rw [(getAccount_setCode hcode).1]
    exact guard
  exact (keptOrWipedEmpty_setCode hcode keeps).trans (keptOrWipedEmpty_incrementNonce guard' hnonce)

/-- An authorization keeps the storage of `address`, or wipes an empty account. -/
theorem keptOrWipedEmpty_applyAuthorization {chainId : Nat} {start : State.TransactionState}
    -- Take the delegations before and after the authorization, and the authorization.
    {done done' : Delegations Meter} {auth : Authorization}
    -- The authorization applies, from `done` to `done'`.
    (h : applyAuthorization fork chainId done auth = .ok done')
    -- An authorization from `address` at nonce 0 finds no code at `address` in `start`.
    (codeless : recoverAuthority auth = some address → auth.nonce = 0 →
      (start.getAccount address).codeHash = State.EMPTY_CODE_HASH)
    -- The account at `address` is as in `start`, or has a nonce other than 0.
    (same : done.state.getAccount address = start.getAccount address ∨
      (done.state.getAccount address).nonce ≠ 0) :
    -- The storage is kept or wiped empty, and an account empty after was empty before.
    KeptOrWipedEmpty address done.state done'.state ∧
      -- The account at `address` stays as in `start`, or with a nonce other than 0.
      (done'.state.getAccount address = start.getAccount address ∨
        (done'.state.getAccount address).nonce ≠ 0) := by
  rcases applyAuthorization_cases h with rfl | ⟨authority, hscope, hrec, ⟨-, rfl⟩ |
    ⟨hacc, paid, state, refund, hpay, hdelegate, rfl⟩⟩
  · exact ⟨.refl _ _, same⟩
  · exact ⟨.of_eq rfl fun _ => rfl, same⟩
  · obtain ⟨hstate, -, -⟩ := state_payAuthorization hpay
    rw [hstate] at hdelegate
    dsimp only at hdelegate
    obtain ⟨-, hself, hother⟩ := delegate_eq_ok hdelegate
    have hn := nonce_of_authorityAccepts hacc
    -- The nonce of the authority is that of the authorization, below the greatest nonce.
    have guard : (done.state.getAccount authority).nonce ≠ State.MAX_NONCE := by
      rw [hn]
      exact UInt64.ne_of_lt (nonce_lt_of_authorizationInScope hscope)
    have guardR : ((done.state.recordAccountRead authority).getAccount authority).nonce ≠
        State.MAX_NONCE := by
      rw [getAccount_recordAccountRead]
      exact guard
    have read : KeptOrWipedEmpty address done.state (done.state.recordAccountRead authority) :=
      .of_eq (getAccount_recordAccountRead _ _ _) fun _ => rfl
    refine ⟨read.trans
      (keptOrWipedEmpty_delegate hdelegate guardR fun ha h0 => ?_), ?_⟩
    · -- An authority at nonce 0 is still as in `start`, which holds no code there.
      subst ha
      rw [getAccount_recordAccountRead] at h0 ⊢
      rcases same with hs | hs
      · rw [hs]
        exact codeless hrec (hn.symm.trans h0)
      · exact absurd h0 hs
    · -- The authority ends with a nonce, and every other account stays.
      by_cases ha : authority = address
      · subst ha
        right
        dsimp only
        rw [hself]
        exact State.nonce_add_one_ne_zero guardR
      · dsimp only
        have hacc' : state.getAccount address = done.state.getAccount address := by
          unfold State.TransactionState.getAccount
          rw [hother address (Ne.symm ha)]
          rfl
        rw [hacc']
        exact same

/-- Authorizations that succeed keep the storage of `address`, or wipe an empty account. -/
theorem keptOrWipedEmpty_foldlM_applyAuthorization {chainId : Nat}
    {start : State.TransactionState} :
    -- Take the authorizations and the delegations before and after them.
    ∀ {auths : List Authorization} {first done : Delegations Meter},
      -- An authorization from `address` at nonce 0 finds no code at `address` in `start`.
      CodelessAtZero address start auths →
      -- The authorizations apply, from `first` to `done`.
      auths.foldlM (applyAuthorization fork chainId) first = .ok done →
      -- The account at `address` is as in `start`, or has a nonce other than 0.
      (first.state.getAccount address = start.getAccount address ∨
        (first.state.getAccount address).nonce ≠ 0) →
      -- The storage is kept or wiped empty, and an account empty after was empty before.
      KeptOrWipedEmpty address first.state done.state ∧
        -- The account at `address` stays as in `start`, or with a nonce other than 0.
        (done.state.getAccount address = start.getAccount address ∨
          (done.state.getAccount address).nonce ≠ 0)
  | [], _, _, _, h, same => by
    cases h
    exact ⟨.refl _ _, same⟩
  | auth :: _, _, _, codeless, h, same => by
    obtain ⟨next, hnext, h⟩ := bind_ok_iff.mp h
    obtain ⟨k, same'⟩ := keptOrWipedEmpty_applyAuthorization hnext
      (codeless auth List.mem_cons_self) same
    obtain ⟨k', same''⟩ := keptOrWipedEmpty_foldlM_applyAuthorization
      (fun a ha => codeless a (List.mem_cons_of_mem _ ha)) h same'
    exact ⟨k.trans k', same''⟩

/-- The first frame of a message keeps the storage of `address`, or wipes an empty account. -/
theorem keptOrWipedEmpty_prepareFirstFrame {chainId : Nat} {message : Message fork}
    -- Take the states, the authorizations, the paid first writes and the first frame.
    {state : State.TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    -- The preparation of the first frame succeeds with `first`.
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first)
    -- An authorization from `address` at nonce 0 finds no code at `address` in `state`.
    (codeless : CodelessAtZero address state auths) :
    -- The storage is kept or wiped empty, and an account empty after was empty before.
    KeptOrWipedEmpty address state first.state ∧
      -- The account at `address` is as before, or has a nonce other than 0.
      (first.state.getAccount address = state.getAccount address ∨
        (first.state.getAccount address).nonce ≠ 0) := by
  have hr := prepareFirstFrame_reads h
  split at hr
  · exact ⟨.of_sameOutside hr.1 List.not_mem_nil, .inl (hr.1.getAccount_eq List.not_mem_nil)⟩
  · obtain ⟨done, hdone, -, hsame, -⟩ := hr
    unfold applyAuthorizations at hdone
    obtain ⟨k, same⟩ := keptOrWipedEmpty_foldlM_applyAuthorization codeless hdone (.inl rfl)
    refine ⟨k.trans (.of_sameOutside hsame List.not_mem_nil), ?_⟩
    rw [hsame.getAccount_eq List.not_mem_nil]
    exact same

/-- The first frame of a message keeps its sender, its value and its transfer flag. -/
theorem transfer_prepareFirstFrame {chainId : Nat} {message : Message fork}
    -- Take the states, the authorizations, the paid first writes and the first frame.
    {state : State.TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    -- The preparation of the first frame succeeds with `first`.
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first) :
    -- The first frame keeps the sender.
    first.message.caller = message.caller ∧
      -- The first frame keeps the value.
      first.message.value = message.value ∧
      -- The first frame keeps the transfer flag.
      first.message.shouldTransferValue = message.shouldTransferValue ∧
      -- A creation keeps its code address.
      (message.target = none → first.message.codeAddress = message.codeAddress) := by
  obtain ⟨⟨_, _, _, hm⟩, -, hcode⟩ := prepareFirstFrame_fields h
  refine ⟨?_, ?_, ?_, fun hnone => by rw [(hcode hnone).1]⟩ <;> rw [hm]

/-- The first frame of a message keeps every word before the transaction.

Only its authorizations change accounts or codes, and such a change keeps those words. -/
theorem getStorageOriginal_prepareFirstFrame {chainId : Nat} {message : Message fork}
    {state : State.TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first) :
    first.state.getStorageOriginal = state.getStorageOriginal :=
  rel_prepareFirstFrame (R := fun s s' => s'.getStorageOriginal = s.getStorageOriginal)
    (fun _ => rfl) (fun hab hbc => hbc.trans hab) (fun _ _ => rfl) getStorageOriginal_modifyState
    getStorageOriginal_setCode h

/-- The purchase of gas keeps every word before the transaction. -/
theorem getStorageOriginal_buyGas {env : BlockEnvironment fork}
    {state bought : State.TransactionState} {sender : Address} {tx : Transaction}
    {lifted : LiftedRules} (h : buyGas env state sender tx lifted = .ok bought) :
    bought.getStorageOriginal = state.getStorageOriginal := by
  unfold buyGas at h
  obtain ⟨mid, h1, h2⟩ := bind_ok_iff.mp h
  exact (getStorageOriginal_modifyState h2).trans (getStorageOriginal_modifyState h1)

/-! ## The message and the transaction -/

variable [LawfulGasMeter Meter]

/-- The message of a transaction keeps or wipes the storage of `address`, unless it reads it.

A call must run at its recipient, as the message of a transaction and a system call do. -/
theorem keptOrRead_processMessageCall {chainId : Nat} {message : Message fork}
    {state : State.TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {output : CallOutput}
    (recipient : ∀ target, message.target = some target → target = message.currentTarget)
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok output) :
    KeptOrRead address state output.state := by
  -- The write of the pending code hashes keeps the storage, and every read.
  have ofFrame : ∀ (evm : Evm fork Meter) (refund : Nat) (touched : Std.ExtTreeSet Address)
      (t : State.TransactionState), KeptOrRead address t evm.state →
      KeptOrRead address t (CallOutput.ofFrame evm refund touched).state := by
    intro evm refund touched t k
    rw [state_ofFrame]
    split
    · exact k
    · rcases k with k | k
      · exact .inl (k.trans keptOrWiped_writePendingCode)
      · exact .inr (by rw [(writePendingCode_fields fork evm.state).2.2.2.2.2.2.1]; exact k)
  rcases processMessageCall_ok_cases h with
    ⟨_, _, _, _, hs⟩ | ⟨first, hfirst, hcase⟩
  · -- A halt before the first frame keeps the state, up to its reads.
    rw [hs]
    exact .inl (.of_eq fun _ => rfl)
  have hstart : KeptOrWiped address state first.state :=
    keptOrWiped_prepareFirstFrame hfirst
  -- The first frame runs at the recipient, which its preparation reads.
  have hread : first.message.currentTarget = address → address ∈ first.state.accountReads :=
    fun hat => by
      rw [← hat, (substate_prepareFirstFrame hfirst).2.2.2]
      exact currentRead_prepareFirstFrame recipient hfirst
  rcases hcase with ⟨_, evm, _, hrun, hs⟩ | ⟨_, _, evm, _, hrun, hs⟩
  · rw [hs]
    exact ofFrame _ _ _ _ (.of_keptOrWiped hstart (keptOrRead_processCreateMessage hrun hread))
  · rw [hs]
    exact ofFrame _ _ _ _ (.of_keptOrWiped hstart (keptOrRead_processMessage hrun hread))

/-- A transaction keeps or wipes the storage of `address`, unless it reads the account.

Every frame at `address` runs from a state that has read the account.

It runs with the gas meter `Meter`. -/
theorem keptOrRead_runTransaction {env : BlockEnvironment fork} {block : State.BlockState}
    {included : Included} {tx : Transaction} {out : TransactionOutput}
    (h : runTransaction Meter env block included tx = .ok out) :
    KeptOrRead address (.ofBlock block) out.state := by
  obtain ⟨target, bought, message, output, settled, htarget, hbought, hmessage, houtput, -,
    hsettle, hdelete⟩ := runTransaction_eq_ok h
  have hlast := (readsLe_settleGas hsettle).trans (readsLe_deleteAccounts hdelete)
  -- The message of a transaction runs at its recipient.
  let msg := { message with reservoir := (allocateGas fork tx included.intrinsicGas).reservoir }
  have recipient : ∀ t, msg.target = some t → t = msg.currentTarget :=
    recipient_of_transactionMessage (message := message) htarget hmessage
  exact KeptOrRead.trans (.of_keptOrWiped (keptOrWiped_buyGas hbought)
    (keptOrRead_processMessageCall recipient houtput))
    (.inl ((keptOrWiped_settleGas hsettle).trans (keptOrWiped_deleteAccounts hdelete))) hlast

/-- A transaction keeps or wipes the storage of `address`, unless it reads the account.

It runs with the gas meter of its fork, at every fork that runs transactions. -/
theorem keptOrRead_processTransaction {env : BlockEnvironment fork} {block : State.BlockState}
    {included : Included} {tx : Transaction} {out : TransactionOutput}
    (h : processTransaction env block included tx = .ok out) :
    KeptOrRead address (.ofBlock block) out.state := by
  by_cases hglam : .glamsterdam ≤ fork
  · rw [processTransaction_of_glamsterdam hglam ] at h
    exact keptOrRead_runTransaction h
  · rw [processTransaction_of_lt_glamsterdam (Nat.lt_of_not_le hglam)] at h
    exact keptOrRead_runTransaction h

/-! ## A message that runs no frame at the address -/

/-- Where the run of a message starts, from its first frame: a call, or a creation. -/
def FirstFrame.start (first : FirstFrame fork Meter) : BurnStart fork Meter :=
  match first.message.target with
  | some _ => .call first.message first.state first.substate first.meter
  | none => .create first.message first.state first.substate first.meter

/-- Every frame of the message that a transaction or a system call runs meets `P`. -/
def CallAll (P : Evm fork Meter → Prop) (chainId : Nat) (message : Message fork)
    (state : State.TransactionState) (substate : Substate) (auths : List Authorization)
    (paid : Std.ExtTreeSet Address) : Prop :=
  ∀ first : FirstFrame fork Meter,
    prepareFirstFrame chainId message state substate auths paid = .ok first →
      ReachesAll P first.start

/-- No frame of the message that a transaction or a system call runs is at `address`. -/
def CallAway (address : Address) (chainId : Nat) (message : Message fork)
    (state : State.TransactionState) (substate : Substate) (auths : List Authorization)
    (paid : Std.ExtTreeSet Address) : Prop :=
  CallAll (Meter := Meter) (fun reached => reached.message.currentTarget ≠ address) chainId message
    state substate auths paid

/-- The message of a transaction keeps the storage of `address`, or wipes an empty account. -/
theorem keptOrWipedEmpty_processMessageCall_of_away {chainId : Nat} {message : Message fork}
    -- Take the states, the authorizations, the paid first writes and the output.
    {state : State.TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {output : CallOutput}
    -- The message call gives `output`.
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok output)
    -- No frame of the message runs at `address`.
    (away : CallAway (Meter := Meter) address chainId message state substate auths paid)
    -- A move of value from `address` starts where the account has a nonce other than 0.
    (funded : SenderHasNonce address message state)
    -- A creation runs the code of no account.
    (creates : message.target = none → message.codeAddress = none)
    -- An authorization from `address` at nonce 0 finds no code at `address` in `state`.
    (codeless : CodelessAtZero address state auths)
    (pending : .hegota ≤ fork → state.pendingCode = ∅)
    (nonempty : .hegota ≤ fork → IndicatorsNotEmpty) :
    -- The storage is kept or wiped empty, and an account empty at the end was empty at the start.
    KeptOrWipedEmpty address state output.state ∧
      -- The message marks the account for deletion only if it was marked at the start.
      (address ∉ substate.accountsToDelete → address ∉ output.accountsToDelete) := by
  rw [processMessageCall_unfold] at h
  split at h
  · -- A halt before the first frame keeps the state, up to its reads, and deletes nothing.
    split at h
    · cases h
    · cases h
      exact ⟨.of_eq rfl fun _ => rfl, fun _ => by simp [CallOutput.ofHalt]⟩
  · rename_i first hfirst
    obtain ⟨hstart, hsame⟩ := keptOrWipedEmpty_prepareFirstFrame hfirst codeless
    obtain ⟨hcaller, hvalue, hmoves, hcreate⟩ := transfer_prepareFirstFrame hfirst
    -- The first frame moves the value from the sender, which keeps its nonce.
    have hfunded : SenderHasNonce address first.message first.state := fun ht hv hc => by
      rw [hmoves] at ht
      rw [hvalue] at hv
      rw [hcaller] at hc
      rcases hsame with hs | hs
      · rw [hs]
        exact funded ht hv hc
      · exact hs
    have hunmarked : address ∉ substate.accountsToDelete →
        address ∉ first.substate.accountsToDelete := fun unmarked => by
      rw [(substate_prepareFirstFrame hfirst).1]
      exact unmarked
    have htarget := (substate_prepareFirstFrame hfirst).2.2.1
    have hfar := away first hfirst
    unfold FirstFrame.start at hfar
    rw [htarget] at hfar
    -- The pending code hashes of the first frame are valid: there are none.
    have vfirst : .hegota ≤ fork → PendingCodesValid first.state := fun hf =>
      pendingCodesValid_of_pendingCode_eq_empty
        ((pendingCode_prepareFirstFrame hfirst).trans (pending hf))
    -- The write of the pending code hashes of a frame that ends keeps the property.
    have ofFrameEmpty : ∀ {evm : Evm fork Meter} {refund : Nat}
        {touched : Std.ExtTreeSet Address} {t : State.TransactionState},
        KeptOrWipedEmpty address t evm.state → (.hegota ≤ fork → PendingCodesValid evm.state) →
        KeptOrWipedEmpty address t (CallOutput.ofFrame evm refund touched).state := by
      intro evm refund touched t k valid
      rw [state_ofFrame]
      split
      · exact k
      · exact k.trans (keptOrWipedEmpty_writePendingCode fun hf _ _ hp =>
        (valid hf).ne_empty (nonempty hf) hp)
    split at h
    · rename_i hnone
      rw [hnone] at hfar
      obtain ⟨⟨evm, _⟩, hrun, h⟩ := bind_ok_iff.mp h
      cases h
      have hcode : first.message.codeAddress = none := (hcreate hnone).trans (creates hnone)
      obtain ⟨k, u⟩ :=
        keptOrWipedEmpty_processCreateMessage_of_away hrun hfar hfunded hcode
      exact ⟨hstart.trans (ofFrameEmpty k fun hf =>
        pendingCodesValid_processCreateMessage hrun (vfirst hf)), fun hu hx =>
        u (hunmarked hu) (accountsToDelete_ofFrame_subset _ _ _ _ hx)⟩
    · rename_i t hsome
      rw [hsome] at hfar
      obtain ⟨⟨evm, _⟩, hrun, h⟩ := bind_ok_iff.mp h
      cases h
      obtain ⟨k, u⟩ := keptOrWipedEmpty_processMessage_of_away hrun hfar hfunded
      exact ⟨hstart.trans (ofFrameEmpty k fun hf =>
        pendingCodesValid_processMessage hrun (vfirst hf)), fun hu hx =>
        u (hunmarked hu) (accountsToDelete_ofFrame_subset _ _ _ _ hx)⟩

variable (Meter) in
/-- Every frame of the message that a transaction runs, with the gas meter `Meter`, meets `P`. -/
def TransactionAll (P : Evm fork Meter → Prop) (env : BlockEnvironment fork)
    (block : State.BlockState) (included : Included) (tx : Transaction) (out : TransactionOutput) :
    Prop :=
  ∀ {target bought message output settled},
    TransactionRun Meter env block included tx out target bought message output settled →
    CallAll P env.chainId.toNat
      { message with reservoir := (allocateGas fork tx included.intrinsicGas).reservoir } bought
      (startSubstate fork env.coinbase included.sender target tx) tx.authorizations
      (paidWrites included.sender target tx)

variable (Meter) in
/-- No frame of the message that a transaction runs, with the gas meter `Meter`, is at `address`. -/
def TransactionAway (address : Address) (env : BlockEnvironment fork) (block : State.BlockState)
    (included : Included) (tx : Transaction) (out : TransactionOutput) : Prop :=
  TransactionAll Meter (fun reached => reached.message.currentTarget ≠ address) env block included
    tx out

/-- A transaction keeps the storage of `address`, or wipes it from an account empty at its start.

No frame of its message may run at `address`.

An authorization from `address` at nonce 0 must find no code there.

An account empty at the end was empty at the start.

From Hegotá, no indicator of EIP-7851 may have the hash of the empty code.

It runs with the gas meter `Meter`. -/
theorem keptOrWipedEmpty_runTransaction_of_away {env : BlockEnvironment fork}
    {block : State.BlockState} {included : Included} {tx : Transaction} {out : TransactionOutput}
    (h : runTransaction Meter env block included tx = .ok out)
    -- The nonce of the sender is not the greatest nonce of EIP-2681.
    (guard : ((State.TransactionState.ofBlock block).getAccount included.sender).nonce ≠
      State.MAX_NONCE)
    (away : TransactionAway Meter address env block included tx out)
    (codeless : CodelessAtZero address (.ofBlock block) tx.authorizations)
    (nonempty : .hegota ≤ fork → IndicatorsNotEmpty) :
    KeptOrWipedEmpty address (.ofBlock block) out.state := by
  obtain ⟨target, bought, message, output, settled, run⟩ := runTransaction_eq_ok h
  have far := away run
  obtain ⟨-, hbought, hmessage, houtput, -, hsettle, hdelete⟩ := run
  obtain ⟨kb, hnonce, hcode⟩ := keptOrWipedEmpty_buyGas guard hbought
  -- The message comes from the sender, which has a nonce once it pays for gas.
  have hfunded : SenderHasNonce address
      { message with reservoir := (allocateGas fork tx included.intrinsicGas).reservoir }
      bought := fun _ _ hc => by
    have hc' : message.caller = address := hc
    rw [caller_transactionMessage hmessage] at hc'
    rw [← hc']
    exact hnonce
  have hcodeless : CodelessAtZero address bought tx.authorizations := fun auth ha hr hz => by
    rw [hcode]
    exact codeless auth ha hr hz
  obtain ⟨km, unmarked⟩ := keptOrWipedEmpty_processMessageCall_of_away houtput far hfunded
    (fun hn => codeAddress_transactionMessage (message := message) hmessage hn) hcodeless
    (fun _ => (pendingCode_buyGas hbought).trans rfl) nonempty
  -- The transaction starts with no account to delete.
  have hmarks := unmarked (by simp [startSubstate, Substate.empty])
  exact kb.trans (km.trans ((keptOrWipedEmpty_settleGas hsettle).trans
    (keptOrWipedEmpty_deleteAccounts hdelete hmarks)))

/-- A transaction keeps the storage of `address`, or wipes it from an account empty at its start. -/
theorem keptOrWipedEmpty_processTransaction_of_away {env : BlockEnvironment fork}
    {block : State.BlockState} {included : Included} {tx : Transaction} {out : TransactionOutput}
    -- The transaction runs to the output `out`.
    (h : processTransaction env block included tx = .ok out)
    -- The nonce of the sender is not the greatest nonce of EIP-2681.
    (guard : ((State.TransactionState.ofBlock block).getAccount included.sender).nonce ≠
      State.MAX_NONCE)
    -- Before Glamsterdam, with the plain gas meter, no frame of its message runs at `address`.
    (away : fork < .glamsterdam → TransactionAway Nat address env block included tx out)
    -- From Glamsterdam, with the state gas meter, no frame of its message is at `address`.
    (awayState : .glamsterdam ≤ fork →
      TransactionAway StateGasMeter address env block included tx out)
    -- An authorization from `address` at nonce 0 finds no code at `address` in the block state.
    (codeless : CodelessAtZero address (.ofBlock block) tx.authorizations)
    (nonempty : .hegota ≤ fork → IndicatorsNotEmpty) :
    -- The storage is kept or wiped empty, and an account empty at the end was empty at the start.
    KeptOrWipedEmpty address (.ofBlock block) out.state := by
  by_cases hglam : .glamsterdam ≤ fork
  · rw [processTransaction_of_glamsterdam hglam ] at h
    exact keptOrWipedEmpty_runTransaction_of_away h guard (awayState hglam) codeless nonempty
  · rw [processTransaction_of_lt_glamsterdam (Nat.lt_of_not_le hglam)] at h
    exact keptOrWipedEmpty_runTransaction_of_away h guard (away (Nat.lt_of_not_le hglam)) codeless
      nonempty

end EthLib.Execution.Transactions
