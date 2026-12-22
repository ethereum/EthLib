module

public import EthLib.Execution.Proofs.Evm.Call.Nonce
public import EthLib.Execution.Proofs.Evm.Call.ToDelete

/-!
# Proofs: a message creates only accounts with nonce 0, and gives code only to those

An account that a message creates had nonce 0 and no code when the message started.

The one exception is the address of a creation itself, which its sender checked before.

No nonce drops, so an account with a nonce is never created by a message.

From Hegotá, SETSELFDELEGATE also gives code to the account that runs it, by EIP-7851.

So a call must run code only at an account that holds code or was created.

These facts hold at every fork, whether or not the message ends with an error.

The proofs about transactions use them for the sender, which has a nonce once it pays for gas.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Fork U256)
open EthLib.Execution.State (EMPTY_CODE_HASH MAX_NONCE TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-! ## A step -/

/-- The second state has the created accounts of the first.

An account has no code in the second exactly when it has none in the first. -/
def NoNewCode (tx tx' : TransactionState) : Prop :=
  tx'.createdAccounts = tx.createdAccounts ∧
    ∀ address, (tx'.getAccount address).codeHash = EMPTY_CODE_HASH ↔
      (tx.getAccount address).codeHash = EMPTY_CODE_HASH

/-- A state keeps its created accounts and its accounts without code. -/
theorem NoNewCode.refl (tx : TransactionState) : NoNewCode tx tx :=
  ⟨rfl, fun _ => .rfl⟩

/-- Two steps that each keep the created accounts and the codes keep them together. -/
theorem NoNewCode.trans {a b c : TransactionState} (hab : NoNewCode a b) (hbc : NoNewCode b c) :
    NoNewCode a c :=
  ⟨hbc.1.trans hab.1, fun address => (hbc.2 address).trans (hab.2 address)⟩

/-- A state with the accounts and the created accounts of another keeps which accounts have code. -/
private theorem NoNewCode.of_getAccount {tx tx' : TransactionState}
    (hc : tx'.createdAccounts = tx.createdAccounts)
    (h : ∀ address, tx'.getAccount address = tx.getAccount address) : NoNewCode tx tx' :=
  ⟨hc, fun address => by rw [h address]⟩

/-- A write of storage keeps which accounts have code. -/
private theorem noNewCode_setStorage {tx tx' : TransactionState} {address : Address}
    {key : Base.Bytes32} {value : U256} (h : tx.setStorage address key value = .ok tx') :
    NoNewCode tx tx' :=
  .of_getAccount (TransactionState.createdAccounts_setStorage h) fun _ => by
    unfold TransactionState.getAccount
    rw [TransactionState.getAccountOptional_setStorage h]

/-- A change of one account that keeps its code hash keeps which accounts have code. -/
private theorem noNewCode_modifyState {tx tx' : TransactionState} {address : Address}
    {f : State.Account → Except State.StateError State.Account}
    (hf : ∀ account account', f account = .ok account' → account'.codeHash = account.codeHash)
    (h : tx.modifyState fork address f = .ok tx') : NoNewCode tx tx' := by
  refine ⟨TransactionState.createdAccounts_modifyState h, fun other => ?_⟩
  obtain ⟨account, hfa, hself, hother⟩ := TransactionState.modifyState_eq_ok h
  by_cases hne : other = address
  · subst hne
    rw [hself, hf _ _ hfa]
  · rw [hother other hne]

/-- A move of ether keeps which accounts have code. -/
private theorem noNewCode_moveEther {tx tx' : TransactionState} {sender recipient : Address}
    {amount : U256} (h : tx.moveEther fork sender recipient amount = .ok tx') :
    NoNewCode tx tx' := by
  unfold TransactionState.moveEther at h
  obtain ⟨mid, h1, h2⟩ := Base.bind_ok_iff.mp h
  exact (noNewCode_modifyState (fun _ _ hf => by rw [State.Account.debit_frame hf]) h1).trans
    (noNewCode_modifyState (fun _ _ hf => by rw [State.Account.credit_frame hf]) h2)

/-- A successful move of the balance of a destroyed account keeps which accounts have code. -/
private theorem noNewCode_selfdestructTransfer {tx tx' : TransactionState}
    {originator beneficiary : Address}
    (h : selfdestructTransfer fork tx originator beneficiary = .ok tx') : NoNewCode tx tx' := by
  have hset : ∀ {a b : TransactionState} {address : Address} {amount : U256},
      a.setAccountBalance fork address amount = .ok b → NoNewCode a b :=
    fun h => noNewCode_modifyState (fun _ _ hf => by cases hf; rfl) h
  rcases selfdestructTransfer_eq_ok h with ⟨-, mid, h1, ⟨-, h⟩ | ⟨-, rfl⟩⟩ | ⟨-, mid, h1, h⟩
  · exact (noNewCode_moveEther h1).trans (hset h)
  · exact noNewCode_moveEther h1
  · exact (noNewCode_modifyState (fun _ _ hf => by rw [State.Account.credit_frame hf]) h1).trans
      (hset h)

omit [GasMeter Meter] in
/-- The end of a successful SELFDESTRUCT keeps which accounts have code. -/
private theorem noNewCode_finishSelfdestruct {beneficiary : Address} {refund : Nat}
    {evm after : Evm fork Meter} (h : finishSelfdestruct fork beneficiary refund evm = .ok after) :
    NoNewCode evm.state after.state := by
  obtain ⟨run, rfl⟩ := finishSelfdestruct_steps h
  exact noNewCode_selfdestructTransfer run.stateOk

/-- The second state has the created accounts of the first, and only one account gains code.

An account other than `address` has no code in the second exactly when it has none in the first.

The account at `address` keeps any code it has. -/
def NoNewCodeBut (address : Address) (tx tx' : TransactionState) : Prop :=
  tx'.createdAccounts = tx.createdAccounts ∧
    (∀ other, other ≠ address → ((tx'.getAccount other).codeHash = EMPTY_CODE_HASH ↔
      (tx.getAccount other).codeHash = EMPTY_CODE_HASH)) ∧
    ((tx'.getAccount address).codeHash = EMPTY_CODE_HASH →
      (tx.getAccount address).codeHash = EMPTY_CODE_HASH)

/-- A run that gives code to no account gives code to none but one. -/
theorem NoNewCode.but {tx tx' : TransactionState} (address : Address) (h : NoNewCode tx tx') :
    NoNewCodeBut address tx tx' :=
  ⟨h.1, fun other _ => h.2 other, (h.2 address).mp⟩

/-- Two runs that each give code to no account but one do so together. -/
theorem NoNewCodeBut.trans {address : Address} {a b c : TransactionState}
    (hab : NoNewCodeBut address a b) (hbc : NoNewCodeBut address b c) :
    NoNewCodeBut address a c :=
  ⟨hbc.1.trans hab.1, fun other hne => (hbc.2.1 other hne).trans (hab.2.1 other hne),
    fun h => hab.2.2 (hbc.2.2 h)⟩

/-- Each write of a step keeps the message and the created accounts of its transaction.

No step gives code to an account without code, other than the current account of the frame.

From Hegotá, SETSELFDELEGATE only records a pending code hash for that account, by EIP-7851. -/
theorem stepRules_noNewCode :
    StepRules fork (fun a b : Evm fork Meter =>
      b.message = a.message ∧ NoNewCodeBut a.message.currentTarget a.state b.state) where
  trans hab hbc := ⟨hbc.1.trans hab.1, hab.2.trans (by have h := hbc.2; rw [hab.1] at h; exact h)⟩
  static h := ⟨h.message, (NoNewCode.of_getAccount h.created (getAccount_of_staticStep h)).but _⟩
  sstore _ _ _ _ h _ := ⟨rfl, (noNewCode_setStorage h).but _⟩
  tstore _ _ _ := ⟨rfl, (NoNewCode.refl _).but _⟩
  vouch _ _ _ := ⟨rfl, (NoNewCode.refl _).but _⟩
  log _ hs _ hm _ := ⟨hm, by rw [hs]; exact (NoNewCode.refl _).but _⟩
  selfdestruct _ _ h := ⟨message_finishSelfdestruct h, (noNewCode_finishSelfdestruct h).but _⟩
  incrementNonce _ _ _ h :=
    ⟨rfl, (noNewCode_modifyState (fun _ _ hf => by cases hf; rfl) h).but _⟩
  selfDelegate _ evm delegate _ _ _ _ := by
    obtain ⟨_, e⟩ := selfDelegateState_eq evm.state evm.message.currentTarget delegate
    rw [e]
    exact ⟨rfl, (NoNewCode.of_getAccount rfl fun _ => rfl).but _⟩
  incorporate h := ⟨message_incorporateChild _ _, by rw [state_incorporateChild]; exact h.2⟩

/-! ## The relation -/

/-- From the first state to the second, every account created is fresh or allowed.

A fresh account had nonce 0 and no code in the first state. -/
structure CreatesFresh (allowed : Address → Prop) (tx tx' : TransactionState) : Prop where
  /-- No nonce drops. -/
  nonce : NonceLe tx tx'
  /-- The block stays. -/
  blockState : tx'.blockState = tx.blockState
  /-- Every account created in the first state stays created. -/
  created : CreatedLe tx tx'
  /-- Each new created account had nonce 0 and no code, or is allowed. -/
  fresh : ∀ address ∈ tx'.createdAccounts, address ∉ tx.createdAccounts →
    (tx.getAccount address).nonce = 0 ∧ (tx.getAccount address).codeHash = EMPTY_CODE_HASH ∨
      allowed address
  /-- An account without code gets none, unless it is created. -/
  code : ∀ address, address ∉ tx'.createdAccounts →
    (tx.getAccount address).codeHash = EMPTY_CODE_HASH →
      (tx'.getAccount address).codeHash = EMPTY_CODE_HASH
  /-- An account with code keeps code, unless it is allowed. -/
  kept : ∀ address, ¬allowed address →
    (tx'.getAccount address).codeHash = EMPTY_CODE_HASH →
      (tx.getAccount address).codeHash = EMPTY_CODE_HASH

/-- A state creates nothing from itself. -/
theorem CreatesFresh.refl (allowed : Address → Prop) (tx : TransactionState) :
    CreatesFresh allowed tx tx :=
  ⟨NonceLe.refl tx, rfl, fun _ h => h, fun _ h hn => absurd h hn, fun _ _ h => h, fun _ _ h => h⟩

/-- Two runs that create fresh accounts make one.

An account that the second allows must be fresh in the first state, or allowed there. -/
theorem CreatesFresh.trans {allowed allowed' : Address → Prop} {a b c : TransactionState}
    (hab : CreatesFresh allowed a b) (hbc : CreatesFresh allowed' b c)
    (hallowed : ∀ address, allowed' address →
      (a.getAccount address).nonce = 0 ∧ (a.getAccount address).codeHash = EMPTY_CODE_HASH ∨
        allowed address) :
    CreatesFresh allowed a c where
  nonce := hab.nonce.trans hbc.nonce
  blockState := hbc.blockState.trans hab.blockState
  created address h := hbc.created address (hab.created address h)
  fresh address hc ha := by
    by_cases hb : address ∈ b.createdAccounts
    · exact hab.fresh address hb ha
    · rcases hbc.fresh address hc hb with h | h
      · -- An account without code in the middle state had none in the first, unless allowed.
        by_cases ha : allowed address
        · exact .inr ha
        · exact .inl ⟨Classical.byContradiction fun ne =>
            UInt64.pos_iff_ne_zero.mp (UInt64.lt_of_lt_of_le (UInt64.pos_iff_ne_zero.mpr ne)
              (hab.nonce address)) h.1,
            hab.kept address ha h.2⟩
      · exact hallowed address h
  code address hc h :=
    hbc.code address hc (hab.code address (fun hb => hc (hbc.created address hb)) h)
  kept address ha h := by
    by_cases hb : allowed' address
    · rcases hallowed address hb with h' | h'
      · exact h'.2
      · exact absurd h' ha
    · exact hab.kept address ha (hbc.kept address hb h)

/-- A run that keeps the created accounts and which accounts have code creates only fresh ones. -/
theorem CreatesFresh.of_noNewCode {allowed : Address → Prop} {a b : TransactionState}
    (hn : NonceLe a b) (hp : b.blockState = a.blockState) (h : NoNewCode a b) :
    CreatesFresh allowed a b where
  nonce := hn
  blockState := hp
  created address hx := by rw [h.1]; exact hx
  fresh address hx hnot := absurd (h.1 ▸ hx) hnot
  code address _ hc := (h.2 address).mpr hc
  kept address _ hc := (h.2 address).mp hc

/-- The account at `address` holds code, or the transaction created it. -/
def CodeOrCreated (tx : TransactionState) (address : Address) : Prop :=
  (tx.getAccount address).codeHash ≠ EMPTY_CODE_HASH ∨ address ∈ tx.createdAccounts

/-- A run that creates only fresh accounts keeps an account that holds code or was created.

The account must not be allowed to lose its code. -/
theorem CodeOrCreated.of_createsFresh {allowed : Address → Prop} {a b : TransactionState}
    {address : Address} (h : CreatesFresh allowed a b) (hallowed : ¬allowed address)
    (hc : CodeOrCreated a address) : CodeOrCreated b address := by
  rcases hc with hc | hc
  · exact .inl fun hb => hc (h.kept address hallowed hb)
  · exact .inr (h.created address hc)

/-- A run that gives code to no account but one creates only fresh accounts.

That one account must hold code or have been created already. -/
theorem CreatesFresh.of_noNewCodeBut {address : Address} {a b : TransactionState}
    (hn : NonceLe a b) (hp : b.blockState = a.blockState) (h : NoNewCodeBut address a b)
    (home : CodeOrCreated a address) : CreatesFresh (fun _ => False) a b where
  nonce := hn
  blockState := hp
  created x hx := by rw [h.1]; exact hx
  fresh x hx hnot := absurd (h.1 ▸ hx) hnot
  code x hx hc := by
    by_cases hxa : x = address
    · subst hxa
      rcases home with home | home
      · exact absurd hc home
      · exact absurd (by rw [h.1]; exact home) hx
    · exact (h.2.1 x hxa).mpr hc
  kept x _ hc := by
    by_cases hxa : x = address
    · subst hxa
      exact h.2.2 hc
    · exact (h.2.1 x hxa).mp hc

omit [GasMeter Meter] in
/-- A step that changes only reads creates only fresh accounts. -/
theorem createsFresh_of_staticStep {a b : Evm fork Meter} (h : StaticStep a b) :
    CreatesFresh (fun _ => False) a.state b.state :=
  .of_noNewCode h.nonceLe h.blockState (.of_getAccount h.created (getAccount_of_staticStep h))

/-- Each write of a step keeps the message, and creates only fresh accounts.

That needs the current account of the frame to hold code or to have been created.

From Hegotá, SETSELFDELEGATE gives code to that account, by EIP-7851. -/
theorem stepRules_createsFresh :
    StepRules fork (fun a b : Evm fork Meter => b.message = a.message ∧
      (CodeOrCreated a.state a.message.currentTarget →
        CreatesFresh (fun _ => False) a.state b.state)) :=
  have T := ((stepRules_nonceLe (fork := fork) (Meter := Meter)).and stepRules_blockState).and
    stepRules_noNewCode
  have conv : ∀ {a b : Evm fork Meter},
      (NonceLe a.state b.state ∧ b.state.blockState = a.state.blockState) ∧
        (b.message = a.message ∧ NoNewCodeBut a.message.currentTarget a.state b.state) →
        b.message = a.message ∧ (CodeOrCreated a.state a.message.currentTarget →
          CreatesFresh (fun _ => False) a.state b.state) :=
    fun h => ⟨h.2.1, .of_noNewCodeBut h.1.1 h.1.2 h.2.2⟩
  { trans := fun hab hbc => ⟨hbc.1.trans hab.1, fun home =>
      (hab.2 home).trans
        (hbc.2 (by rw [hab.1]; exact home.of_createsFresh (hab.2 home) id)) fun _ h => h.elim⟩
    static := fun h => conv (T.static h)
    sstore := fun evm key value state h hr =>
      conv (T.sstore evm key value state h hr)
    tstore := fun evm key value => conv (T.tstore evm key value)
    vouch := fun evm key value => conv (T.vouch evm key value)
    log := fun log hs hsub hm hc => conv (T.log log hs hsub hm hc)
    selfdestruct := fun beneficiary refund h => conv (T.selfdestruct beneficiary refund h)
    incrementNonce := fun evm state hn h =>
      conv (T.incrementNonce evm state hn h)
    selfDelegate := fun hf evm delegate code hc hd hz =>
      conv (T.selfDelegate hf evm delegate code hc hd hz)
    incorporate := fun h =>
      ⟨message_incorporateChild _ _, by rw [state_incorporateChild]; exact h.2⟩ }

/-- A successful APPROVE gives code to no account and creates no account. -/
theorem createsFresh_approveStep {evm after : Evm fork Meter} (h : approveStep evm = .ok after) :
    CreatesFresh (fun _ => False) evm.state after.state :=
  .of_noNewCode (nonceLe_approveStep h) (blockState_approveStep h)
    (rel_approveStep NoNewCode.refl NoNewCode.trans
      (fun h => noNewCode_modifyState (fun _ _ hf => by cases hf; rfl) h)
      (fun h => noNewCode_modifyState (fun _ _ hf => by cases hf; rfl) h) h)

/-! ## Messages -/

/-- The state that a message starts its frame from keeps which accounts have code. -/
private theorem noNewCode_startState (message : Message fork) (state : TransactionState) :
    NoNewCode state (startState fork message state) := by
  refine .of_getAccount (createdAccounts_startState message state) fun address => ?_
  rcases startState_cases message state with ⟨-, hs⟩ | ⟨-, hs⟩ <;> rw [hs]
  · by_cases hne : address = message.currentTarget
    · subst hne
      exact TransactionState.getAccount_touchAccount_self _ _
    · exact TransactionState.getAccount_touchAccount hne

/-- The state that a message enters creates nothing from the state it is sent from.

It has the created accounts of that state, and gives code to no account. -/
theorem createsFresh_entered {message : Message fork} {state entry : TransactionState}
    {substate entrySubstate : Substate}
    (hentry : Entered fork message state substate entry entrySubstate) :
    CreatesFresh (fun _ => False) state entry := by
  rcases hentry with ⟨-, rfl, -⟩ | ⟨-, hm, -⟩
  · exact .of_noNewCode (nonceLe_startState message state) (blockState_startState message state)
      (noNewCode_startState message state)
  · exact .of_noNewCode ((nonceLe_startState message state).trans (nonceLe_moveEther hm))
      ((TransactionState.blockState_moveEther hm).trans (blockState_startState message state))
      ((noNewCode_startState message state).trans (noNewCode_moveEther hm))

/-- A call that creates only fresh accounts from the state it enters does so from its sender.

That holds after its rollback, whether or not it ends with an error. -/
theorem createsFresh_rollbackOnError {message : Message fork} {state entry : TransactionState}
    {substate entrySubstate : Substate} {ended : Evm fork Meter}
    (hentry : Entered fork message state substate entry entrySubstate)
    (hrun : CreatesFresh (fun _ => False) entry ended.state) :
    CreatesFresh (fun _ => False) state (rollbackOnError state ended).state := by
  have h := (createsFresh_entered hentry).trans hrun fun _ h => h.elim
  obtain ⟨hn, hp⟩ := nonceLe_rollbackOnError hentry ⟨hrun.nonce, hrun.blockState⟩
  have hc := (createdAccounts_rollbackOnError state ended).1
  refine ⟨hn, hp, fun x hx => hc ▸ h.created x hx, fun x hx hnot => h.fresh x (hc ▸ hx) hnot,
    fun x hx hcode => ?_, fun x hx hcode => ?_⟩
  · rw [hc] at hx
    rcases rollbackOnError_cases state ended with ⟨-, hr⟩ | ⟨-, hr⟩ <;> rw [hr]
    · unfold TransactionState.getAccount
      rw [TransactionState.getAccountOptional_restoreTxState h.blockState]
      exact hcode
    · exact h.code x hx hcode
  · rcases rollbackOnError_cases state ended with ⟨-, hr⟩ | ⟨-, hr⟩ <;> rw [hr] at hcode
    · unfold TransactionState.getAccount at hcode
      rw [TransactionState.getAccountOptional_restoreTxState h.blockState] at hcode
      exact hcode
    · exact h.kept x hx hcode

/-- A preparation of a creation adds its address to the created accounts.

It changes no other account. -/
private theorem prepareCreation_eq {state prepared : TransactionState} {address : Address}
    (hp : prepareCreation fork state address = .ok prepared) :
    prepared.createdAccounts = state.createdAccounts.insert address ∧
      ∀ other, other ≠ address → prepared.getAccount other = state.getAccount other := by
  rcases prepareCreation_eq_ok hp with ⟨-, h⟩ | ⟨-, rfl⟩
  · obtain ⟨_, -, -, hother⟩ := TransactionState.modifyState_eq_ok h
    exact ⟨TransactionState.createdAccounts_modifyState h,
      fun other hne => (hother other hne).trans rfl⟩
  · exact ⟨rfl, fun _ _ => rfl⟩

/-- A preparation of a creation adds its address to the created accounts. -/
theorem mem_createdAccounts_prepareCreation {state prepared : TransactionState}
    {address : Address} (hp : prepareCreation fork state address = .ok prepared) :
    address ∈ prepared.createdAccounts :=
  (prepareCreation_eq hp).1 ▸ Std.ExtTreeSet.mem_insert_self

/-- A preparation of a creation creates only its own address.

It changes no other account. -/
theorem createsFresh_prepareCreation {state prepared : TransactionState} {address : Address}
    -- The nonce of the new address is not the greatest nonce of EIP-2681.
    (guard : (state.getAccount address).nonce ≠ MAX_NONCE)
    (hp : prepareCreation fork state address = .ok prepared) :
    CreatesFresh (· = address) state prepared ∧
      ∀ other, other ≠ address → prepared.getAccount other = state.getAccount other := by
  obtain ⟨hc, hother⟩ := prepareCreation_eq hp
  refine ⟨⟨nonceLe_prepareCreation guard hp, blockState_prepareCreation hp,
    createdLe_prepareCreation hp, fun x hx hnot => ?_, fun x hx hcode => ?_,
    fun x hx hcode => ?_⟩, hother⟩
  · rw [hc, Std.ExtTreeSet.mem_insert] at hx
    rcases hx with hx | hx
    · exact .inr (Std.LawfulEqCmp.eq_of_compare hx).symm
    · exact absurd hx hnot
  · have hne : x ≠ address := by
      rintro rfl
      exact hx (hc ▸ Std.ExtTreeSet.mem_insert_self)
    rw [hother x hne]
    exact hcode
  · rw [← hother x hx]
    exact hcode

/-- A creation whose init code creates only fresh accounts does so, its own address aside.

The init code runs at the address of the creation.

That holds after its deposit of code, whether or not it ends with an error. -/
theorem createsFresh_depositCode {state prepared : TransactionState} {address : Address}
    {evm after : Evm fork Meter}
    -- The nonce of the new address is not the greatest nonce of EIP-2681.
    (guard : (state.getAccount address).nonce ≠ MAX_NONCE)
    (hp : prepareCreation fork state address = .ok prepared)
    (hm : CreatesFresh (fun _ => False) prepared evm.state)
    (htarget : evm.message.currentTarget = address)
    (hd : depositCode fork state evm = .ok after) :
    CreatesFresh (· = address) state after.state := by
  have h := (createsFresh_prepareCreation guard hp).1.trans hm fun _ h => h.elim
  obtain ⟨hn, hpar⟩ := nonceLe_prepareCreation_depositCode guard hp ⟨hm.nonce, hm.blockState⟩ hd
  have hc := (createdAccounts_depositCode hd).1
  refine ⟨hn, hpar, fun x hx => hc ▸ h.created x hx, fun x hx hnot => h.fresh x (hc ▸ hx) hnot,
    fun x hx hcode => ?_, fun x hx hcode => ?_⟩
  · rw [hc] at hx
    rcases (depositCode_cases hd).2.2 with hs | hs | hs | ⟨codeHash, -, hs⟩
    · rw [hs]
      unfold TransactionState.getAccount
      rw [TransactionState.getAccountOptional_restoreTxState h.blockState]
      exact hcode
    · rw [hs]
      exact h.code x hx hcode
    -- The deposit of code gives code to the address of the creation only.
    · have hne : x ≠ evm.message.currentTarget := by
        rintro rfl
        apply hx
        rw [htarget]
        exact hm.created _ ((prepareCreation_eq hp).1 ▸ Std.ExtTreeSet.mem_insert_self)
      unfold TransactionState.getAccount
      rw [(TransactionState.getAccount_setCode hs).2 x hne]
      exact h.code x hx hcode
    -- So does the deposit of an indicator.
    · have hne : x ≠ evm.message.currentTarget := by
        rintro rfl
        apply hx
        rw [htarget]
        exact hm.created _ ((prepareCreation_eq hp).1 ▸ Std.ExtTreeSet.mem_insert_self)
      rw [hs]
      unfold TransactionState.getAccount
      rw [TransactionState.getAccountOptional_clearPendingCode,
        TransactionState.getAccountOptional_adoptCode_of_ne _ _ hne]
      exact h.code x hx hcode
  · rcases (depositCode_cases hd).2.2 with hs | hs | hs | ⟨codeHash, -, hs⟩
    · rw [hs] at hcode
      unfold TransactionState.getAccount at hcode
      rw [TransactionState.getAccountOptional_restoreTxState h.blockState] at hcode
      exact hcode
    · rw [hs] at hcode
      exact h.kept x hx hcode
    -- The deposit of code changes only the address of the creation, which is allowed.
    · have hne : x ≠ evm.message.currentTarget := by
        rw [htarget]
        exact hx
      unfold TransactionState.getAccount at hcode
      rw [(TransactionState.getAccount_setCode hs).2 x hne] at hcode
      exact h.kept x hx hcode
    -- So does the deposit of an indicator.
    · have hne : x ≠ evm.message.currentTarget := by
        rw [htarget]
        exact hx
      rw [hs] at hcode
      unfold TransactionState.getAccount at hcode
      rw [TransactionState.getAccountOptional_clearPendingCode,
        TransactionState.getAccountOptional_adoptCode_of_ne _ _ hne] at hcode
      exact h.kept x hx hcode

/-- After a message, the resumed frame creates only fresh accounts from the frame that sent it. -/
theorem createsFresh_resume
    -- The frame, the caller, the child, the resumed frame, the message and the resume function.
    {evm caller child after : Evm fork Meter} {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    -- The step sends `message` from the frame `caller`.
    (h : step fork evm = .ok (.child caller message resume))
    -- The caller resumes with the child and gives the frame `after`.
    (resumed : resume child = .ok after)
    -- The caller creates only fresh accounts from the frame.
    (hcaller : CreatesFresh (fun _ => False) evm.state caller.state)
    -- A call child creates only fresh accounts from the caller, and a creation also its address.
    (hchild : ChildRelByKind (Meter := Meter)
      -- A call creates only fresh accounts.
      (fun _ state _ _ ended => CreatesFresh (fun _ => False) state ended.state)
      -- A creation creates only fresh accounts and its own address.
      (fun message state _ _ ended => CreatesFresh (· = message.currentTarget) state ended.state)
      caller message child) :
    -- The resumed frame creates only fresh accounts from the frame.
    CreatesFresh (fun _ => False) evm.state after.state := by
  have hs : after.state = child.state :=
    (sameContext_of_step_eq_child h resumed).state.trans (state_incorporateChild caller child)
  rw [hs]
  unfold ChildRelByKind ChildRel at hchild
  rcases ht : message.target with _ | target
  · simp only [ht] at hchild
    refine hcaller.trans hchild fun address heq => .inl ?_
    subst heq
    -- The step that sends a creation checks first that its address has nonce 0 and no code.
    exact TransactionState.accountDeployable_eq_true_iff.mp (step_eq_child_deployable h ht)
  · simp only [ht] at hchild
    exact hcaller.trans hchild fun _ h => h.elim

/-- The frame that resumes after a message keeps the message and the code of the frame before. -/
theorem createsFresh_messageCode_resume
    -- The frame, the caller, the child, the resumed frame, the message and the resume function.
    {evm caller child after : Evm fork Meter}
    {message : Message fork} {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    -- The step sends `message` from the frame `caller`.
    (h : step fork evm = .ok (.child caller message resume))
    -- The caller resumes with the child and gives the frame `after`.
    (resumed : resume child = .ok after)
    -- The caller creates only fresh accounts from the frame.
    (hcaller : CreatesFresh (fun _ => False) evm.state caller.state ∧
      -- The caller keeps the message and the code of the frame.
      caller.message = evm.message ∧ caller.code = evm.code)
    -- A call child creates only fresh accounts from the caller, and a creation also its address.
    (hchild : ChildRelByKind (Meter := Meter)
      -- A call creates only fresh accounts.
      (fun _ state _ _ ended => CreatesFresh (fun _ => False) state ended.state)
      -- A creation creates only fresh accounts and its own address.
      (fun message state _ _ ended => CreatesFresh (· = message.currentTarget) state ended.state)
      caller message child) :
    -- The resumed frame creates only fresh accounts from the frame.
    CreatesFresh (fun _ => False) evm.state after.state ∧
      -- The resumed frame keeps the message and the code of the frame.
      after.message = evm.message ∧ after.code = evm.code := by
  have same := sameContext_of_step_eq_child h resumed
  refine ⟨createsFresh_resume h resumed hcaller.1 hchild, ?_, ?_⟩
  · rw [same.message, message_incorporateChild]
    exact hcaller.2.1
  · rw [same.code, code_incorporateChild]
    exact hcaller.2.2

/-- A frame runs code only at an account that holds code or that its transaction created. -/
abbrev CodeAtCodeOrCreated (evm : Evm fork Meter) : Prop :=
  evm.code.size ≠ 0 → CodeOrCreated evm.state evm.message.currentTarget

/-- A call that a step sends runs code only at an account that holds code or was created.

The frame that sends it must run code only at such an account in the state of the caller.

The caller must create only fresh accounts from that frame. -/
theorem codeOrCreated_of_step_child {evm caller : Evm fork Meter} {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hinv : CodeAtCodeOrCreated evm) (h : step fork evm = .ok (.child caller message resume))
    (hcf : CreatesFresh (fun _ => False) evm.state caller.state) (call : message.target ≠ none) :
    message.code.size ≠ 0 → CodeOrCreated caller.state message.currentTarget := fun hne => by
  -- A call runs at the current account, or runs code only at an account with code.
  rcases step_eq_child_staticCode h call with heq | hstatic
  · rw [heq]
    exact (hinv (code_size_ne_zero_of_step_child h)).of_createsFresh hcf id
  · exact CodeOrCreated.of_createsFresh hcf id (.inl (hstatic hne))

/-- At every fork, a successful call creates only fresh accounts, a creation also its address. -/
theorem createsFresh_processMessage_induction [LawfulGasMeter Meter]
    -- The gas that the messages below carry.
    (n : Nat) :
    -- Take a call message with gas `n`, its start state and substate, and a meter it can hold.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      -- The call runs and ends with the frame `ended`.
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
        (message.code.size ≠ 0 → CodeOrCreated state message.currentTarget) →
        -- The call creates only fresh accounts.
        CreatesFresh (fun _ => False) state ended.val.state ∧ ended.val.message = message) ∧
    -- Take a creation message with gas `n`, its start state and substate, and a meter it can hold.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      -- The creation runs and ends with the frame `ended`.
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        -- The nonce of its new address is not the greatest nonce of EIP-2681.
        (state.getAccount message.currentTarget).nonce ≠ MAX_NONCE →
        -- The creation creates only fresh accounts and its own address.
        CreatesFresh (· = message.currentTarget) state ended.val.state) := by
  -- The proof is by strong induction on the gas of the message, for calls and creations together.
  have T := (stepRules_createsFresh (fork := fork) (Meter := Meter)).and stepRules_messageCode
  -- Two frames keep the message and the code, and create only fresh accounts.
  --
  -- That needs the first to run code only at an account that holds code or was created.
  let R : Evm fork Meter → Evm fork Meter → Prop := fun a b =>
    b.message = a.message ∧ b.code = a.code ∧
      (CodeAtCodeOrCreated a → CreatesFresh (fun _ => False) a.state b.state)
  let Mcall : Message fork → TransactionState → Substate → Meter → Evm fork Meter → Prop :=
    fun message state _ _ ended =>
      (message.code.size ≠ 0 → CodeOrCreated state message.currentTarget) →
        CreatesFresh (fun _ => False) state ended.state ∧ ended.message = message
  let Mcreate : Message fork → TransactionState → Substate → Meter → Evm fork Meter → Prop :=
    fun message state _ _ ended => CreatesFresh (· = message.currentTarget) state ended.state
  have ofStatic : ∀ {a b : Evm fork Meter}, StaticStep a b → R a b :=
    fun h => ⟨h.message, h.code, fun _ => createsFresh_of_staticStep h⟩
  have keeps : ∀ {a b : Evm fork Meter}, CodeAtCodeOrCreated a → R a b →
      CodeAtCodeOrCreated b := fun ha hab hs => by
    rw [hab.1]
    exact (ha (hab.2.1 ▸ hs)).of_createsFresh (hab.2.2 ha) id
  have steps : ∀ {evm : Evm fork Meter} {result : StepResult fork Meter},
      CodeAtCodeOrCreated evm → step fork evm = .ok result →
        StepResult.Keeps R (ChildRelByKind Mcall Mcreate) evm result := by
    intro evm result hinv h
    -- A frame without code stops at once.
    by_cases hsize : evm.code.size = 0
    · have h' := h
      unfold step stepWith at h'
      dsimp (config := { zeta := false }) only [id] at h'
      simp only [hsize, Nat.not_lt_zero, ↓reduceDIte, stopStep, Functor.map, Except.map,
        Except.ok.injEq] at h'
      subst h'
      exact ofStatic (.of_sameContext ⟨rfl, rfl, rfl, rfl⟩)
    have home := hinv hsize
    have r := T.step_of_approve (fun _ ha => ⟨⟨(approveStep_eq_ok ha).2.1,
      fun _ => createsFresh_approveStep ha⟩,
      (approveStep_eq_ok ha).2.1, (approveStep_eq_ok ha).2.2.1⟩) h
    cases result with
    | next after => exact ⟨r.2.1, r.2.2, fun _ => r.1.2 home⟩
    | child caller message resume =>
      have hcf : CreatesFresh (fun _ => False) evm.state caller.state := r.1.1.2 home
      refine ⟨⟨r.1.2.1, r.1.2.2, fun _ => hcf⟩, fun child after hres hc => ?_⟩
      have hchild : ChildRelByKind (Meter := Meter)
          (fun _ state _ _ ended => CreatesFresh (fun _ => False) state ended.state)
          (fun message state _ _ ended =>
            CreatesFresh (· = message.currentTarget) state ended.state)
          caller message child := by
        unfold ChildRelByKind ChildRel at hc ⊢
        rcases ht : message.target with _ | target
        · simp only [ht] at hc ⊢
          exact hc
        · simp only [ht] at hc ⊢
          exact (hc (codeOrCreated_of_step_child hinv h hcf (by simp [ht]))).1
      obtain ⟨hf, hm, hcode⟩ :=
        createsFresh_messageCode_resume h hres ⟨hcf, r.1.2.1, r.1.2.2⟩ hchild
      exact ⟨hm, hcode, fun _ => hf⟩
  have both := processMessage_rel_guarded_byKind (fork := fork) (Meter := Meter) (R := R)
    (Inv := CodeAtCodeOrCreated) (Mcall := Mcall) (Mcreate := Mcreate)
    (fun evm => ofStatic (.refl evm))
    (fun hab hbc => ⟨hbc.1.trans hab.1, hbc.2.1.trans hab.2.1, fun ha =>
      (hab.2.2 ha).trans (hbc.2.2 (keeps ha hab)) fun _ h => h.elim⟩)
    keeps
    (fun evm error _ => ofStatic (staticStep_exceptionalHalt evm error))
    steps
    (fun _ _ => ofStatic (.of_sameContext ⟨rfl, rfl, rfl, rfl⟩))
    (fun h _ => ofStatic (staticStep_runPrecompile h))
    (fun {_ state _ _ _ _ ended} hentry hrun home => by
      -- The frame starts from the state that the message enters, which keeps the account.
      have hstart := fun hs => (home hs).of_createsFresh (createsFresh_entered hentry) id
      have hr := hrun hstart
      exact ⟨createsFresh_rollbackOnError hentry (hr.2.2 hstart),
        (message_rollbackOnError state ended).trans hr.1⟩)
    (fun guard hp hm hd => by
      -- Init code runs at the address of the creation, which the preparation created.
      have hm := hm fun _ => .inr (mem_createdAccounts_prepareCreation hp)
      exact createsFresh_depositCode guard hp hm.1 (congrArg (·.currentTarget) hm.2) hd)
    n
  exact both

/-- A call that returns a frame creates only accounts with nonce 0 and no code at its start.

It gives code to no account without code that it does not create, and takes code from none.

A call that runs code must run it at an account that holds code or was created.

That holds at every fork, whether or not the call ends with an error. -/
theorem createsFresh_processMessage [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    (h : processMessage fork message state substate meter held = .ok ended)
    (home : message.code.size ≠ 0 → CodeOrCreated state message.currentTarget) :
    CreatesFresh (fun _ => False) state ended.val.state :=
  ((createsFresh_processMessage_induction message.gas).1 message state substate meter held rfl
    ended h home).1

/-- A creation that returns a frame creates only its own address and fresh accounts.

It gives code to no account without code that it does not create.

It takes code from no account but its own address.

The nonce of its new address must not be the greatest.

That holds at every fork, whether or not the creation ends with an error. -/
theorem createsFresh_processCreateMessage [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas} {ended}
    -- The nonce of the new address is not the greatest nonce of EIP-2681.
    (guard : (state.getAccount message.currentTarget).nonce ≠ MAX_NONCE)
    (h : processCreateMessage fork message state substate meter held = .ok ended) :
    CreatesFresh (· = message.currentTarget) state ended.val.state :=
  (createsFresh_processMessage_induction message.gas).2 message state substate meter held rfl
    ended h guard

end EthLib.Execution.Evm
