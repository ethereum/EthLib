module

public import EthLib.Execution.Proofs.Evm.Call.MessageCall
public import EthLib.Execution.Proofs.State.Frame

/-!
# Proofs: a creation reads the same whether its value moves first or last

A creation prepares its target, starts its message, then moves a nonzero value to the target.

Moving a nonzero value first, then preparing the target, gives the same state.

Moving a zero value first gives the same reads, with other records of reads and writes.

Sources: the Yellow Paper (§7), EIP-161 and EIP-7523.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Bytes32 Fork Hash32 U256)
open EthLib.Execution.State
open EthLib.Execution.State.TransactionState

/-! ## The reads of a transaction state -/

/-- What a state reads: accounts, storage, transient storage, code, creations, wipes and block. -/
private structure CreationView where
  /-- The account at each address, or none. -/
  account : Address → Option Account
  /-- The storage word at each address and key. -/
  storage : Address → Bytes32 → U256
  /-- The transient storage word at each address and key. -/
  transient : Address → Bytes32 → U256
  /-- The code at each code hash. -/
  code : Hash32 → Except StateError ByteArray
  /-- The accounts that the transaction created. -/
  created : Std.ExtTreeSet Address
  /-- The addresses whose earlier storage the transaction wiped. -/
  clears : Std.ExtTreeSet Address
  /-- The block state that the transaction runs on. -/
  blockState : BlockState

/-- The reads of a transaction state. -/
private def viewOf (tx : TransactionState) : CreationView :=
  { account := tx.getAccountOptional
    storage := tx.getStorage
    transient := tx.getTransientStorage
    code := tx.getCode
    created := tx.createdAccounts
    clears := tx.storageClears
    blockState := tx.blockState }

/-- The reads with the account at `address` set to `account`. -/
private def CreationView.setAccount (view : CreationView) (address : Address)
    (account : Option Account) : CreationView :=
  { view with account := fun other => if other = address then account else view.account other }

/-- The reads with the storage of `address` wiped. -/
private def CreationView.wipe (view : CreationView) (address : Address) : CreationView :=
  { view with
    storage := fun other key => if other = address then 0 else view.storage other key
    clears := view.clears.insert address }

/-- The reads with `address` recorded as created. -/
private def CreationView.markCreated (view : CreationView) (address : Address) : CreationView :=
  { view with created := view.created.insert address }

/-! ## What each update does to the reads -/

/-- Setting the account at an address sets its read. -/
private theorem viewOf_setAccount (tx : TransactionState) (address : Address)
    (account : Option Account) :
    viewOf (tx.setAccount address account) = (viewOf tx).setAccount address account := by
  unfold viewOf CreationView.setAccount
  congr 1
  funext other
  by_cases h : other = address
  · subst h
    simp [getAccountOptional_setAccount_self]
  · simp [h, getAccountOptional_setAccount_of_ne _ _ h]

/-- A record of a read changes no read. -/
private theorem viewOf_recordAccountRead (tx : TransactionState) (address : Address) :
    viewOf (tx.recordAccountRead address) = viewOf tx := rfl

/-- Wiping the storage of an address wipes its reads. -/
private theorem viewOf_destroyStorage (tx : TransactionState) (address : Address) :
    viewOf (tx.destroyStorage address) = (viewOf tx).wipe address := by
  unfold viewOf CreationView.wipe
  congr 1
  funext other key
  by_cases h : other = address
  · subst h
    simp [getStorage_destroyStorage]
  · simp [h, getStorage_destroyStorage_of_ne _ h]

/-- A record of a creation adds the address to the created accounts. -/
private theorem viewOf_markAccountCreated (tx : TransactionState) (address : Address) :
    viewOf (tx.markAccountCreated address) = (viewOf tx).markCreated address := rfl

/-- A change deletes the account it computes at once: from Paris, when it is empty (EIP-7523). -/
private def DeletedAsEmpty (fork : Fork) (account : Account) : Prop :=
  fork ≥ .paris ∧ account = EMPTY_ACCOUNT

private instance (fork : Fork) (account : Account) : Decidable (DeletedAsEmpty fork account) := by
  unfold DeletedAsEmpty
  infer_instance

/-- A new account is empty exactly when it is the empty account. -/
private theorem accountExistsAndIsEmpty_setAccount_self (tx : TransactionState)
    (address : Address) (account : Account) :
    (tx.setAccount address (some account)).accountExistsAndIsEmpty address =
      decide (account = EMPTY_ACCOUNT) := by
  obtain ⟨nonce, balance, codeHash⟩ := account
  simp only [accountExistsAndIsEmpty, getAccountOptional_setAccount_self, EMPTY_ACCOUNT,
    Account.mk.injEq]
  by_cases h1 : nonce = 0 <;> by_cases h2 : codeHash = EMPTY_CODE_HASH <;>
    by_cases h3 : balance = 0 <;> simp [h1, h2, h3]

/-- A change sets the new account, or deletes it with its storage when it is deleted as empty. -/
private theorem viewOf_modifyState {fork : Fork} {tx tx' : TransactionState} {address : Address}
    {f : Account → Except StateError Account} {account : Account}
    (hf : f (tx.getAccount address) = .ok account) (h : tx.modifyState fork address f = .ok tx') :
    viewOf tx' = if DeletedAsEmpty fork account then
        ((viewOf tx).setAccount address none).wipe address
      else (viewOf tx).setAccount address (some account) := by
  obtain ⟨account', hf', rfl⟩ := modifyState_eq_ok_iff.mp h
  rw [hf, Except.ok.injEq] at hf'
  subst hf'
  rw [accountExistsAndIsEmpty_setAccount_self]
  by_cases hdeleted : DeletedAsEmpty fork account
  · have hcond : (decide (fork ≥ Fork.paris) && decide (account = EMPTY_ACCOUNT)) = true := by
      simp only [DeletedAsEmpty] at hdeleted
      simp [hdeleted]
    simp only [hcond, hdeleted, ↓reduceIte]
    simp only [destroyAccount, viewOf_setAccount, viewOf_destroyStorage, viewOf_recordAccountRead]
    unfold CreationView.setAccount CreationView.wipe
    congr 1
    funext other
    by_cases h : other = address <;> simp [h]
  · have hcond : ¬ (decide (fork ≥ Fork.paris) && decide (account = EMPTY_ACCOUNT)) = true := by
      simp only [DeletedAsEmpty] at hdeleted
      simpa using hdeleted
    simp only [hcond, hdeleted, ↓reduceIte, Bool.false_eq_true]
    rw [viewOf_setAccount, viewOf_recordAccountRead]

/-- An account with a nonzero nonce is never deleted as empty. -/
private theorem not_deletedAsEmpty_of_nonce {fork : Fork} {account : Account}
    (h : account.nonce ≠ 0) : ¬ DeletedAsEmpty fork account :=
  fun ⟨_, hempty⟩ => h (by rw [hempty]; rfl)

/-- A change that keeps its account sets it. -/
private theorem viewOf_modifyState_keep {fork : Fork} {tx tx' : TransactionState}
    {address : Address} {f : Account → Except StateError Account} {account : Account}
    (hf : f (tx.getAccount address) = .ok account) (h : tx.modifyState fork address f = .ok tx')
    (hkeep : ¬ DeletedAsEmpty fork account) :
    viewOf tx' = (viewOf tx).setAccount address (some account) := by
  rw [viewOf_modifyState hf h, ite_eq_right hkeep]

/-- Adding one to the nonce sets the account, with its nonce one higher. -/
private theorem viewOf_incrementNonce {fork : Fork} {tx tx' : TransactionState}
    {address : Address}
    -- The nonce of the address is not the greatest nonce of EIP-2681.
    (guard : (tx.getAccount address).nonce ≠ MAX_NONCE)
    (h : tx.incrementNonce fork address = .ok tx') :
    viewOf tx' = (viewOf tx).setAccount address
      (some { tx.getAccount address with nonce := (tx.getAccount address).nonce + 1 }) :=
  viewOf_modifyState_keep (f := fun account => .ok { account with nonce := account.nonce + 1 })
    rfl h (not_deletedAsEmpty_of_nonce (State.nonce_add_one_ne_zero guard))

/-- The preparation wipes the storage and marks the creation (Yellow Paper §7).

From Spurious Dragon, it also raises the nonce (EIP-161). -/
private theorem viewOf_prepareCreation {fork : Fork} {tx prepared : TransactionState}
    {address : Address}
    -- The nonce of the address is not the greatest nonce of EIP-2681.
    (guard : (tx.getAccount address).nonce ≠ MAX_NONCE)
    -- The preparation of the address succeeds with `prepared`.
    (h : prepareCreation fork tx address = .ok prepared) :
    viewOf prepared = if fork ≥ .spuriousDragon then
        (((viewOf tx).wipe address).markCreated address).setAccount address
          (some { tx.getAccount address with nonce := (tx.getAccount address).nonce + 1 })
      else ((viewOf tx).wipe address).markCreated address := by
  rcases prepareCreation_eq_ok h with ⟨hfork, hinc⟩ | ⟨hfork, rfl⟩
  · rw [ite_eq_left hfork,
      viewOf_incrementNonce (tx := (tx.destroyStorage address).markAccountCreated address)
      guard hinc, viewOf_markAccountCreated,
      viewOf_destroyStorage]
    rfl
  · rw [ite_eq_right (show ¬ fork ≥ .spuriousDragon from Nat.not_le_of_lt hfork),
      viewOf_markAccountCreated, viewOf_destroyStorage]

/-- A touch gives an absent account the empty account, and leaves a present one. -/
private theorem viewOf_touchAccount (tx : TransactionState) (address : Address) :
    viewOf (tx.touchAccount address) = if ((viewOf tx).account address).isSome then viewOf tx
      else (viewOf tx).setAccount address (some EMPTY_ACCOUNT) := by
  unfold touchAccount accountExists
  split <;> rename_i h
  · rw [ite_eq_left (show ((viewOf tx).account address).isSome = true from h)]
  · rw [ite_eq_right (show ¬ ((viewOf tx).account address).isSome = true from h),
      viewOf_setAccount]

/-- An account reads from the view, as the empty account when absent. -/
private theorem getAccount_eq_viewOf (tx : TransactionState) (address : Address) :
    tx.getAccount address = ((viewOf tx).account address).getD EMPTY_ACCOUNT := rfl

/-- Paris comes after Spurious Dragon. -/
private theorem spuriousDragon_le_of_paris_le {fork : Fork} (h : fork ≥ .paris) :
    fork ≥ .spuriousDragon :=
  Nat.le_trans (by decide) h

/-- A move of ether is a debit, then a credit. -/
private theorem moveEther_split {fork : Fork} {tx moved : TransactionState}
    {sender recipient : Address} {amount : U256}
    (h : tx.moveEther fork sender recipient amount = .ok moved) : ∃ debited,
      tx.modifyState fork sender (Account.debit sender amount) = .ok debited ∧
      debited.modifyState fork recipient (Account.credit recipient amount) = .ok moved := by
  unfold moveEther at h
  cases h1 : tx.modifyState fork sender (Account.debit sender amount) with
  | error e => rw [h1] at h; cases h
  | ok debited => rw [h1] at h; exact ⟨debited, rfl, h⟩

/-- A debit that succeeds leaves at least the amount, and takes it. -/
private theorem debit_ok {sender : Address} {amount : U256} {before after : Account}
    (h : Account.debit sender amount before = .ok after) :
    ¬ before.balance < amount ∧ after = { before with balance := before.balance - amount } := by
  unfold Account.debit at h
  split at h
  · cases h
  · rename_i hfunds
    exact ⟨hfunds, by cases h; rfl⟩

/-- A credit that succeeds stays below 2^256, and adds the amount. -/
private theorem credit_ok {recipient : Address} {amount : U256} {before after : Account}
    (h : Account.credit recipient amount before = .ok after) :
    before.balance.toNat + amount.toNat < 2 ^ 256 ∧
      after = { before with balance := before.balance + amount } := by
  unfold Account.credit at h
  split at h
  · rename_i hfit
    exact ⟨hfit, by cases h; rfl⟩
  · cases h

/-! ## The two orders -/

/-- The reads after a creation that moves `value` from the caller to the target.

The caller held `callerAccount`, and the target held `targetAccount`. -/
private def createdView (fork : Fork) (view : CreationView) (caller target : Address)
    (callerAccount targetAccount : Account) (value : U256) : CreationView :=
  (((view.setAccount caller (some { callerAccount with
      balance := callerAccount.balance - value })).wipe target).markCreated target).setAccount
    target (some { targetAccount with
      balance := targetAccount.balance + value
      nonce := targetAccount.nonce + (if fork ≥ .spuriousDragon then 1 else 0) })

/-- Moving the value first, then preparing the target, gives the reads of a creation. -/
private theorem viewOf_moveEther_prepareCreation {fork : Fork}
    {tx moved prepared : TransactionState} {caller target : Address} {value : U256}
    {callerAccount : Account}
    -- The caller is not the target.
    (hne : caller ≠ target)
    -- The caller has an account.
    (hcaller : tx.getAccountOptional caller = some callerAccount)
    -- The nonce of the caller is not zero.
    (hnonce : callerAccount.nonce ≠ 0)
    -- The nonce of the target is not the greatest nonce of EIP-2681.
    (guard : (tx.getAccount target).nonce ≠ MAX_NONCE)
    -- The value moves first.
    (hmove : tx.moveEther fork caller target value = .ok moved)
    -- The target is prepared next.
    (hprepare : prepareCreation fork moved target = .ok prepared) :
    -- The reads are those of the creation.
    viewOf prepared =
      createdView fork (viewOf tx) caller target callerAccount (tx.getAccount target) value := by
  obtain ⟨debited, h1, h2⟩ := moveEther_split hmove
  have hgc : tx.getAccount caller = callerAccount := by
    rw [getAccount_eq_viewOf]
    simp [viewOf, hcaller]
  obtain ⟨acc1, hd, -⟩ := modifyState_eq_ok_iff.mp h1
  rw [hgc] at hd
  obtain ⟨-, rfl⟩ := debit_ok hd
  -- The caller keeps its nonce, so the debit never deletes it.
  have v1 := viewOf_modifyState_keep (by rw [hgc]; exact hd) h1
    (not_deletedAsEmpty_of_nonce (fork := fork)
      (account := { callerAccount with balance := callerAccount.balance - value }) hnonce)
  have hga : debited.getAccount target = tx.getAccount target := by
    rw [getAccount_eq_viewOf, getAccount_eq_viewOf, v1]
    simp [CreationView.setAccount, Ne.symm hne]
  obtain ⟨acc2, hcr, -⟩ := modifyState_eq_ok_iff.mp h2
  rw [hga] at hcr
  obtain ⟨-, rfl⟩ := credit_ok hcr
  have v2 := viewOf_modifyState (by rw [hga]; exact hcr) h2
  rw [viewOf_prepareCreation (by rw [(moveEther_nonce_codeHash hmove target).1]; exact guard)
    hprepare]
  generalize ha0 : tx.getAccount target = a0 at v2 ⊢
  by_cases hg : DeletedAsEmpty fork { a0 with balance := a0.balance + value }
  · -- From Paris, an empty target is deleted by the credit, then recreated by the preparation.
    rw [ite_eq_left hg] at v2
    obtain ⟨hp, he⟩ := hg
    have hsd := spuriousDragon_le_of_paris_le hp
    obtain ⟨n, b, ch⟩ := a0
    simp only [EMPTY_ACCOUNT, Account.mk.injEq] at he
    obtain ⟨rfl, hb, rfl⟩ := he
    rw [ite_eq_left hsd, getAccount_eq_viewOf, v2]
    simp only [createdView, ite_eq_left hsd, hb, v1]
    simp [CreationView.setAccount, CreationView.wipe, CreationView.markCreated]
    refine ⟨?_, ?_, ?_⟩
    · funext x
      by_cases h : x = target <;> simp [h, EMPTY_ACCOUNT]
    · funext x k
      by_cases h : x = target <;> simp [h]
    · -- The credit and the preparation both wipe the storage of the target.
      apply Std.ExtTreeSet.ext_mem
      intro x
      simp
  · rw [ite_eq_right hg] at v2
    rw [getAccount_eq_viewOf, v2, v1]
    by_cases hsd : fork ≥ .spuriousDragon
    · simp only [ite_eq_left hsd, createdView]
      simp [CreationView.setAccount, CreationView.wipe, CreationView.markCreated]
      funext x
      by_cases h : x = target <;> simp [h]
    · simp only [ite_eq_right hsd, createdView]
      simp [CreationView.setAccount, CreationView.wipe, CreationView.markCreated]

/-- The start of a message is a touch of its target before Paris. -/
private theorem startState_eq (fork : Fork) (message : Message fork) (state : TransactionState) :
    startState fork message state =
      if fork < .paris then state.touchAccount message.currentTarget else state := rfl

/-- After the preparation and the start, the target has its nonce raised from Spurious Dragon.

Before Paris, the start gives an absent target the empty account (EIP-161). -/
private theorem viewOf_startState {fork : Fork} {message : Message fork}
    {tx prepared : TransactionState}
    -- The nonce of the target is not the greatest nonce of EIP-2681.
    (guard : (tx.getAccount message.currentTarget).nonce ≠ MAX_NONCE)
    -- The target is prepared.
    (hprepare : prepareCreation fork tx message.currentTarget = .ok prepared) :
    -- The start wipes and marks the target, and sets its account, with the new nonce.
    viewOf (startState fork message prepared) =
      (((viewOf tx).wipe message.currentTarget).markCreated message.currentTarget).setAccount
        message.currentTarget (some { tx.getAccount message.currentTarget with
          nonce := (tx.getAccount message.currentTarget).nonce +
            (if fork ≥ .spuriousDragon then 1 else 0) }) := by
  have vp := viewOf_prepareCreation guard hprepare
  rw [startState_eq]
  generalize message.currentTarget = target at vp ⊢
  by_cases hsd : fork ≥ .spuriousDragon
  · rw [ite_eq_left hsd] at vp
    simp only [ite_eq_left hsd]
    split
    · rw [viewOf_touchAccount, vp]
      simp [CreationView.setAccount]
    · rw [vp]
  · -- Before Spurious Dragon, the touch gives an absent target the empty account, of nonce 0.
    rw [ite_eq_right hsd] at vp
    have hpar : fork < .paris := Nat.lt_of_not_le (fun h => hsd (spuriousDragon_le_of_paris_le h))
    simp only [ite_eq_right hsd, ite_eq_left hpar, viewOf_touchAccount, vp]
    rw [getAccount_eq_viewOf]
    cases ho : (viewOf tx).account target with
    | none =>
      simp [CreationView.setAccount, CreationView.wipe, CreationView.markCreated, ho]
    | some x =>
      simp only [CreationView.setAccount, CreationView.wipe, CreationView.markCreated, ho,
        Option.isSome_some, ite_true, Option.getD_some]
      congr 1
      funext b
      by_cases h : b = target <;> simp [h, ho]

/-! ## The states of the two orders -/

/-- A change that keeps its new account records the read, then sets the account. -/
private theorem modifyState_eq_keep {fork : Fork} {tx : TransactionState} {address : Address}
    {f : Account → Except StateError Account} {account : Account}
    (hf : f (tx.getAccount address) = .ok account) (hkeep : ¬ DeletedAsEmpty fork account) :
    tx.modifyState fork address f =
      .ok ((tx.recordAccountRead address).setAccount address (some account)) := by
  rw [modifyState_eq_ok_iff]
  refine ⟨account, hf, ?_⟩
  rw [accountExistsAndIsEmpty_setAccount_self, ite_eq_right]
  simpa [DeletedAsEmpty] using hkeep

/-- A raise of a nonce records the read, then sets the account, which it never deletes. -/
private theorem incrementNonce_eq (fork : Fork) (tx : TransactionState) (address : Address)
    -- The nonce of the address is not the greatest nonce of EIP-2681.
    (guard : (tx.getAccount address).nonce ≠ MAX_NONCE) :
    tx.incrementNonce fork address = .ok ((tx.recordAccountRead address).setAccount address
      (some { tx.getAccount address with nonce := (tx.getAccount address).nonce + 1 })) :=
  modifyState_eq_keep rfl (not_deletedAsEmpty_of_nonce (State.nonce_add_one_ne_zero guard))

/-- From Spurious Dragon, the preparation of a creation records the read, then sets the account.

The account is the wiped one, with its nonce raised by one. -/
private theorem prepareCreation_eq_of_guard (hfork : .spuriousDragon ≤ fork)
    {tx prepared : TransactionState} {address : Address}
    -- The nonce of the address is not the greatest nonce of EIP-2681.
    (guard : (tx.getAccount address).nonce ≠ MAX_NONCE)
    -- The preparation of the address succeeds with `prepared`.
    (h : prepareCreation fork tx address = .ok prepared) :
    -- The prepared state wipes and marks the address, then sets its account with the grown nonce.
    prepared = (((tx.destroyStorage address).markAccountCreated address).recordAccountRead
        address).setAccount address
      (some { tx.getAccount address with nonce := (tx.getAccount address).nonce + 1 }) := by
  have hinc := incrementNonce_eq_of_prepareCreation hfork h
  rw [incrementNonce_eq fork ((tx.destroyStorage address).markAccountCreated address) address guard,
    Except.ok.injEq] at hinc
  exact hinc.symm

/-- An account with a nonzero balance is never deleted as empty. -/
private theorem not_deletedAsEmpty_of_balance {fork : Fork} {account : Account}
    (h : account.balance ≠ 0) : ¬ DeletedAsEmpty fork account :=
  fun ⟨_, hempty⟩ => h (by rw [hempty]; rfl)

/-- A nonzero value added without overflow gives a nonzero sum. -/
private theorem add_ne_zero_of_fit {balance value : U256} (hvalue : value ≠ 0)
    (hfit : balance.toNat + value.toNat < 2 ^ 256) : balance + value ≠ 0 := by
  intro h
  have hsum := congrArg BitVec.toNat h
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt hfit] at hsum
  have hv : value.toNat ≠ 0 := fun h0 => hvalue (BitVec.eq_of_toNat_eq (by simpa using h0))
  rw [show (0 : U256).toNat = 0 from rfl] at hsum
  omega

/-- A touch of an address that has just been set changes nothing. -/
private theorem touchAccount_setAccount_self (tx : TransactionState) (address : Address)
    (account : Account) :
    (tx.setAccount address (some account)).touchAccount address =
      tx.setAccount address (some account) := by
  simp [touchAccount, accountExists, getAccountOptional_setAccount_self]

/-- The written accounts and the read accounts after each step of a creation. -/
private theorem accountWrites_setAccount (tx : TransactionState) (address : Address)
    (account : Option Account) :
    (tx.setAccount address account).accountWrites = tx.accountWrites.insert address account := rfl

private theorem accountReads_recordAccountRead (tx : TransactionState) (address : Address) :
    (tx.recordAccountRead address).accountReads = tx.accountReads.insert address := rfl

private theorem accountWrites_recordAccountRead (tx : TransactionState) (address : Address) :
    (tx.recordAccountRead address).accountWrites = tx.accountWrites := rfl

private theorem accountReads_setAccount (tx : TransactionState) (address : Address)
    (account : Option Account) :
    (tx.setAccount address account).accountReads = tx.accountReads := rfl

private theorem accountWrites_wipe (tx : TransactionState) (address : Address) :
    ((tx.destroyStorage address).markAccountCreated address).accountWrites = tx.accountWrites :=
  rfl

private theorem accountReads_wipe (tx : TransactionState) (address : Address) :
    ((tx.destroyStorage address).markAccountCreated address).accountReads = tx.accountReads :=
  rfl

/-- Two transaction states with the same fields are equal. -/
private theorem eq_of_fields {a b : TransactionState} (h1 : a.blockState = b.blockState)
    (h2 : a.accountWrites = b.accountWrites) (h3 : a.storageWrites = b.storageWrites)
    (h4 : a.codeWrites = b.codeWrites) (h5 : a.createdAccounts = b.createdAccounts)
    (h6 : a.storageClears = b.storageClears) (h7 : a.transientStorage = b.transientStorage)
    (h8 : a.accountReads = b.accountReads) (h9 : a.storageReads = b.storageReads)
    (h10 : a.pendingCode = b.pendingCode) (h11 : a.vouchStorage = b.vouchStorage) : a = b := by
  cases a
  cases b
  simp_all

/-! ## The commutation -/

/-- Moving a nonzero value, then preparing the target, gives the state of a creation.

The creation prepares the target, starts its message, then moves the value. -/
theorem prepareCreation_moveEther_comm {fork : Fork} {message : Message fork}
    {tx moved other prepared : TransactionState}
    -- The caller is not the target.
    (hne : message.caller ≠ message.currentTarget)
    -- The nonce of the caller is not zero, as after its increase.
    (hnonce : (tx.getAccount message.caller).nonce ≠ 0)
    -- The nonce of the target is not the greatest nonce of EIP-2681.
    (guard : (tx.getAccount message.currentTarget).nonce ≠ MAX_NONCE)
    -- The value is not zero.
    (hvalue : message.value ≠ 0)
    -- Moving the value first succeeds, with the state `moved`.
    (hmove : tx.moveEther fork message.caller message.currentTarget message.value = .ok moved)
    -- Preparing the target then succeeds, with the state `other`.
    (hprepare : prepareCreation fork moved message.currentTarget = .ok other)
    -- Preparing the target first succeeds, with the state `prepared`.
    (hprepared : prepareCreation fork tx message.currentTarget = .ok prepared) :
    -- Starting the message, then moving the value, gives the state `other`.
    (startState fork message prepared).moveEther fork message.caller message.currentTarget
      message.value = .ok other := by
  rw [startState_eq]
  generalize message.caller = caller at *
  generalize message.currentTarget = target at *
  generalize message.value = value at *
  -- Moving first: the debit of the caller, then the credit of the target, which keeps both.
  obtain ⟨debited, h1, h2⟩ := moveEther_split hmove
  obtain ⟨acc1, hd, -⟩ := modifyState_eq_ok_iff.mp h1
  obtain ⟨hfunds, rfl⟩ := debit_ok hd
  rw [modifyState_eq_keep hd (not_deletedAsEmpty_of_nonce hnonce), Except.ok.injEq] at h1
  subst h1
  have hgt : ((tx.recordAccountRead caller).setAccount caller
      (some { tx.getAccount caller with balance := (tx.getAccount caller).balance - value })
      ).getAccount target = tx.getAccount target := by
    simp [getAccount, getAccountOptional_setAccount_of_ne _ _ (Ne.symm hne)]
  obtain ⟨acc2, hcr, -⟩ := modifyState_eq_ok_iff.mp h2
  rw [hgt] at hcr
  obtain ⟨hfit, rfl⟩ := credit_ok hcr
  rw [modifyState_eq_keep (by rw [hgt]; exact hcr)
    (not_deletedAsEmpty_of_balance (add_ne_zero_of_fit hvalue hfit)), Except.ok.injEq] at h2
  subst h2
  -- A wipe and a record of a creation change no account.
  have hwiped : ∀ state : TransactionState, ∀ address,
      ((state.destroyStorage target).markAccountCreated target).getAccount address =
        state.getAccount address := fun _ _ => rfl
  by_cases hsd : fork ≥ .spuriousDragon
  · -- From Spurious Dragon, both orders raise the nonce of the target.
    have hinc := prepareCreation_eq_of_guard hsd
      (by rw [(moveEther_nonce_codeHash hmove target).1]; exact guard) hprepare
    have hinc' := prepareCreation_eq_of_guard hsd guard hprepared
    subst hinc hinc'
    -- The start touches the target, which already has an account.
    rw [show ∀ state : TransactionState, ∀ account : Account,
        (if fork < .paris then (state.setAccount target (some account)).touchAccount target
          else state.setAccount target (some account)) = state.setAccount target (some account)
        from fun state account => by
          split
          · exact touchAccount_setAccount_self state target account
          · rfl]
    unfold moveEther
    -- Then the debit of the caller, and the credit of the target, which keep both.
    rw [modifyState_eq_keep (account :=
        { tx.getAccount caller with balance := (tx.getAccount caller).balance - value })
      (by
        simp only [getAccount, getAccountOptional_setAccount_of_ne _ _ hne]
        exact hd)
      (not_deletedAsEmpty_of_nonce hnonce)]
    simp only [bind, Except.bind]
    rw [modifyState_eq_keep (account :=
        { tx.getAccount target with
          nonce := (tx.getAccount target).nonce + 1
          balance := (tx.getAccount target).balance + value })
      (by
        simp only [getAccount, getAccountOptional_setAccount_of_ne _ _ (Ne.symm hne),
          getAccountOptional_recordAccountRead, getAccountOptional_setAccount_self,
          Option.getD_some, Account.credit]
        split
        · rfl
        · exact absurd hfit ‹_›)
      (not_deletedAsEmpty_of_nonce (State.nonce_add_one_ne_zero guard))]
    -- Each account that a step reads is the one that the step before set.
    have hself : ∀ (state : TransactionState) (address : Address) (account : Account),
        (state.setAccount address (some account)).getAccount address = account := by
      intro state address account
      simp [getAccount, getAccountOptional_setAccount_self]
    simp only [hself]
    congr 1
    apply eq_of_fields
    -- Only the written accounts and the read accounts come in another order.
    all_goals try rfl
    · apply Std.ExtTreeMap.ext_getElem?
      intro other
      simp only [accountWrites_setAccount, accountWrites_recordAccountRead, accountWrites_wipe,
        Std.ExtTreeMap.getElem?_insert, Std.compare_eq_iff_eq]
      by_cases h1 : target = other <;> by_cases h2 : caller = other <;> simp [h1, h2]
    · apply Std.ExtTreeSet.ext_mem
      intro other
      simp only [accountReads_setAccount, accountReads_recordAccountRead, accountReads_wipe,
        Std.ExtTreeSet.mem_insert, Std.compare_eq_iff_eq]
      by_cases h1 : target = other <;> by_cases h2 : caller = other <;> simp [h1, h2]
  · -- Before Spurious Dragon, no nonce is raised, and the start touches the target.
    have hlt : fork < .spuriousDragon := Nat.lt_of_not_le hsd
    rcases prepareCreation_eq_ok hprepare with ⟨hge, -⟩ | ⟨-, rfl⟩
    · exact absurd hge hsd
    rcases prepareCreation_eq_ok hprepared with ⟨hge, -⟩ | ⟨-, rfl⟩
    · exact absurd hge hsd
    have hpar : fork < .paris := Nat.lt_trans hlt (by decide)
    rw [ite_eq_left hpar]
    -- The touch keeps the account that each address reads.
    have hcaller : (((tx.destroyStorage target).markAccountCreated target).touchAccount
        target).getAccount caller = tx.getAccount caller := by
      rw [getAccount_touchAccount hne, hwiped]
    have htarget : (((tx.destroyStorage target).markAccountCreated target).touchAccount
        target).getAccount target = tx.getAccount target := by
      rw [getAccount_touchAccount_self, hwiped]
    unfold moveEther
    rw [modifyState_eq_keep (account :=
        { tx.getAccount caller with balance := (tx.getAccount caller).balance - value })
      (by rw [hcaller]; exact hd) (not_deletedAsEmpty_of_nonce hnonce)]
    simp only [bind, Except.bind]
    rw [modifyState_eq_keep (account :=
        { tx.getAccount target with balance := (tx.getAccount target).balance + value })
      (by
        simp only [getAccount, getAccountOptional_setAccount_of_ne _ _ (Ne.symm hne),
          getAccountOptional_recordAccountRead]
        rw [← getAccount, htarget]
        exact hcr)
      (not_deletedAsEmpty_of_balance (add_ne_zero_of_fit hvalue hfit))]
    congr 1
    unfold touchAccount
    split <;> apply eq_of_fields
    -- Only the written accounts and the read accounts come in another order.
    all_goals try rfl
    all_goals first
      | (apply Std.ExtTreeMap.ext_getElem?
         intro other
         simp only [accountWrites_setAccount, accountWrites_recordAccountRead, accountWrites_wipe,
           Std.ExtTreeMap.getElem?_insert, Std.compare_eq_iff_eq]
         by_cases h1 : target = other <;> by_cases h2 : caller = other <;> simp [h1, h2])
      | (apply Std.ExtTreeSet.ext_mem
         intro other
         simp only [accountReads_setAccount, accountReads_recordAccountRead, accountReads_wipe,
           Std.ExtTreeSet.mem_insert, Std.compare_eq_iff_eq]
         by_cases h1 : target = other <;> by_cases h2 : caller = other <;> simp [h1, h2])

/-- Moving a zero value, then preparing the target, reads as the start of a creation.

The records of reads and of writes differ: moving first writes the caller back with its account. -/
theorem prepareCreation_moveEther_comm_zero {fork : Fork} {message : Message fork}
    {tx moved other prepared : TransactionState}
    -- The caller is not the target.
    (hne : message.caller ≠ message.currentTarget)
    -- The nonce of the caller is not zero, as after its increase.
    (hnonce : (tx.getAccount message.caller).nonce ≠ 0)
    -- The nonce of the target is not the greatest nonce of EIP-2681.
    (guard : (tx.getAccount message.currentTarget).nonce ≠ MAX_NONCE)
    -- The value is zero.
    (hvalue : message.value = 0)
    -- Moving the value first succeeds, with the state `moved`.
    (hmove : tx.moveEther fork message.caller message.currentTarget message.value = .ok moved)
    -- Preparing the target then succeeds, with the state `other`.
    (hprepare : prepareCreation fork moved message.currentTarget = .ok other)
    -- Preparing the target first succeeds, with the state `prepared`.
    (hprepared : prepareCreation fork tx message.currentTarget = .ok prepared) :
    -- The start reads the accounts, storage, transient storage and code of `other`.
    ReadsAs (startState fork message prepared) other ∧
      -- Both record the same created accounts.
      (startState fork message prepared).createdAccounts = other.createdAccounts ∧
      -- Both run on the same block state.
      (startState fork message prepared).blockState = other.blockState ∧
      -- Both wipe the storage of the same addresses.
      (startState fork message prepared).storageClears = other.storageClears := by
  -- The caller has an account, since its nonce is not zero.
  have hcaller : tx.getAccountOptional message.caller = some (tx.getAccount message.caller) := by
    cases h : tx.getAccountOptional message.caller with
    | none =>
      rw [getAccount, h] at hnonce
      exact absurd rfl hnonce
    | some account => simp [getAccount, h]
  have hA := viewOf_moveEther_prepareCreation hne hcaller hnonce guard hmove hprepare
  have hB := viewOf_startState (message := message) guard hprepared
  have heq : viewOf (startState fork message prepared) = viewOf other := by
    rw [hB, hA, hvalue]
    generalize message.caller = caller at *
    generalize message.currentTarget = target at *
    simp only [createdView]
    simp only [CreationView.setAccount, CreationView.wipe, CreationView.markCreated]
    congr 1
    funext b
    by_cases h : b = target
    · simp [h]
    · by_cases h' : b = caller
      · subst h'
        simp [h, viewOf, hcaller]
      · simp [h, h']
  refine ⟨⟨fun address _ => ⟨?_, fun key => ?_, fun key => ?_⟩, fun codeHash => ?_⟩,
    congrArg CreationView.created heq, congrArg CreationView.blockState heq,
    congrArg CreationView.clears heq⟩
  · exact congrArg (fun view => view.account address) heq
  · exact congrArg (fun view => view.storage address key) heq
  · exact congrArg (fun view => view.transient address key) heq
  · exact congrArg (fun view => view.code codeHash) heq

end EthLib.Execution.Evm
