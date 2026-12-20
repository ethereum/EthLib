module

public import EthLib.Execution.Proofs.State.Tracker
import EthLib.Base.Except

/-!
# Proofs: the addresses that a write of the transaction state touches

Each write of a transaction's state names the addresses it changes.

It leaves the account, the storage and the transient storage of every other address as they were.

The end of a transaction clears the transient storage of every address, so it is left out.

Code is kept under its hash and not under an address, so the statements leave it out.
-/

@[expose] public section

namespace EthLib.Execution.State.TransactionState

open EthLib.Base

/-- The state `tx'` reads as `tx` at every address outside `touched`.

That holds for the account, every word of storage and every word of transient storage.

It says nothing of the original words of storage, the created accounts or the records of reads. -/
def SameOutside (touched : List Address) (tx tx' : TransactionState) : Prop :=
  ∀ address, address ∉ touched →
    tx'.getAccountOptional address = tx.getAccountOptional address ∧
    (∀ key, tx'.getStorage address key = tx.getStorage address key) ∧
    ∀ key, tx'.getTransientStorage address key = tx.getTransientStorage address key

/-! ## The relation -/

/-- A state reads as itself outside every list of addresses. -/
theorem SameOutside.refl (touched : List Address) (tx : TransactionState) :
    SameOutside touched tx tx :=
  fun _ _ => ⟨rfl, fun _ => rfl, fun _ => rfl⟩

/-- The relation composes, over the union of the two lists. -/
theorem SameOutside.trans {first second : List Address} {tx tx' tx'' : TransactionState}
    (h : SameOutside first tx tx') (h' : SameOutside second tx' tx'') :
    SameOutside (first ++ second) tx tx'' := by
  intro address hmem
  rw [List.mem_append, not_or] at hmem
  obtain ⟨a, s, t⟩ := h address hmem.1
  obtain ⟨a', s', t'⟩ := h' address hmem.2
  exact ⟨a'.trans a, fun key => (s' key).trans (s key), fun key => (t' key).trans (t key)⟩

/-- The relation still holds for a list that contains the first one. -/
theorem SameOutside.mono {first second : List Address} {tx tx' : TransactionState}
    (h : SameOutside first tx tx') (sub : first ⊆ second) : SameOutside second tx tx' :=
  fun address hmem => h address fun hfirst => hmem (sub hfirst)

/-- Outside the list, the second state reads the same account as the first. -/
theorem SameOutside.getAccount_eq {touched : List Address} {tx tx' : TransactionState}
    {address : Address} (h : SameOutside touched tx tx') (hout : address ∉ touched) :
    tx'.getAccount address = tx.getAccount address := by
  unfold getAccount
  rw [(h address hout).1]

/-! ## Each write -/

/-- Setting an account touches that address only. -/
theorem sameOutside_setAccount (tx : TransactionState) (address : Address)
    (account : Option Account) : SameOutside [address] tx (tx.setAccount address account) :=
  fun other hmem =>
    ⟨getAccountOptional_setAccount_of_ne tx account (by simpa using hmem), fun _ => rfl,
      fun _ => rfl⟩

/-- An adoption of code touches the address it names only. -/
theorem sameOutside_adoptCode (tx : TransactionState) (address : Address) (codeHash : Hash32) :
    SameOutside [address] tx (tx.adoptCode address codeHash) := by
  rcases adoptCode_cases tx address codeHash with h | ⟨_, -, -, h⟩
  · rw [h]
    exact SameOutside.refl _ tx
  · rw [h]
    exact fun other hmem =>
      ⟨getAccountOptional_setAccount_of_ne tx _ (by simpa using hmem), fun _ => rfl,
        fun _ => rfl⟩

/-- Recording a pending code hash touches no address. -/
theorem sameOutside_setPendingCode (tx : TransactionState) (address : Address)
    (codeHash : Hash32) : SameOutside [] tx (tx.setPendingCode address codeHash) :=
  SameOutside.refl _ tx

/-- Writing the pending code hashes touches the addresses that have one only. -/
theorem sameOutside_writePendingCode (fork : Fork) (tx : TransactionState) :
    SameOutside (tx.pendingCode.toList.map (·.1)) tx (tx.writePendingCode fork) := by
  unfold writePendingCode
  split
  · exact SameOutside.refl _ tx
  · rw [Std.ExtTreeMap.foldl_eq_foldl_toList]
    suffices ∀ (l : List (Address × Hash32)) (t : TransactionState),
        SameOutside (l.map (·.1)) t (l.foldl (fun t p => t.adoptCode p.1 p.2) t) by
      intro other hmem
      exact (this tx.pendingCode.toList tx other hmem)
    intro l
    induction l with
    | nil => exact fun t => SameOutside.refl _ t
    | cons p l ih =>
      intro t
      have := (sameOutside_adoptCode t p.1 p.2).trans (ih (t.adoptCode p.1 p.2))
      exact this.mono (by intro x hx; simpa using hx)

/-- A record of an account read touches no address. -/
theorem sameOutside_recordAccountRead (tx : TransactionState) (address : Address) :
    SameOutside [] tx (tx.recordAccountRead address) :=
  fun _ _ => ⟨rfl, fun _ => rfl, fun _ => rfl⟩

/-- A record of a storage read touches no address. -/
theorem sameOutside_recordStorageRead (tx : TransactionState) (address : Address)
    (key : Bytes32) : SameOutside [] tx (tx.recordStorageRead address key) :=
  fun _ _ => ⟨rfl, fun _ => rfl, fun _ => rfl⟩

/-- Taking the records of reads of another state touches no address. -/
theorem sameOutside_withReadsOf (tx other : TransactionState) :
    SameOutside [] tx (tx.withReadsOf other) :=
  fun _ _ => ⟨rfl, fun _ => rfl, fun _ => rfl⟩

/-- Wiping the storage of an address touches that address only. -/
theorem sameOutside_destroyStorage (tx : TransactionState) (address : Address) :
    SameOutside [address] tx (tx.destroyStorage address) :=
  fun other hmem =>
    ⟨rfl, fun key => getStorage_destroyStorage_of_ne tx (by simpa using hmem) key, fun _ => rfl⟩

/-- Deleting an account touches that address only. -/
theorem sameOutside_destroyAccount (tx : TransactionState) (address : Address) :
    SameOutside [address] tx (tx.destroyAccount address) :=
  ((sameOutside_destroyStorage tx address).trans
    (sameOutside_setAccount _ address none)).mono (by simp)

/-- A record of the creation of an account touches no address.

It changes the original words of storage at that address, which the relation leaves out. -/
theorem sameOutside_markAccountCreated (tx : TransactionState) (address : Address) :
    SameOutside [] tx (tx.markAccountCreated address) :=
  fun _ _ => ⟨rfl, fun _ => rfl, fun _ => rfl⟩

/-- Giving an address the empty account touches that address only. -/
theorem sameOutside_touchAccount (tx : TransactionState) (address : Address) :
    SameOutside [address] tx (tx.touchAccount address) := by
  unfold touchAccount
  split
  · exact SameOutside.refl _ tx
  · exact sameOutside_setAccount tx address _

/-- A touch of an account keeps the code of every code hash. -/
theorem getCode_touchAccount (tx : TransactionState) (address : Address) (hash : Hash32) :
    (tx.touchAccount address).getCode hash = tx.getCode hash := by
  unfold touchAccount
  split <;> rfl

/-- A touch of an account keeps the block state. -/
theorem blockState_touchAccount (tx : TransactionState) (address : Address) :
    (tx.touchAccount address).blockState = tx.blockState := by
  unfold touchAccount
  split <;> rfl

/-- After a touch, the address has an account. -/
theorem isSome_getAccountOptional_touchAccount (tx : TransactionState) (address : Address) :
    ((tx.touchAccount address).getAccountOptional address).isSome := by
  unfold touchAccount
  split
  · assumption
  · simp [setAccount, getAccountOptional]

/-- A touch of an account keeps the account at every other address. -/
theorem getAccount_touchAccount {tx : TransactionState} {address other : Address}
    (hne : other ≠ address) : (tx.touchAccount address).getAccount other = tx.getAccount other := by
  unfold getAccount
  rw [(sameOutside_touchAccount tx address other (by simpa using hne)).1]

/-- A touch of an account keeps the account it reads at that address.

An address with no account reads as the empty account before and after. -/
theorem getAccount_touchAccount_self (tx : TransactionState) (address : Address) :
    (tx.touchAccount address).getAccount address = tx.getAccount address := by
  unfold touchAccount
  split
  · rfl
  · rename_i hnot
    have hnone : tx.getAccountOptional address = none := by
      simpa [accountExists, Option.isSome_iff_ne_none] using hnot
    simp [getAccount, getAccountOptional_setAccount_self, hnone]

/-- A write of transient storage touches the address it names only. -/
theorem sameOutside_setTransientStorage (tx : TransactionState) (address : Address)
    (key : Bytes32) (value : U256) :
    SameOutside [address] tx (tx.setTransientStorage address key value) :=
  fun other hmem =>
    ⟨rfl, fun _ => rfl, fun otherKey =>
      getTransientStorage_setTransientStorage_of_ne tx value (Or.inl (by simpa using hmem))⟩

/-- A successful write of storage touches the address it names only. -/
theorem sameOutside_setStorage {tx tx' : TransactionState} {address : Address} {key : Bytes32}
    {value : U256} (h : tx.setStorage address key value = .ok tx') :
    SameOutside [address] tx tx' :=
  fun other hmem =>
    ⟨getAccountOptional_setStorage h,
      fun _ => getStorage_setStorage_of_ne h (Or.inl (by simpa using hmem)),
      getTransientStorage_setStorage h other⟩

/-- A successful change of an account touches that address only. -/
theorem sameOutside_modifyState {fork : Fork} {tx tx' : TransactionState} {address : Address}
    {f : Account → Except StateError Account} (h : tx.modifyState fork address f = .ok tx') :
    SameOutside [address] tx tx' := by
  obtain ⟨account, -, rfl⟩ := modifyState_eq_ok_iff.mp h
  have base : SameOutside [address] tx
      ((tx.recordAccountRead address).setAccount address (some account)) :=
    ((sameOutside_recordAccountRead tx address).trans
      (sameOutside_setAccount _ address (some account))).mono (by simp)
  split
  · exact (base.trans (sameOutside_destroyAccount _ address)).mono (by simp)
  · exact base

/-- A successful increment of a nonce touches that address only. -/
theorem sameOutside_incrementNonce {fork : Fork} {tx tx' : TransactionState} {address : Address}
    (h : tx.incrementNonce fork address = .ok tx') : SameOutside [address] tx tx' :=
  sameOutside_modifyState h

/-- A successful write of a balance touches that address only. -/
theorem sameOutside_setAccountBalance {fork : Fork} {tx tx' : TransactionState}
    {address : Address} {amount : U256} (h : tx.setAccountBalance fork address amount = .ok tx') :
    SameOutside [address] tx tx' :=
  sameOutside_modifyState h

/-- A successful creation of ether at an address touches that address only. -/
theorem sameOutside_createEther {fork : Fork} {tx tx' : TransactionState} {address : Address}
    {amount : U256} (h : tx.createEther fork address amount = .ok tx') :
    SameOutside [address] tx tx' :=
  sameOutside_modifyState h

/-- A successful write of the code of an address touches that address only.

The code itself is kept under its hash, so the statement leaves it out. -/
theorem sameOutside_setCode {fork : Fork} {tx tx' : TransactionState} {address : Address}
    {code : ByteArray} (h : tx.setCode fork address code = .ok tx') :
    SameOutside [address] tx tx' := by
  dsimp only [setCode, storeCode] at h
  split at h
  · exact sameOutside_modifyState h
  · -- Storing the code changes no account, storage or transient storage.
    have base : ∀ codeWrites, SameOutside [] tx { tx with codeWrites } :=
      fun _ _ _ => ⟨rfl, fun _ => rfl, fun _ => rfl⟩
    exact (base _ |>.trans (sameOutside_modifyState h)).mono (by simp)

/-- A successful clear of an account touches that address only. -/
theorem sameOutside_clearAccountPreservingBalance {fork : Fork} {tx tx' : TransactionState}
    {address : Address} (h : tx.clearAccountPreservingBalance fork address = .ok tx') :
    SameOutside [address] tx tx' :=
  ((sameOutside_destroyStorage tx address).trans (sameOutside_modifyState h)).mono (by simp)

/-- Clearing an account leaves every other account unchanged. -/
theorem getAccount_clearAccountPreservingBalance_of_ne {fork : Fork} {tx tx' : TransactionState}
    {address other : Address} (h : tx.clearAccountPreservingBalance fork address = .ok tx')
    (hne : other ≠ address) : tx'.getAccount other = tx.getAccount other := by
  unfold getAccount
  rw [(sameOutside_clearAccountPreservingBalance h other (by simpa using hne)).1]

/-- A successful move of ether touches the sender and the recipient only. -/
theorem sameOutside_moveEther {fork : Fork} {tx tx' : TransactionState}
    {sender recipient : Address} {amount : U256}
    (h : tx.moveEther fork sender recipient amount = .ok tx') :
    SameOutside [sender, recipient] tx tx' := by
  unfold moveEther at h
  obtain ⟨mid, h1, h⟩ := bind_ok_iff.mp h
  exact ((sameOutside_modifyState h1).trans (sameOutside_modifyState h)).mono (by simp)

/-- Moving ether keeps the storage of every address other than the two parties. -/
theorem getStorage_moveEther_of_ne {fork : Fork} {tx tx' : TransactionState}
    {sender recipient other : Address} {amount : U256}
    (h : tx.moveEther fork sender recipient amount = .ok tx') (hs : other ≠ sender)
    (hr : other ≠ recipient) (key : Bytes32) :
    tx'.getStorage other key = tx.getStorage other key :=
  (sameOutside_moveEther h other (by simp [hs, hr])).2.1 key

/-- A move of a value that is not 0 from an account with a nonce or code keeps all storage. -/
theorem getStorage_moveEther_of_nonceOrCode {fork : Fork} {tx tx' : TransactionState}
    {sender recipient : Address} {amount : U256}
    -- The move of `amount` from `sender` to `recipient` in `tx` gives the state `tx'`.
    (h : tx.moveEther fork sender recipient amount = .ok tx')
    -- The amount is not 0: from Paris, a credit of 0 deletes an empty or missing recipient.
    (hv : amount ≠ 0)
    -- The sender has a nonce that is not 0 or a code that is not empty.
    (hs : (tx.getAccount sender).nonce ≠ 0 ∨
      (tx.getAccount sender).codeHash ≠ EMPTY_CODE_HASH)
    -- Take any address and any key of its storage.
    (address : Address) (key : Bytes32) :
    -- The word at that key reads the same after the move.
    tx'.getStorage address key = tx.getStorage address key := by
  unfold moveEther at h
  obtain ⟨mid, h1, h⟩ := bind_ok_iff.mp h
  obtain ⟨debited, hf1, hs1, -⟩ := modifyState_eq_ok h1
  obtain ⟨credited, hf2, hs2, -⟩ := modifyState_eq_ok h
  -- The debit keeps the nonce and the code of the sender, so it is not the empty account.
  have keep1 : tx.getStorage address key = mid.getStorage address key := by
    by_cases ha : address = sender
    · subst ha
      refine (getStorage_modifyState_self h1 (.inr ?_) key).symm
      rw [hs1, Account.debit_frame hf1]
      rcases hs with hn | hc
      · exact fun he => hn (congrArg Account.nonce he)
      · exact fun he => hc (congrArg Account.codeHash he)
    · simp [getStorage_modifyState h1, ha]
  -- The credit fits below 2^256, so the recipient's balance is at least the amount, not 0.
  have keep2 : mid.getStorage address key = tx'.getStorage address key := by
    by_cases ha : address = recipient
    · subst ha
      refine (getStorage_modifyState_self h (.inr ?_) key).symm
      rw [hs2]
      unfold Account.credit at hf2
      split at hf2
      · rename_i hfit
        cases hf2
        intro he
        have hb := congrArg BitVec.toNat (congrArg Account.balance he)
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt hfit] at hb
        have zero : BitVec.toNat (0 : U256) = 0 := rfl
        simp only [EMPTY_ACCOUNT, zero] at hb
        exact hv (BitVec.eq_of_toNat_eq (by rw [zero]; omega))
      · cases hf2
    · simp [getStorage_modifyState h, ha]
  rw [← keep2, ← keep1]

/-- The account at an address that holds code is not empty, so no change of it deletes it. -/
theorem accountExistsAndIsEmpty_setAccount_of_code {tx : TransactionState} {address : Address}
    {account : Account} (hcode : account.codeHash ≠ EMPTY_CODE_HASH) :
    (tx.setAccount address (some account)).accountExistsAndIsEmpty address = false := by
  simp [accountExistsAndIsEmpty, getAccountOptional_setAccount_self, hcode]

/-- A change whose result holds code records a read of the account, then sets it. -/
theorem modifyState_eq_of_code {fork : Fork} {tx tx' : TransactionState} {address : Address}
    {f : Account → Except StateError Account} (h : tx.modifyState fork address f = .ok tx')
    (keeps : ∀ account, f (tx.getAccount address) = .ok account →
      account.codeHash ≠ EMPTY_CODE_HASH) :
    ∃ account, f (tx.getAccount address) = .ok account ∧
      tx' = (tx.recordAccountRead address).setAccount address (some account) := by
  obtain ⟨account, hf, rfl⟩ := modifyState_eq_ok_iff.mp h
  refine ⟨account, hf, ?_⟩
  split
  · rename_i hc
    simp [accountExistsAndIsEmpty_setAccount_of_code (keeps account hf)] at hc
  · rfl

/-- A move of ether from an account that holds code to itself touches no address. -/
theorem sameOutside_moveEther_self {fork : Fork}
    {tx tx' : TransactionState} {address : Address} {amount : U256}
    (hcode : (tx.getAccount address).codeHash ≠ EMPTY_CODE_HASH)
    (h : tx.moveEther fork address address amount = .ok tx') : SameOutside [] tx tx' := by
  unfold moveEther at h
  obtain ⟨mid, h1, h⟩ := bind_ok_iff.mp h
  have debit : ∀ account, Account.debit address amount (tx.getAccount address) = .ok account →
      account.codeHash ≠ EMPTY_CODE_HASH := by
    intro account hf
    rw [Account.debit_frame hf]
    exact hcode
  obtain ⟨acc1, hf1, rfl⟩ := modifyState_eq_of_code h1 debit
  simp only [Account.debit] at hf1
  split at hf1
  · cases hf1
  · cases hf1
    have hget : ((tx.recordAccountRead address).setAccount address
        (some { tx.getAccount address with balance := (tx.getAccount address).balance - amount
          })).getAccount address =
        { tx.getAccount address with balance := (tx.getAccount address).balance - amount } := by
      simp [getAccount, getAccountOptional_setAccount_self]
    change modifyState fork _ address (Account.credit address amount) = .ok tx' at h
    have credit : ∀ account, Account.credit address amount
        (((tx.recordAccountRead address).setAccount address (some { tx.getAccount address with
          balance := (tx.getAccount address).balance - amount })).getAccount address) =
          .ok account → account.codeHash ≠ EMPTY_CODE_HASH := by
      intro account hf
      rw [hget] at hf
      rw [Account.credit_frame hf]
      exact hcode
    obtain ⟨acc2, hf2, rfl⟩ := modifyState_eq_of_code h credit
    rw [hget] at hf2
    simp only [Account.credit] at hf2
    split at hf2
    · cases hf2
      intro b _
      refine ⟨?_, fun _ => rfl, fun _ => rfl⟩
      by_cases hb : b = address
      · subst hb
        have hsome : tx.getAccountOptional b = some (tx.getAccount b) := by
          cases hx : tx.getAccountOptional b with
          | some account => simp [getAccount, hx]
          | none => exact absurd (by simp [getAccount, hx, EMPTY_ACCOUNT]) hcode
        rw [hsome, getAccountOptional_setAccount_self]
        congr 1
        cases hacc : tx.getAccount b
        simp [BitVec.sub_add_cancel]
      · simp [getAccountOptional_setAccount_of_ne _ _ hb]
    · cases hf2

/-- The deletion of the touched empty accounts touches those accounts only. -/
theorem sameOutside_destroyTouchedEmptyAccounts (fork : Fork) (tx : TransactionState)
    (touched : List Address) :
    SameOutside touched tx (tx.destroyTouchedEmptyAccounts fork touched) :=
  -- Each step deletes at most the account it visits, which `touched` lists.
  destroyTouchedEmptyAccounts_invariant (SameOutside touched tx) (SameOutside.refl _ tx)
    fun s hs a ha _ =>
      have step : SameOutside touched s (s.destroyAccount a) :=
        (sameOutside_destroyAccount s a).mono (by simpa using ha)
      (hs.trans step).mono (by simp)

/-! ## The block of the state

Every write within a transaction keeps the block state that it starts from.

So a rollback after a run of writes meets the hypothesis of the rollback lemma.

The storage write and the touch of an account have theirs next to their other lemmas.
-/

/-- A record of an account read keeps the block state. -/
theorem blockState_recordAccountRead (tx : TransactionState) (address : Address) :
    (tx.recordAccountRead address).blockState = tx.blockState := rfl

/-- A record of a storage read keeps the block state. -/
theorem blockState_recordStorageRead (tx : TransactionState) (address : Address) (key : Bytes32) :
    (tx.recordStorageRead address key).blockState = tx.blockState := rfl

/-- Taking the records of reads of another state keeps the block state. -/
theorem blockState_withReadsOf (tx other : TransactionState) :
    (tx.withReadsOf other).blockState = tx.blockState := rfl

/-- Setting an account keeps the block state. -/
theorem blockState_setAccount (tx : TransactionState) (address : Address)
    (account : Option Account) :
    (tx.setAccount address account).blockState = tx.blockState := rfl

/-- Wiping the storage of an address keeps the block state. -/
theorem blockState_destroyStorage (tx : TransactionState) (address : Address) :
    (tx.destroyStorage address).blockState = tx.blockState := rfl

/-- Deleting an account keeps the block state. -/
theorem blockState_destroyAccount (tx : TransactionState) (address : Address) :
    (tx.destroyAccount address).blockState = tx.blockState := rfl

/-- A record of the creation of an account keeps the block state. -/
theorem blockState_markAccountCreated (tx : TransactionState) (address : Address) :
    (tx.markAccountCreated address).blockState = tx.blockState := rfl

/-- A write of transient storage keeps the block state. -/
theorem blockState_setTransientStorage (tx : TransactionState) (address : Address) (key : Bytes32)
    (value : U256) : (tx.setTransientStorage address key value).blockState = tx.blockState := rfl

/-- A successful change of an account keeps the block state. -/
theorem blockState_modifyState {fork : Fork} {tx tx' : TransactionState} {address : Address}
    {f : Account → Except StateError Account} (h : tx.modifyState fork address f = .ok tx') :
    tx'.blockState = tx.blockState := by
  obtain ⟨account, -, rfl⟩ := modifyState_eq_ok_iff.mp h
  split <;> rfl

/-- A successful move of ether keeps the block state. -/
theorem blockState_moveEther {fork : Fork} {tx tx' : TransactionState}
    {sender recipient : Address} {amount : U256}
    (h : tx.moveEther fork sender recipient amount = .ok tx') : tx'.blockState = tx.blockState := by
  unfold moveEther at h
  obtain ⟨mid, h1, h⟩ := bind_ok_iff.mp h
  exact (blockState_modifyState h).trans (blockState_modifyState h1)

/-- A successful creation of ether keeps the block state. -/
theorem blockState_createEther {fork : Fork} {tx tx' : TransactionState} {address : Address}
    {amount : U256} (h : tx.createEther fork address amount = .ok tx') :
    tx'.blockState = tx.blockState :=
  blockState_modifyState h

/-- A successful write of a balance keeps the block state. -/
theorem blockState_setAccountBalance {fork : Fork} {tx tx' : TransactionState}
    {address : Address} {amount : U256} (h : tx.setAccountBalance fork address amount = .ok tx') :
    tx'.blockState = tx.blockState :=
  blockState_modifyState h

/-- A successful increment of a nonce keeps the block state. -/
theorem blockState_incrementNonce {fork : Fork} {tx tx' : TransactionState} {address : Address}
    (h : tx.incrementNonce fork address = .ok tx') : tx'.blockState = tx.blockState :=
  blockState_modifyState h

/-- An adoption of code keeps the block of the state. -/
theorem blockState_adoptCode (tx : TransactionState) (address : Address) (codeHash : Hash32) :
    (tx.adoptCode address codeHash).blockState = tx.blockState :=
  (adoptCode_fields tx address codeHash).1

/-- Recording a pending code hash keeps the block of the state. -/
theorem blockState_setPendingCode (tx : TransactionState) (address : Address) (codeHash : Hash32) :
    (tx.setPendingCode address codeHash).blockState = tx.blockState :=
  rfl

/-- Writing the pending code hashes keeps the block of the state. -/
theorem blockState_writePendingCode (fork : Fork) (tx : TransactionState) :
    (tx.writePendingCode fork).blockState = tx.blockState :=
  (writePendingCode_fields fork tx).1

/-- A successful write of the code of an address keeps the block state. -/
theorem blockState_setCode {fork : Fork} {tx tx' : TransactionState} {address : Address}
    {code : ByteArray} (h : tx.setCode fork address code = .ok tx') :
    tx'.blockState = tx.blockState := by
  dsimp only [setCode, storeCode] at h
  split at h
  · exact blockState_modifyState h
  · exact (blockState_modifyState h).trans rfl

/-- A successful clear of an account keeps the block state. -/
theorem blockState_clearAccountPreservingBalance {fork : Fork} {tx tx' : TransactionState}
    {address : Address} (h : tx.clearAccountPreservingBalance fork address = .ok tx') :
    tx'.blockState = tx.blockState :=
  blockState_modifyState (tx := tx.destroyStorage address) h

/-- The deletion of the touched empty accounts keeps the block state. -/
theorem blockState_destroyTouchedEmptyAccounts (fork : Fork) (tx : TransactionState)
    (touched : List Address) :
    (tx.destroyTouchedEmptyAccounts fork touched).blockState = tx.blockState :=
  destroyTouchedEmptyAccounts_invariant (fun s => s.blockState = tx.blockState) rfl
    fun _ hs _ _ _ => hs

/-- A rollback keeps the block state it rolls back. -/
theorem blockState_restoreTxState (tx snapshot : TransactionState) :
    (tx.restoreTxState snapshot).blockState = tx.blockState := rfl

/-! ## A rollback -/

/-- A rollback to a snapshot on the same block state gives back the snapshot's accounts and storage.

That holds for the account, the storage and the transient storage at every address. -/
theorem sameOutside_restoreTxState {tx snapshot : TransactionState}
    -- A snapshot taken before a run of writes has the block state after them.
    (hblockState : tx.blockState = snapshot.blockState) :
    SameOutside [] snapshot (tx.restoreTxState snapshot) :=
  fun address _ =>
    ⟨getAccountOptional_restoreTxState hblockState address,
      getStorage_restoreTxState hblockState address,
      getTransientStorage_restoreTxState tx snapshot address⟩

/-! ## A state that reads as another -/

/-- The state `tx` reads as the state `S`.

It has the account, the current storage and the transient storage of `S` at every address.

It has the code of `S` at every code hash. -/
def ReadsAs (tx S : TransactionState) : Prop :=
  -- The two may differ in the reads that they record.
  --
  -- They may also differ in the block before the transaction.
  --
  -- They may differ in the accounts that the transaction created and the storage that it wiped.
  --
  -- So the original storage and the account before the transaction may differ.
  SameOutside [] S tx ∧ ∀ codeHash, tx.getCode codeHash = S.getCode codeHash

/-- A state reads as itself. -/
theorem ReadsAs.refl (S : TransactionState) : ReadsAs S S :=
  ⟨SameOutside.refl [] S, fun _ => rfl⟩

/-- A state that reads as one that reads as `S` reads as `S`. -/
theorem ReadsAs.trans {tx tx' S : TransactionState} (h : ReadsAs tx tx') (h' : ReadsAs tx' S) :
    ReadsAs tx S :=
  ⟨h'.1.trans h.1, fun codeHash => (h.2 codeHash).trans (h'.2 codeHash)⟩

/-- A record of an account read keeps a state that reads as `S`. -/
theorem ReadsAs.recordAccountRead {tx S : TransactionState} (h : ReadsAs tx S)
    (address : Address) : ReadsAs (tx.recordAccountRead address) S :=
  (show ReadsAs (tx.recordAccountRead address) tx from
    ⟨sameOutside_recordAccountRead tx address, fun _ => rfl⟩).trans h

/-- A record of a storage read keeps a state that reads as `S`. -/
theorem ReadsAs.recordStorageRead {tx S : TransactionState} (h : ReadsAs tx S)
    (address : Address) (key : Bytes32) :
    ReadsAs (tx.recordStorageRead address key) S :=
  (show ReadsAs (tx.recordStorageRead address key) tx from
    ⟨sameOutside_recordStorageRead tx address key, fun _ => rfl⟩).trans h

/-- A rollback to a snapshot on the same block state reads as the snapshot. -/
theorem readsAs_restoreTxState {tx snapshot : TransactionState}
    -- A snapshot taken before a run of writes has the block state after them.
    (hblockState : tx.blockState = snapshot.blockState) :
    ReadsAs (tx.restoreTxState snapshot) snapshot :=
  ⟨sameOutside_restoreTxState hblockState, getCode_restoreTxState hblockState⟩

end EthLib.Execution.State.TransactionState
