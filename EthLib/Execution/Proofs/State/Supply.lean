module

public import EthLib.Base.Except
public import EthLib.Base.Proofs.List
public import EthLib.Execution.Proofs.State.Frame

/-!
# Proofs: the supply of ether in the state of a transaction

The supply of a state is the sum of the balances of all its accounts, in wei.

The theorems say how each write of the state changes the supply.

They also cover a rollback, the end of a transaction and a block.

For a move of ether, a new nonce and a new code, they also give the balance of each address.
-/

@[expose] public section

namespace EthLib.Execution.State

open EthLib.Base

/-! ## The balance of one account -/

/-- A debit takes its amount from the balance, which holds it. -/
theorem Account.toNat_balance_debit {address : Address} {amount : U256}
    {account account' : Account} (h : Account.debit address amount account = .ok account') :
    account'.balance.toNat + amount.toNat = account.balance.toNat := by
  unfold Account.debit at h
  split at h
  · cases h
  · rename_i hfunds
    cases h
    have hle : amount.toNat ≤ account.balance.toNat := by simpa [BitVec.lt_def] using hfunds
    simp only [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle)]
    omega

/-- A credit adds its amount to the balance. -/
theorem Account.toNat_balance_credit {address : Address} {amount : U256}
    {account account' : Account} (h : Account.credit address amount account = .ok account') :
    account'.balance.toNat = account.balance.toNat + amount.toNat := by
  unfold Account.credit at h
  split at h
  · rename_i hfit
    cases h
    simp only [BitVec.toNat_add, Nat.mod_eq_of_lt hfit]
  · cases h

namespace TransactionState

/-! ## The supply -/

/-- The addresses that may hold an account in a transaction state, each once.

They are those of the state before the block, and those that the block or the transaction wrote. -/
def addresses (tx : TransactionState) : List Address :=
  (tx.blockState.preState.accounts.keys ++ tx.blockState.accountWrites.keys ++
    tx.accountWrites.keys).eraseDups

/-- The balance of the account at an address, in wei, or 0 for an address with no account. -/
def balanceOf (tx : TransactionState) (address : Address) : Nat :=
  (tx.getAccount address).balance.toNat

/-- The supply of ether in a transaction state: the sum of the balances of its accounts, in wei. -/
def supply (tx : TransactionState) : Nat :=
  (tx.addresses.map tx.balanceOf).sum

/-- An address with a nonzero balance is among the addresses of the state. -/
theorem mem_addresses_of_balanceOf_ne_zero {tx : TransactionState} {address : Address}
    (h : tx.balanceOf address ≠ 0) : address ∈ tx.addresses := by
  unfold addresses
  rw [List.mem_eraseDups]
  simp only [List.mem_append, Std.ExtTreeMap.mem_keys]
  unfold balanceOf getAccount getAccountOptional at h
  split at h
  · rename_i hw
    exact .inr (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [hw]; rfl))
  · split at h
    · rename_i _ hw
      exact .inl (.inr (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [hw]; rfl)))
    · refine .inl (.inl (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr ?_))
      unfold State.getAccountOptional at h
      cases hp : tx.blockState.preState.accounts[address]? with
      | none => rw [hp] at h; exact absurd rfl h
      | some _ => rfl

/-- The supply is the sum of the balances over any list of distinct addresses.

The list must hold every address with a nonzero balance. -/
theorem supply_eq_sum {tx : TransactionState} {addresses : List Address} (d : addresses.Nodup)
    (cover : ∀ address, tx.balanceOf address ≠ 0 → address ∈ addresses) :
    tx.supply = (addresses.map tx.balanceOf).sum :=
  sum_map_eq_of_nodup (nodup_eraseDups _) d (fun _ => mem_addresses_of_balanceOf_ne_zero) cover

/-- Two states with the same balance at every address have the same supply. -/
theorem supply_eq_of_balanceOf {tx tx' : TransactionState}
    (h : ∀ address, tx'.balanceOf address = tx.balanceOf address) : tx'.supply = tx.supply := by
  unfold supply
  rw [funext h]
  exact sum_map_eq_of_nodup (nodup_eraseDups _) (nodup_eraseDups _)
    (fun _ hne => mem_addresses_of_balanceOf_ne_zero (by rwa [← h] at hne))
    (fun _ => mem_addresses_of_balanceOf_ne_zero)

/-- Two states with the same account at an address have the same balance there. -/
theorem balanceOf_eq_of_getAccountOptional {tx tx' : TransactionState} {address : Address}
    (h : tx'.getAccountOptional address = tx.getAccountOptional address) :
    tx'.balanceOf address = tx.balanceOf address := by
  unfold balanceOf getAccount
  rw [h]

/-- Two states with the same account at every address have the same supply. -/
theorem supply_eq_of_getAccountOptional {tx tx' : TransactionState}
    (h : ∀ address, tx'.getAccountOptional address = tx.getAccountOptional address) :
    tx'.supply = tx.supply :=
  supply_eq_of_balanceOf fun address => balanceOf_eq_of_getAccountOptional (h address)

/-- A state that reads as another at every address has the same supply. -/
theorem supply_eq_of_sameOutside {tx tx' : TransactionState} (h : SameOutside [] tx tx') :
    tx'.supply = tx.supply :=
  supply_eq_of_getAccountOptional fun address => (h address List.not_mem_nil).1

/-- A change of the balance at one address changes the supply by the same amount.

Every other balance must stay the same. -/
theorem supply_update {tx tx' : TransactionState} {address : Address}
    (h : ∀ other, other ≠ address → tx'.balanceOf other = tx.balanceOf other) :
    tx'.supply + tx.balanceOf address = tx.supply + tx'.balanceOf address := by
  let all := (address :: (tx.addresses ++ tx'.addresses)).eraseDups
  have d : all.Nodup := nodup_eraseDups _
  have mem : ∀ a, a ∈ tx.addresses ∨ a ∈ tx'.addresses ∨ a = address → a ∈ all := by
    intro a ha
    simp only [all, List.mem_eraseDups, List.mem_cons, List.mem_append]
    rcases ha with ha | ha | ha
    · exact .inr (.inl ha)
    · exact .inr (.inr ha)
    · exact .inl ha
  rw [supply_eq_sum d fun a ha => mem a (.inl (mem_addresses_of_balanceOf_ne_zero ha)),
    supply_eq_sum d fun a ha => mem a (.inr (.inl (mem_addresses_of_balanceOf_ne_zero ha)))]
  exact sum_map_add_eq_of_eq_off h d (mem address (.inr (.inr rfl)))

/-- The balances over a list of distinct addresses add up to at most the supply. -/
private theorem sum_balanceOf_le_supply (tx : TransactionState) {xs : List Address}
    (d : xs.Nodup) : (xs.map tx.balanceOf).sum ≤ tx.supply := by
  have d' : (xs ++ tx.addresses.filter fun x => decide (x ∉ xs)).Nodup := by
    refine List.nodup_append.mpr ⟨d, (nodup_eraseDups _).filter _, fun a ha b hb => ?_⟩
    rintro rfl
    simp only [List.mem_filter, decide_eq_true_eq] at hb
    exact hb.2 ha
  rw [supply_eq_sum d' fun a ha => ?_, List.map_append, List.sum_append]
  · exact Nat.le_add_right _ _
  · by_cases hmem : a ∈ xs
    · exact List.mem_append_left _ hmem
    · exact List.mem_append_right _
        (List.mem_filter.mpr ⟨mem_addresses_of_balanceOf_ne_zero ha, decide_eq_true hmem⟩)

/-- The balances of two distinct addresses add up to at most the supply. -/
theorem balanceOf_add_balanceOf_le_supply (tx : TransactionState) {address other : Address}
    (hne : address ≠ other) : tx.balanceOf address + tx.balanceOf other ≤ tx.supply := by
  have := sum_balanceOf_le_supply tx (xs := [address, other]) (by simpa using hne)
  simpa using this

/-- The balance of one address is at most the supply. -/
theorem balanceOf_le_supply (tx : TransactionState) (address : Address) :
    tx.balanceOf address ≤ tx.supply := by
  simpa using sum_balanceOf_le_supply tx (xs := [address]) (by simp)

/-- A move of ether never overflows a balance when the supply is below `2^256`.

Two distinct balances add up to at most the supply.

A move from an account to itself gives back the amount it takes. -/
theorem moveEther_ne_balanceOverflow {fork : Fork} {tx : TransactionState}
    (fits : tx.supply < 2 ^ 256) (sender recipient : Address) (amount : U256)
    (address : Address) :
    tx.moveEther fork sender recipient amount ≠ .error (.balanceOverflow address) := by
  intro h
  by_cases hne : sender = recipient
  · subst hne
    obtain ⟨-, he⟩ := moveEther_self_eq_error.mp h
    cases he
  · rcases (moveEther_eq_error hne).mp h with ⟨-, he⟩ | ⟨hfunds, hover, -⟩
    · cases he
    · have hle : amount.toNat ≤ (tx.getAccount sender).balance.toNat := by
        simpa [BitVec.lt_def] using hfunds
      have := balanceOf_add_balanceOf_le_supply tx hne
      unfold balanceOf at this
      omega

/-- A creation of ether never overflows a balance when the supply plus the amount fits.

That sum must be below `2^256`. -/
theorem createEther_ne_balanceOverflow {fork : Fork} {tx : TransactionState}
    {recipient : Address} {amount : U256} (fits : tx.supply + amount.toNat < 2 ^ 256)
    (address : Address) :
    tx.createEther fork recipient amount ≠ .error (.balanceOverflow address) := by
  intro h
  have h := modifyState_eq_error.mp h
  have := balanceOf_le_supply tx recipient
  unfold balanceOf at this
  unfold Account.credit at h
  split at h
  · cases h
  · omega

/-! ## The writes of one account -/

/-- A change of one account by `f` changes the supply by the change of its balance.

The change `f` succeeds on the account that the state reads. -/
theorem supply_modifyState {fork : Fork} {tx tx' : TransactionState} {address : Address}
    {f : Account → Except StateError Account} (h : tx.modifyState fork address f = .ok tx') :
    ∃ account, f (tx.getAccount address) = .ok account ∧
      tx'.supply + tx.balanceOf address = tx.supply + account.balance.toNat := by
  obtain ⟨account, hf, hself, hother⟩ := modifyState_eq_ok h
  refine ⟨account, hf, ?_⟩
  have := supply_update (tx := tx) (tx' := tx') (address := address)
    fun other hne => by unfold balanceOf; rw [hother other hne]
  unfold balanceOf at this
  rwa [hself] at this

/-- A change of one account that keeps its balance keeps the balance of every address. -/
theorem balanceOf_modifyState_of_balance_eq {fork : Fork} {tx tx' : TransactionState}
    {address : Address} {f : Account → Except StateError Account}
    -- The change keeps the balance of the account that it reads.
    (hf : ∀ account', f (tx.getAccount address) = .ok account' →
      account'.balance = (tx.getAccount address).balance)
    -- The change gives `tx'`.
    (h : tx.modifyState fork address f = .ok tx') (other : Address) :
    -- Any address holds the same balance before and after.
    tx'.balanceOf other = tx.balanceOf other := by
  obtain ⟨account, hfa, hself, hother⟩ := modifyState_eq_ok h
  unfold balanceOf
  by_cases hne : other = address
  · subst hne
    rw [hself, hf _ hfa]
  · rw [hother other hne]

/-- A change of one account that keeps its balance keeps the supply. -/
theorem supply_modifyState_of_balance_eq {fork : Fork} {tx tx' : TransactionState}
    {address : Address} {f : Account → Except StateError Account}
    (hf : ∀ account', f (tx.getAccount address) = .ok account' →
      account'.balance = (tx.getAccount address).balance)
    (h : tx.modifyState fork address f = .ok tx') : tx'.supply = tx.supply :=
  supply_eq_of_balanceOf (balanceOf_modifyState_of_balance_eq hf h)

/-- A move of ether takes its amount from the sender and gives it to the recipient.

A move from an account to itself does both, so its balance stays. -/
theorem balanceOf_moveEther {fork : Fork} {tx tx' : TransactionState} {sender recipient : Address}
    {amount : U256}
    -- The move gives `tx'`.
    (h : tx.moveEther fork sender recipient amount = .ok tx') (address : Address) :
    -- The balance after plus what left the address is the balance before plus what reached it.
    tx'.balanceOf address + (if sender = address then amount.toNat else 0) =
      tx.balanceOf address + if recipient = address then amount.toNat else 0 := by
  unfold moveEther at h
  obtain ⟨paid, hpaid, hcredited⟩ := Base.bind_ok_iff.mp h
  -- The debit takes the amount from the sender only.
  have taken : paid.balanceOf address + (if sender = address then amount.toNat else 0) =
      tx.balanceOf address := by
    obtain ⟨account, hf, hself, hother⟩ := modifyState_eq_ok hpaid
    have debited := Account.toNat_balance_debit hf
    unfold balanceOf
    split
    · subst sender
      rw [hself]
      exact debited
    · rw [hother address (Ne.symm ‹_›)]
      rfl
  -- The credit gives the amount to the recipient only.
  have given : tx'.balanceOf address =
      paid.balanceOf address + if recipient = address then amount.toNat else 0 := by
    obtain ⟨account, hf, hself, hother⟩ := modifyState_eq_ok hcredited
    have credited := Account.toNat_balance_credit hf
    unfold balanceOf
    split
    · subst recipient
      rw [hself]
      exact credited
    · rw [hother address (Ne.symm ‹_›)]
      rfl
  omega

/-- A move of ether keeps the supply. -/
theorem supply_moveEther {fork : Fork} {tx tx' : TransactionState} {sender recipient : Address}
    {amount : U256} (h : tx.moveEther fork sender recipient amount = .ok tx') :
    tx'.supply = tx.supply := by
  unfold moveEther at h
  obtain ⟨mid, h1, h2⟩ := Base.bind_ok_iff.mp h
  obtain ⟨debited, hd, hs1⟩ := supply_modifyState h1
  obtain ⟨credited, hc, hs2⟩ := supply_modifyState h2
  have := Account.toNat_balance_debit hd
  have := Account.toNat_balance_credit hc
  unfold balanceOf at hs1 hs2
  omega

/-- A creation of ether adds its amount to the supply. -/
theorem supply_createEther {fork : Fork} {tx tx' : TransactionState} {address : Address}
    {amount : U256} (h : tx.createEther fork address amount = .ok tx') :
    tx'.supply = tx.supply + amount.toNat := by
  obtain ⟨credited, hc, hs⟩ := supply_modifyState h
  have := Account.toNat_balance_credit hc
  unfold balanceOf at hs
  omega

/-- A new balance at one address changes the supply by the change of that balance. -/
theorem supply_setAccountBalance {fork : Fork} {tx tx' : TransactionState} {address : Address}
    {amount : U256} (h : tx.setAccountBalance fork address amount = .ok tx') :
    tx'.supply + tx.balanceOf address = tx.supply + amount.toNat := by
  obtain ⟨account, hf, hsum⟩ := supply_modifyState h
  cases hf
  exact hsum

/-- An increment of a nonce keeps the balance of every address. -/
theorem balanceOf_incrementNonce {fork : Fork} {tx tx' : TransactionState} {address : Address}
    -- The increment gives `tx'`.
    (h : tx.incrementNonce fork address = .ok tx') (other : Address) :
    -- Any address holds the same balance before and after.
    tx'.balanceOf other = tx.balanceOf other :=
  balanceOf_modifyState_of_balance_eq (fun _ hf => by cases hf; rfl) h other

/-- An increment of a nonce keeps the supply. -/
theorem supply_incrementNonce {fork : Fork} {tx tx' : TransactionState} {address : Address}
    (h : tx.incrementNonce fork address = .ok tx') : tx'.supply = tx.supply :=
  supply_eq_of_balanceOf (balanceOf_incrementNonce h)

/-- An adoption of code keeps the supply. -/
theorem supply_adoptCode (tx : TransactionState) (address : Address) (codeHash : Hash32) :
    (tx.adoptCode address codeHash).supply = tx.supply := by
  refine supply_eq_of_balanceOf fun other => ?_
  unfold balanceOf
  by_cases hne : other = address
  · subst hne
    unfold getAccount
    rw [getAccountOptional_adoptCode_self]
    cases tx.getAccountOptional other <;> rfl
  · unfold getAccount
    rw [getAccountOptional_adoptCode_of_ne tx codeHash hne]

/-- A pending code hash keeps the supply. -/
theorem supply_setPendingCode (tx : TransactionState) (address : Address) (codeHash : Hash32) :
    (tx.setPendingCode address codeHash).supply = tx.supply := rfl

/-- The write of every pending code hash keeps the supply. -/
theorem supply_writePendingCode (fork : Fork) (tx : TransactionState) :
    (tx.writePendingCode fork).supply = tx.supply :=
  writePendingCode_induction (P := fun t => t.supply = tx.supply) fork rfl
    (fun t address codeHash _ ht => (supply_adoptCode t address codeHash).trans ht)
    (fun _ ht => ht)

/-- A new code keeps the balance of every address. -/
theorem balanceOf_setCode {fork : Fork} {tx tx' : TransactionState} {address : Address}
    {code : ByteArray}
    -- The write of the code gives `tx'`.
    (h : tx.setCode fork address code = .ok tx') (other : Address) :
    -- Any address holds the same balance before and after.
    tx'.balanceOf other = tx.balanceOf other := by
  obtain ⟨hself, hother⟩ := getAccount_setCode h
  unfold balanceOf
  by_cases hne : other = address
  · subst hne
    rw [hself]
  · unfold getAccount
    rw [hother other hne]

/-- A new code keeps the supply. -/
theorem supply_setCode {fork : Fork} {tx tx' : TransactionState} {address : Address}
    {code : ByteArray} (h : tx.setCode fork address code = .ok tx') : tx'.supply = tx.supply :=
  supply_eq_of_balanceOf (balanceOf_setCode h)

/-- A write of storage keeps the supply. -/
theorem supply_setStorage {tx tx' : TransactionState} {address : Address} {key : Bytes32}
    {value : U256} (h : tx.setStorage address key value = .ok tx') : tx'.supply = tx.supply :=
  supply_eq_of_getAccountOptional fun _ => getAccountOptional_setStorage h

/-- A touch of an account keeps the supply. -/
@[simp] theorem supply_touchAccount (tx : TransactionState) (address : Address) :
    (tx.touchAccount address).supply = tx.supply := by
  refine supply_eq_of_balanceOf fun other => ?_
  unfold balanceOf
  by_cases hne : other = address
  · subst hne
    rw [getAccount_touchAccount_self]
  · rw [getAccount_touchAccount hne]

/-- A record of a read of an account keeps the supply. -/
@[simp] theorem supply_recordAccountRead (tx : TransactionState) (address : Address) :
    (tx.recordAccountRead address).supply = tx.supply := rfl

/-- Taking the reads of another state keeps the supply. -/
@[simp] theorem supply_withReadsOf (tx other : TransactionState) :
    (tx.withReadsOf other).supply = tx.supply := rfl

/-- A record of a created account keeps the supply. -/
@[simp] theorem supply_markAccountCreated (tx : TransactionState) (address : Address) :
    (tx.markAccountCreated address).supply = tx.supply := rfl

/-- A write of transient storage keeps the supply. -/
@[simp] theorem supply_setTransientStorage (tx : TransactionState) (address : Address)
    (key : Bytes32) (value : U256) :
    (tx.setTransientStorage address key value).supply = tx.supply := rfl

/-- A wipe of the storage of an address keeps the supply. -/
@[simp] theorem supply_destroyStorage (tx : TransactionState) (address : Address) :
    (tx.destroyStorage address).supply = tx.supply :=
  supply_eq_of_getAccountOptional (getAccountOptional_destroyStorage tx address)

/-- The deletion of an account removes its balance from the supply. -/
theorem supply_destroyAccount (tx : TransactionState) (address : Address) :
    (tx.destroyAccount address).supply + tx.balanceOf address = tx.supply := by
  have hu := supply_update (tx := tx) (tx' := tx.destroyAccount address) (address := address)
    fun other hne => by simp only [balanceOf, getAccount_destroyAccount, hne, ↓reduceIte]
  have hself : (tx.destroyAccount address).balanceOf address = 0 := by
    simp only [balanceOf, getAccount_destroyAccount, ↓reduceIte]
    rfl
  omega

/-- A wipe of the nonce, the code and the storage of an account keeps the supply. -/
theorem supply_clearAccountPreservingBalance {fork : Fork} {tx tx' : TransactionState}
    {address : Address} (h : tx.clearAccountPreservingBalance fork address = .ok tx') :
    tx'.supply = tx.supply := by
  unfold clearAccountPreservingBalance at h
  rw [supply_modifyState_of_balance_eq (fun _ hf => by cases hf; rfl) h, supply_destroyStorage]

/-- The deletion of the empty accounts among the touched ones keeps the supply. -/
@[simp] theorem supply_destroyTouchedEmptyAccounts (fork : Fork) (tx : TransactionState)
    (touched : List Address) :
    (tx.destroyTouchedEmptyAccounts fork touched).supply = tx.supply :=
  destroyTouchedEmptyAccounts_invariant (fun s => s.supply = tx.supply) rfl
    fun s hs a _ hempty => by
      have := supply_destroyAccount s a
      have hzero : s.balanceOf a = 0 := by
        unfold balanceOf
        rw [eq_empty_of_accountExistsAndIsEmpty hempty]
        rfl
      omega

/-! ## The rollback and the end of a transaction -/

/-- A rollback to a snapshot on the same block state gives back the supply of the snapshot. -/
theorem supply_restoreTxState {tx snapshot : TransactionState}
    (h : tx.blockState = snapshot.blockState) :
      (tx.restoreTxState snapshot).supply = snapshot.supply :=
  supply_eq_of_getAccountOptional (getAccountOptional_restoreTxState h)

/-- The end of a transaction moves its writes into its block and keeps the supply. -/
@[simp] theorem supply_incorporateTxIntoBlock (tx : TransactionState) :
    tx.incorporateTxIntoBlock.supply = tx.supply :=
  supply_eq_of_getAccountOptional (getAccountOptional_incorporateTxIntoBlock tx)

/-! ## Creations of ether in a row -/

/-- Creations of ether, one for each item in order, add the sum of their amounts to the supply. -/
theorem supply_foldlM_createEther {α : Type} {fork : Fork} (target : α → Address)
    (amount : α → U256) :
    ∀ (items : List α) {tx tx' : TransactionState},
      items.foldlM (fun tx x => tx.createEther fork (target x) (amount x)) tx = .ok tx' →
      tx'.supply = tx.supply + (items.map fun x => (amount x).toNat).sum
  | [], _, _, h => by
    cases h
    simp
  | _ :: rest, _, _, h => by
    obtain ⟨mid, hmid, h⟩ := Base.bind_ok_iff.mp h
    rw [supply_foldlM_createEther target amount rest h, supply_createEther hmid, List.map_cons,
      List.sum_cons, Nat.add_assoc]

end TransactionState

/-! ## The supply of a state -/

/-- The supply of ether in a state: the sum of the balances of its accounts, in wei. -/
def State.supply (state : State) : Nat :=
  (state.accounts.toList.map fun entry => entry.2.balance.toNat).sum

/-- The supply of a block state, read as a transaction, is the supply of the state after it. -/
theorem TransactionState.supply_ofBlock (block : BlockState) :
    (TransactionState.ofBlock block).supply = block.applyChanges.supply := by
  have read : ∀ address, (TransactionState.ofBlock block).balanceOf address =
      ((block.applyChanges.accounts[address]?).getD EMPTY_ACCOUNT).balance.toNat := by
    intro address
    unfold TransactionState.balanceOf TransactionState.getAccount
    rw [← BlockState.getAccountOptional_applyChanges]
    rfl
  rw [TransactionState.supply_eq_sum (Std.ExtTreeMap.nodup_keys (t := block.applyChanges.accounts))
    fun address hne => ?_]
  · unfold State.supply
    rw [← Std.ExtTreeMap.map_fst_toList_eq_keys, List.map_map]
    congr 1
    refine List.map_congr_left fun entry hmem => ?_
    rw [Function.comp_apply, read,
      (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some (k := entry.1) (v := entry.2)).mp hmem]
    rfl
  · rw [read] at hne
    rw [Std.ExtTreeMap.mem_keys, Std.ExtTreeMap.mem_iff_isSome_getElem?]
    cases h : block.applyChanges.accounts[address]? with
    | none =>
      rw [h] at hne
      exact absurd rfl hne
    | some _ => rfl

/-- The supply of a block with no write yet is the supply of the state before it. -/
theorem TransactionState.supply_ofPreState (pre : State) :
    (TransactionState.ofBlock ⟨pre, ∅, ∅, ∅, ∅⟩).supply = pre.supply := by
  rw [supply_ofBlock, BlockState.applyChanges_ofPreState]

end EthLib.Execution.State
