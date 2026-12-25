module

public import EthLib.Execution.Blocks.AccessListBuilder
public import EthLib.Execution.Proofs.Blocks.BlockAccessList
public import EthLib.Base.Proofs.U256
import EthLib.Base.Proofs.Address
import EthLib.Base.Proofs.List
import EthLib.Base.Proofs.ListChain

/-!
# Proofs: the builder of a block access list

Every list that the builder gives passes the order and uniqueness checks of EIP-7928.

So each account appears once, and no key of an account is both read and written.

A write that leaves a value as its position found it records no change at that position.

It keeps the changes of the other positions.

A write that changes a value records it at the current position.

It keeps every other account and key.
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open BlockAccessList

/-! ## Sorted lists -/

/-- A list sorted by a key, whose keys are distinct, has strictly ascending keys. -/
theorem pairwise_lt_mergeSort {α : Type} (key : α → Nat) {l : List α}
    (distinct : (l.map key).Nodup) :
    ((l.mergeSort fun a b => key a ≤ key b).map key).Pairwise (· < ·) := by
  have sorted := List.pairwise_mergeSort (le := fun a b => decide (key a ≤ key b))
    (fun _ _ _ h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) l
  have nodup : ((l.mergeSort fun a b => key a ≤ key b).map key).Nodup :=
    ((List.mergeSort_perm l _).map key).nodup_iff.mpr distinct
  rw [List.pairwise_map]
  rw [List.Nodup, List.pairwise_map] at nodup
  exact (sorted.and nodup).imp fun ⟨h1, h2⟩ => by
    simp only [decide_eq_true_eq] at h1
    omega

/-- The positions of a map of changes ascend strictly. -/
theorem pairwise_lt_positions {β γ : Type} (m : Std.ExtTreeMap BlockAccessIndex β)
    (f : BlockAccessIndex → β → γ)
    (position : γ → BlockAccessIndex) (hposition : ∀ i v, position (f i v) = i) :
    ((m.toList.map fun p => f p.1 p.2).map fun c => (position c).toNat).Pairwise (· < ·) := by
  rw [List.map_map, List.pairwise_map]
  refine Std.ExtTreeMap.ordered_keys_toList.imp fun {a b} h => ?_
  rw [Std.compare_eq_lt] at h
  simpa [hposition] using UInt32.lt_iff_toNat_lt.mp h

/-- Two keys of 32 bytes with one value as words are equal. -/
theorem fromBeBytes_toNat_injective :
    Function.Injective fun key : Bytes32 => (U256.fromBeBytes key).toNat :=
  fun _ _ h => U256.fromBeBytes_injective (BitVec.eq_of_toNat_eq h)

/-- The keys of a part of the entries of a map are distinct. -/
theorem nodup_keys_filter {β : Type} (m : Std.ExtTreeMap Bytes32 β) (p : Bytes32 × β → Bool) :
    ((m.toList.filter p).map fun e => (U256.fromBeBytes e.1).toNat).Nodup := by
  have keys : (m.toList.map Prod.fst).Nodup := by
    rw [Std.ExtTreeMap.map_fst_toList_eq_keys]
    exact Std.ExtTreeMap.nodup_keys
  have sub := nodup_map_of_injective fromBeBytes_toNat_injective
    (keys.sublist ((List.filter_sublist (p := p)).map Prod.fst))
  simpa [List.map_map, Function.comp_def] using sub

/-- The keys of a part of a set are distinct. -/
theorem nodup_toList_filter (s : Std.ExtTreeSet Bytes32) (p : Bytes32 → Bool) :
    ((s.toList.filter p).map fun key => (U256.fromBeBytes key).toNat).Nodup := by
  have keys : s.toList.Nodup := Std.ExtTreeSet.distinct_toList.imp Std.ReflCmp.ne_of_cmp_ne_eq
  have sub := nodup_map_of_injective fromBeBytes_toNat_injective
    (keys.sublist (List.filter_sublist (p := p)))
  simpa [List.map_map, Function.comp_def] using sub

/-! ## The order of each account -/

/-- The entry of every account record passes the checks of one account. -/
theorem checkAccount_toChanges (address : Address) (r : AccountRecord) :
    checkAccount (r.toChanges address) = .ok () := by
  simp only [checkAccount, bind_unit_ok_iff, ensure_ok_iff, forM_ok_iff]
  simp only [AccountRecord.toChanges]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine isChain_decide_of_pairwise
      (pairwise_lt_mergeSort (fun s : SlotChanges => s.slot.toNat) ?_)
    simpa [List.map_map, Function.comp_def] using
      nodup_keys_filter r.storageChanges fun x => !x.2.isEmpty
  · intro s hs
    obtain ⟨⟨key, values⟩, hmem, rfl⟩ := List.mem_map.mp (List.mem_mergeSort.mp hs)
    refine ⟨by simpa using (List.mem_filter.mp hmem).2, isChain_decide_of_pairwise ?_⟩
    simpa using pairwise_lt_positions values (fun i v => (⟨i, v⟩ : StorageChange))
      (·.blockAccessIndex) fun _ _ => rfl
  · refine isChain_decide_of_pairwise (pairwise_lt_mergeSort (fun k : U256 => k.toNat) ?_)
    simpa [List.map_map, Function.comp_def] using nodup_toList_filter r.storageReads _
  · intro read hread
    obtain ⟨key, hkey, rfl⟩ := List.mem_map.mp (List.mem_mergeSort.mp hread)
    have hempty := (List.mem_filter.mp hkey).2
    simp only [Bool.not_eq_true']
    refine Bool.eq_false_iff.mpr fun hc => ?_
    obtain ⟨s, hs, heq⟩ := List.mem_map.mp (List.mem_of_elem_eq_true hc)
    obtain ⟨⟨key', values⟩, hmem, rfl⟩ := List.mem_map.mp (List.mem_mergeSort.mp hs)
    obtain ⟨hmem, hne⟩ := List.mem_filter.mp hmem
    have := fromBeBytes_toNat_injective heq
    subst this
    rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some] at hmem
    simp [Std.ExtTreeMap.getD_eq_getD_getElem?, hmem] at hempty
    simp [hempty] at hne
  · exact isChain_decide_of_pairwise
      (pairwise_lt_positions _ (fun i v => (⟨i, v⟩ : BalanceChange)) (·.blockAccessIndex)
        fun _ _ => rfl)
  · exact isChain_decide_of_pairwise (pairwise_lt_positions _
      (fun i v => (⟨i, v⟩ : NonceChange)) (·.blockAccessIndex) fun _ _ => rfl)
  · exact isChain_decide_of_pairwise
      (pairwise_lt_positions _ (fun i v => (⟨i, v⟩ : CodeChange)) (·.blockAccessIndex)
        fun _ _ => rfl)

/-! ## The entries of the list -/

/-- An entry is in the built list exactly when it is that of a record. -/
theorem AccessListBuilder.mem_build_iff {b : AccessListBuilder} {entry : AccountChanges} :
    entry ∈ b.build ↔ ∃ (address : Address) (r : AccountRecord),
      b.accounts[address]? = some r ∧ r.toChanges address = entry := by
  simp only [build, List.mem_mergeSort, List.mem_map, Prod.exists,
    Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some]

/-- The entry of each record is in the list. -/
theorem AccessListBuilder.toChanges_mem_build {b : AccessListBuilder} {address : Address}
    {r : AccountRecord} (h : b.accounts[address]? = some r) : r.toChanges address ∈ b.build :=
  mem_build_iff.mpr ⟨address, r, h, rfl⟩

/-! ## The order of the accounts -/

/-- The accounts of every built list ascend by address. -/
theorem checkAddresses_build (b : AccessListBuilder) : checkAddresses b.build = .ok () := by
  rw [checkAddresses_eq_ok_iff]
  refine isChain_decide_of_pairwise ?_
  have := pairwise_lt_mergeSort (fun x : AccountChanges => x.address.toNat)
    (l := b.accounts.toList.map fun (address, r) => r.toChanges address) ?_
  · simpa [AccessListBuilder.build] using this
  have keys : (b.accounts.toList.map Prod.fst).Nodup := by
    rw [Std.ExtTreeMap.map_fst_toList_eq_keys]
    exact Std.ExtTreeMap.nodup_keys
  have := nodup_map_of_injective Address.toNat_injective keys
  rw [List.map_map] at this
  simpa [List.map_map, Function.comp_def, AccountRecord.toChanges] using this

/-- Every built list passes the order and uniqueness checks.

So only the size check can fail. -/
theorem check_build (fork : Fork) (b : AccessListBuilder) (gasLimit : Nat) :
    check fork b.build gasLimit =
      ensure (itemCount b.build ≤ itemLimit fork gasLimit)
        (.tooManyItems (itemCount b.build) (itemLimit fork gasLimit)) := by
  have accounts : b.build.forM checkAccount = .ok () := by
    apply forM_ok_iff.mpr
    intro a ha
    obtain ⟨⟨address, r⟩, -, rfl⟩ := List.mem_map.mp (List.mem_mergeSort.mp ha)
    exact checkAccount_toChanges address r
  rw [check, accounts, checkAddresses_build]
  rfl

/-- A built list passes exactly when its size fits the item limit of the fork. -/
theorem check_build_eq_ok_iff (fork : Fork) (b : AccessListBuilder) (gasLimit : Nat) :
    check fork b.build gasLimit = .ok () ↔ itemCount b.build ≤ itemLimit fork gasLimit := by
  rw [check_build, ensure_ok_iff]

/-- Every built list passes its checks at a gas limit that pays for each of its items. -/
theorem check_build_itemCount (fork : Fork) (b : AccessListBuilder) :
    check fork b.build (itemCount b.build * ITEM_COST) = .ok () :=
  (check_build_eq_ok_iff fork b _).mpr (by
    unfold itemLimit
    exact Nat.le_trans (Nat.le_of_eq (Nat.mul_div_cancel _ (by decide)).symm)
      (Nat.le_add_right _ _))

/-! ## Changes and writes that change nothing -/

namespace AccessListBuilder

/-- A field change at the current position sets or drops its value there, and keeps the others. -/
theorem setField_at {α : Type} (b : AccessListBuilder) (address : Address) (changed : Bool)
    -- The value, the field of a record that holds the changes, and the way to replace that field.
    (value : α) (field : AccountRecord → Std.ExtTreeMap BlockAccessIndex α)
    (update : AccountRecord → Std.ExtTreeMap BlockAccessIndex α → AccountRecord)
    -- The field of a record after a replacement holds the new changes.
    (hfield : ∀ r m, field (update r m) = m)
    -- The empty record has no change in the field.
    (hempty : field {} = ∅)
    -- A position of the block.
    (blockAccessIndex : BlockAccessIndex) :
    -- The change of the field at `blockAccessIndex` for the account, after the change, is as below.
    ((b.setField address changed value field update).accounts[address]?.bind
        fun r => (field r)[blockAccessIndex]?) =
      -- At the current position, it is the value when the field changed, and none when it did not.
      if blockAccessIndex = b.blockAccessIndex then (if changed then some value else none)
      -- At another position, it is the change that was there before.
      else b.accounts[address]?.bind fun r => (field r)[blockAccessIndex]? := by
  unfold setField modifyRecord modifyExistingRecord
  cases changed <;> cases h : b.accounts[address]? <;>
    simp [Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_erase,
      Std.ExtTreeMap.getD_eq_getD_getElem?, h, hfield, hempty,
      eq_comm (a := blockAccessIndex)]

/-- A field change keeps every value of another field. -/
theorem setField_other {α β : Type} (b : AccessListBuilder) (address other : Address)
    -- The field change: whether it changed, its new value, the field and its update.
    (changed : Bool) (value : α) (field : AccountRecord → Std.ExtTreeMap BlockAccessIndex α)
    (update : AccountRecord → Std.ExtTreeMap BlockAccessIndex α → AccountRecord)
    -- Another field `get`.
    (get : AccountRecord → Std.ExtTreeMap BlockAccessIndex β)
    -- The update keeps that field.
    (hget : ∀ r m, get (update r m) = get r)
    -- The empty record has no value of that field.
    (hempty : get {} = ∅)
    -- A position of the block.
    (blockAccessIndex : BlockAccessIndex) :
    -- The other field of each account at that position stays as it was.
    ((b.setField address changed value field update).accounts[other]?.bind
        fun r => (get r)[blockAccessIndex]?) =
      b.accounts[other]?.bind fun r => (get r)[blockAccessIndex]? := by
  unfold setField modifyRecord modifyExistingRecord
  cases changed <;> cases h : b.accounts[address]? <;> cases h' : b.accounts[other]? <;>
    simp [Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_modify,
      Std.ExtTreeMap.getD_eq_getD_getElem?, h, h', hget, hempty] <;>
    first | (rintro rfl; simp_all) | (split <;> simp_all)

/-- A change of a record that keeps a field keeps each value of that field.

The empty record must have no value of that field, for an account that is new. -/
theorem modifyRecord_at_of_get {β : Type} (b : AccessListBuilder) (address other : Address)
    (f : AccountRecord → AccountRecord) (get : AccountRecord → Std.ExtTreeMap BlockAccessIndex β)
    (hget : ∀ r, get (f r) = get r) (hempty : get {} = ∅) (blockAccessIndex : BlockAccessIndex) :
    ((b.modifyRecord address f).accounts[other]?.bind fun r => (get r)[blockAccessIndex]?) =
      b.accounts[other]?.bind fun r => (get r)[blockAccessIndex]? := by
  unfold modifyRecord
  cases h : b.accounts[address]? <;> cases h' : b.accounts[other]? <;>
    simp [Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getD_eq_getD_getElem?, h, h', hempty,
      hget] <;>
    first | (rintro rfl; simp_all) | (split <;> simp_all)

/-- Bringing an account into the list keeps every value of its fields. -/
theorem modifyRecord_id_at {β : Type} (b : AccessListBuilder) (address other : Address)
    (get : AccountRecord → Std.ExtTreeMap BlockAccessIndex β) (hempty : get {} = ∅)
      (blockAccessIndex : BlockAccessIndex) :
    ((b.modifyRecord address id).accounts[other]?.bind fun r => (get r)[blockAccessIndex]?) =
      b.accounts[other]?.bind fun r => (get r)[blockAccessIndex]? :=
  modifyRecord_at_of_get b address other id get (fun _ => rfl) hempty blockAccessIndex

/-- A change of the record of an account keeps the record of every other account. -/
theorem modifyRecord_ne (b : AccessListBuilder) {address other : Address}
    (f : AccountRecord → AccountRecord) (hne : address ≠ other) :
    (b.modifyRecord address f).accounts[other]? = b.accounts[other]? := by
  simp [modifyRecord, Std.ExtTreeMap.getElem?_insert, hne]

/-- A field change keeps the record of every other account. -/
theorem setField_ne {α : Type} (b : AccessListBuilder) {address other : Address}
    (changed : Bool) (value : α) (field : AccountRecord → Std.ExtTreeMap BlockAccessIndex α)
    (update : AccountRecord → Std.ExtTreeMap BlockAccessIndex α → AccountRecord)
      (hne : address ≠ other) :
    (b.setField address changed value field update).accounts[other]? = b.accounts[other]? := by
  unfold setField
  split
  · exact modifyRecord_ne _ _ hne
  · simp [modifyExistingRecord, Std.ExtTreeMap.getElem?_modify, hne]

/-- A field change keeps the position and its start state. -/
theorem setField_position {α : Type} (b : AccessListBuilder) (address : Address)
    (changed : Bool) (value : α) (field : AccountRecord → Std.ExtTreeMap BlockAccessIndex α)
    (update : AccountRecord → Std.ExtTreeMap BlockAccessIndex α → AccountRecord) :
    (b.setField address changed value field update).blockAccessIndex = b.blockAccessIndex ∧
      (b.setField address changed value field update).positionStartState =
        b.positionStartState := by
  unfold setField
  split <;> exact ⟨rfl, rfl⟩

/-- An account write brings the account into the list, even when no field changed. -/
theorem mem_recordAccountWrite {b b' : AccessListBuilder} {tx : State.TransactionState}
    {address : Address} {written : Option State.Account}
    (h : b.recordAccountWrite tx address written = .ok b') : address ∈ b'.accounts := by
  have keep : ∀ (c : AccessListBuilder) (changed : Bool) {α : Type} (value : α) field update,
      address ∈ c.accounts →
        address ∈ (c.setField address changed value field update).accounts := by
    intro c changed α value field update hc
    unfold setField modifyRecord modifyExistingRecord
    split <;> simp_all [Std.ExtTreeMap.mem_modify]
  unfold recordAccountWrite at h
  dsimp only at h
  split at h
  all_goals
    obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    cases h
    exact keep _ _ _ _ _ (keep _ _ _ _ _ (keep _ _ _ _ _ (by
      simp [modifyRecord])))

/-- An account write records its balance at the current position when the balance changed. -/
theorem recordAccountWrite_balance_at {b b' : AccessListBuilder} {tx : State.TransactionState}
    -- The address, and the account written there, or none for a deleted account.
    {address : Address} {written : Option State.Account}
    -- The builder records the write and gives the builder `b'`.
    (h : b.recordAccountWrite tx address written = .ok b')
    -- A position of the block.
    (blockAccessIndex : BlockAccessIndex) :
    -- The balance change of the account at `blockAccessIndex`, in `b'`, is as below.
    (b'.accounts[address]?.bind fun r => r.balanceChanges[blockAccessIndex]?) =
      -- The balance `before` is that of the account when the current position began.
      let before := (b.positionStartAccount address).balance
      -- The balance `after` is the written one, that of the empty account for a deleted account.
      let after := (written.getD State.EMPTY_ACCOUNT).balance
      -- At the current position, EIP-7928 records `after` if it differs from `before`, else none.
      if blockAccessIndex = b.blockAccessIndex then (if before ≠ after then some after else none)
      -- At another position, it is the change that was there before.
      else b.accounts[address]?.bind fun r => r.balanceChanges[blockAccessIndex]? := by
  unfold recordAccountWrite at h
  dsimp only at h
  split at h
  all_goals
    obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    cases h
    rw [setField_other (get := fun r => r.balanceChanges) (hget := by intros; rfl) (hempty := rfl),
      setField_other (get := fun r => r.balanceChanges) (hget := by intros; rfl) (hempty := rfl),
      setField_at (hfield := by intros; rfl) (hempty := rfl),
      modifyRecord_id_at (get := fun r => r.balanceChanges) (hempty := rfl)]
    simp only [decide_eq_true_eq]
    rfl

/-- An account write keeps the position and its start state. -/
theorem recordAccountWrite_position {b b' : AccessListBuilder} {tx : State.TransactionState}
    {address : Address} {written : Option State.Account}
    (h : b.recordAccountWrite tx address written = .ok b') :
    b'.blockAccessIndex = b.blockAccessIndex ∧ b'.positionStartState = b.positionStartState := by
  unfold recordAccountWrite at h
  dsimp only at h
  split at h
  all_goals
    obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    cases h
    refine ⟨(setField_position _ _ _ _ _ _).1.trans ?_, (setField_position _ _ _ _ _ _).2.trans ?_⟩
    · exact ((setField_position _ _ _ _ _ _).1.trans (setField_position _ _ _ _ _ _).1)
    · exact ((setField_position _ _ _ _ _ _).2.trans (setField_position _ _ _ _ _ _).2)

/-- An account write keeps the record of every other account. -/
theorem recordAccountWrite_ne {b b' : AccessListBuilder} {tx : State.TransactionState}
    {address other : Address} {written : Option State.Account}
    (h : b.recordAccountWrite tx address written = .ok b') (hne : address ≠ other) :
    b'.accounts[other]? = b.accounts[other]? := by
  unfold recordAccountWrite at h
  dsimp only at h
  split at h
  all_goals
    obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    cases h
    rw [setField_ne _ _ _ _ _ hne, setField_ne _ _ _ _ _ hne, setField_ne _ _ _ _ _ hne,
      modifyRecord_ne _ _ hne]

/-- An account write keeps the changes of every storage key. -/
theorem recordAccountWrite_slot {b b' : AccessListBuilder} {tx : State.TransactionState}
    {address : Address} {written : Option State.Account}
    (h : b.recordAccountWrite tx address written = .ok b') (other : Address) (key : Bytes32)
    (blockAccessIndex : BlockAccessIndex) :
    (b'.accounts[other]?.bind fun r => (r.storageChanges.getD key ∅)[blockAccessIndex]?) =
      b.accounts[other]?.bind fun r => (r.storageChanges.getD key ∅)[blockAccessIndex]? := by
  unfold recordAccountWrite at h
  dsimp only at h
  split at h
  all_goals
    obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    cases h
    rw [setField_other (get := fun r => r.storageChanges.getD key ∅) (hget := by intros; rfl)
        (hempty := rfl),
      setField_other (get := fun r => r.storageChanges.getD key ∅) (hget := by intros; rfl)
        (hempty := rfl),
      setField_other (get := fun r => r.storageChanges.getD key ∅) (hget := by intros; rfl)
        (hempty := rfl),
      modifyRecord_id_at (get := fun r => r.storageChanges.getD key ∅) (hempty := rfl)]

/-- An account write records its nonce at the current position when the nonce changed. -/
theorem recordAccountWrite_nonce_at {b b' : AccessListBuilder} {tx : State.TransactionState}
    -- The address, and the account written there, or none for a deleted account.
    {address : Address} {written : Option State.Account}
    -- The builder records the write and gives the builder `b'`.
    (h : b.recordAccountWrite tx address written = .ok b')
    -- A position of the block.
    (blockAccessIndex : BlockAccessIndex) :
    -- The nonce change of the account at `blockAccessIndex`, in `b'`, is as below.
    (b'.accounts[address]?.bind fun r => r.nonceChanges[blockAccessIndex]?) =
      -- The nonce `before` is that of the account when the current position began.
      let before := (b.positionStartAccount address).nonce
      -- The nonce `after` is the written one, that of the empty account for a deleted account.
      let after := (written.getD State.EMPTY_ACCOUNT).nonce
      -- At the current position, it is `after` if that differs from `before`, and none otherwise.
      if blockAccessIndex = b.blockAccessIndex then (if before ≠ after then some after else none)
      -- At another position, it is the change that was there before.
      else b.accounts[address]?.bind fun r => r.nonceChanges[blockAccessIndex]? := by
  unfold recordAccountWrite at h
  dsimp only at h
  split at h
  all_goals
    obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    cases h
    rw [setField_other (get := fun r => r.nonceChanges) (hget := by intros; rfl) (hempty := rfl),
      setField_at (hfield := by intros; rfl) (hempty := rfl),
      setField_other (get := fun r => r.nonceChanges) (hget := by intros; rfl) (hempty := rfl),
      modifyRecord_id_at (get := fun r => r.nonceChanges) (hempty := rfl),
      (setField_position _ _ _ _ _ _).1]
    simp only [decide_eq_true_eq]
    rfl

/-- An account write records its code at the current position when the code hash changed. -/
theorem recordAccountWrite_code_at {b b' : AccessListBuilder} {tx : State.TransactionState}
    -- The address, and the account written there, or none for a deleted account.
    {address : Address} {written : Option State.Account}
    -- The builder records the write and gives the builder `b'`.
    (h : b.recordAccountWrite tx address written = .ok b')
    -- A position of the block.
    (blockAccessIndex : BlockAccessIndex) :
    -- The code change of the account at `blockAccessIndex`, in `b'`, is as below.
    (b'.accounts[address]?.bind fun r => r.codeChanges[blockAccessIndex]?) =
      -- At the current position, the change depends on the written code hash.
      if blockAccessIndex = b.blockAccessIndex then
        -- A change appears only if that hash differs from the one the position found.
        (if (b.positionStartAccount address).codeHash ≠
          (written.getD State.EMPTY_ACCOUNT).codeHash then
          -- It is the code under the written hash in `tx`, if found, and none when the hash stays.
          (tx.getCode (written.getD State.EMPTY_ACCOUNT).codeHash).toOption else none)
      -- At another position, it is the change that was there before.
      else b.accounts[address]?.bind fun r => r.codeChanges[blockAccessIndex]? := by
  unfold recordAccountWrite at h
  dsimp only at h
  split at h
  all_goals
    obtain ⟨code, hcode, h⟩ := Base.bind_ok_iff.mp h
    cases h
    rw [setField_at (hfield := by intros; rfl) (hempty := rfl),
      setField_other (get := fun r => r.codeChanges) (hget := by intros; rfl) (hempty := rfl),
      setField_other (get := fun r => r.codeChanges) (hget := by intros; rfl) (hempty := rfl),
      modifyRecord_id_at (get := fun r => r.codeChanges) (hempty := rfl),
      (setField_position _ _ _ _ _ _).1, (setField_position _ _ _ _ _ _).1]
    rename_i hc
    simp only [show (b.modifyRecord address id).blockAccessIndex = b.blockAccessIndex from rfl,
      show (b.modifyRecord address id).positionStartAccount address = b.positionStartAccount
        address from rfl] at hc ⊢
    simp [hc, hcode, Except.toOption]

/-- An account write whose code hash changed found the new code. -/
theorem recordAccountWrite_getCode {b b' : AccessListBuilder} {tx : State.TransactionState}
    {address : Address} {written : Option State.Account}
    (h : b.recordAccountWrite tx address written = .ok b')
    (hne : (b.positionStartAccount address).codeHash ≠
      (written.getD State.EMPTY_ACCOUNT).codeHash) :
    ∃ code, tx.getCode (written.getD State.EMPTY_ACCOUNT).codeHash = .ok code := by
  unfold recordAccountWrite at h
  dsimp only at h
  split at h
  · obtain ⟨code, hcode, -⟩ := Base.bind_ok_iff.mp h
    exact ⟨code, hcode⟩
  · exact absurd hne ‹_›

/-- Dropping the value of a slot at a position drops only that value. -/
theorem dropSlotChange_at (changes : Std.ExtTreeMap Bytes32 (Std.ExtTreeMap BlockAccessIndex U256))
    (key : Bytes32) (blockAccessIndex other : BlockAccessIndex) :
    ((dropSlotChange changes key blockAccessIndex)[key]?.bind (·[other]?)) =
      if other = blockAccessIndex then none else (changes[key]?.bind (·[other]?)) := by
  unfold dropSlotChange
  cases h : changes[key]? with
  | none => simp [h]
  | some values =>
    simp only
    split
    · rename_i hempty
      have := congrArg (·[other]?) (Std.ExtTreeMap.isEmpty_iff.mp hempty)
      simp only [Std.ExtTreeMap.getElem?_erase, Std.compare_eq_iff_eq] at this
      simp only [Std.ExtTreeMap.getElem?_erase, Std.compare_eq_iff_eq, Option.bind_some]
      split <;> simp_all [eq_comm (a := other)]
    · simp [Std.ExtTreeMap.getElem?_erase, eq_comm (a := other)]

/-- Dropping the value of a slot at a position keeps the values of every other slot. -/
theorem dropSlotChange_getD_of_ne (changes : Std.ExtTreeMap Bytes32
    (Std.ExtTreeMap BlockAccessIndex U256))
    {key other : Bytes32} (blockAccessIndex : BlockAccessIndex) (hne : key ≠ other) :
    (dropSlotChange changes key blockAccessIndex).getD other ∅ = changes.getD other ∅ := by
  unfold dropSlotChange
  split
  · rfl
  · dsimp only
    split <;> simp [Std.ExtTreeMap.getD_erase, Std.ExtTreeMap.getD_insert, hne]

/-- A storage write records its value at the current position when it changes the slot.

A write that leaves the slot as the position found it records nothing there.

Either way, the values of the other positions stay. -/
theorem recordStorageWrite_at (b : AccessListBuilder) (address : Address) (key : Bytes32)
    -- The written value, and a position of the block.
    (value : U256) (blockAccessIndex : BlockAccessIndex) :
    -- The change of the slot at that position, after the write, is as below.
    (((b.recordStorageWrite address key value).accounts[address]?.bind
        fun r => r.storageChanges[key]?).bind (·[blockAccessIndex]?)) =
      -- At the current position, the value if it differs from the one the position found.
      if blockAccessIndex = b.blockAccessIndex then
        (if b.positionStartStorage address key ≠ value then some value else none)
      -- At another position, the change that was there before.
      else ((b.accounts[address]?.bind
        fun r => r.storageChanges[key]?).bind (·[blockAccessIndex]?)) := by
  unfold recordStorageWrite modifyRecord
  split
  · rename_i hne
    cases h : b.accounts[address]? with
    | none =>
      simp [Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getD_eq_getD_getElem?, h,
        eq_comm (a := blockAccessIndex)]
    | some r =>
      simp only [Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getD_eq_getD_getElem?, h,
        Std.compare_eq_iff_eq, ↓reduceIte, Option.getD_some, Option.bind_some,
        eq_comm (a := blockAccessIndex)]
      split
      · rfl
      · cases r.storageChanges[key]? <;> simp
  · rename_i heq
    cases h : b.accounts[address]? with
    | none =>
      simp [Std.ExtTreeMap.getD_eq_getD_getElem?, h,
        dropSlotChange]
    | some r =>
      have := dropSlotChange_at r.storageChanges key b.blockAccessIndex blockAccessIndex
      simp only [Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getD_eq_getD_getElem?, h,
        Std.compare_eq_iff_eq, ↓reduceIte, Option.getD_some, Option.bind_some] at this ⊢
      exact this

/-- A storage write keeps the position and its start state. -/
theorem recordStorageWrite_position (b : AccessListBuilder) (address : Address)
    (key : Bytes32) (value : U256) :
    (b.recordStorageWrite address key value).blockAccessIndex = b.blockAccessIndex ∧
      (b.recordStorageWrite address key value).positionStartState = b.positionStartState := by
  unfold recordStorageWrite
  split <;> exact ⟨rfl, rfl⟩

/-- A storage write keeps each field outside the storage. -/
theorem recordStorageWrite_keep {β : Type} (b : AccessListBuilder)
    -- The written address, another address, the key and the value.
    (address other : Address) (key : Bytes32) (value : U256)
    -- A field `get`.
    (get : AccountRecord → Std.ExtTreeMap BlockAccessIndex β)
    -- The field lies outside the storage.
    (hget : ∀ r s c, get { r with storageChanges := s, storageReads := c } = get r)
    -- The empty record has no value of that field.
    (hempty : get {} = ∅)
    -- A position of the block.
    (blockAccessIndex : BlockAccessIndex) :
    -- The field of each account at that position stays as it was.
    ((b.recordStorageWrite address key value).accounts[other]?.bind
      fun r => (get r)[blockAccessIndex]?) =
      b.accounts[other]?.bind fun r => (get r)[blockAccessIndex]? := by
  unfold recordStorageWrite
  split
  · exact modifyRecord_at_of_get _ _ _ _ _ (fun r => hget r _ r.storageReads) hempty _
  · exact modifyRecord_at_of_get _ _ _ _ _ (fun r => hget r _ _) hempty _

/-- The changes of a key, read through the map of keys or through its default, agree. -/
theorem bind_storageChanges_getD (x : Option AccountRecord) (key : Bytes32) (j : BlockAccessIndex) :
    ((x.bind fun r => r.storageChanges[key]?).bind (·[j]?)) =
      x.bind fun r => (r.storageChanges.getD key ∅)[j]? := by
  cases x with
  | none => rfl
  | some r => cases h : r.storageChanges[key]? <;> simp [Std.ExtTreeMap.getD_eq_getD_getElem?, h]

/-- A storage write records its value at its key and position, when the start differs.

It keeps every other change. -/
theorem recordStorageWrite_slot (b : AccessListBuilder) (address : Address)
    (key : Bytes32) (value : U256) (other : Address) (k : Bytes32) (j : BlockAccessIndex) :
    ((b.recordStorageWrite address key value).accounts[other]?.bind
        fun r => (r.storageChanges.getD k ∅)[j]?) =
      if other = address ∧ k = key ∧ j = b.blockAccessIndex then
        (if b.positionStartStorage address key ≠ value then some value else none)
      else b.accounts[other]?.bind fun r => (r.storageChanges.getD k ∅)[j]? := by
  by_cases ha : other = address
  · subst ha
    by_cases hk : k = key
    · subst hk
      rw [← bind_storageChanges_getD, ← bind_storageChanges_getD, recordStorageWrite_at]
      simp
    · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hk h.2.1)]
      unfold recordStorageWrite
      split
      · exact modifyRecord_at_of_get _ _ _ _ (fun r => r.storageChanges.getD k ∅)
          (fun r => by simp [Std.ExtTreeMap.getD_insert, Ne.symm hk]) (by simp) _
      · exact modifyRecord_at_of_get _ _ _ _ (fun r => r.storageChanges.getD k ∅)
          (fun r => dropSlotChange_getD_of_ne _ _ (Ne.symm hk)) (by simp) _
  · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => ha h.1)]
    unfold recordStorageWrite
    split <;> rw [modifyRecord_ne _ _ (Ne.symm ha)]

/-- A storage write that leaves the slot as the position found it records the key as read.

The account then joins the list, as EIP-7928 counts such a write as a read. -/
theorem mem_storageReads_recordStorageWrite {b : AccessListBuilder} {address : Address}
    {key : Bytes32} {value : U256} (h : b.positionStartStorage address key = value) :
    ∃ r, (b.recordStorageWrite address key value).accounts[address]? = some r ∧
      key ∈ r.storageReads := by
  unfold recordStorageWrite modifyRecord
  simp only [h, ne_eq, not_true_eq_false, ↓reduceIte, Std.ExtTreeMap.getElem?_insert_self,
    Option.some.injEq, exists_eq_left']
  exact Std.ExtTreeSet.mem_insert_self

end AccessListBuilder

end EthLib.Execution.Blocks
