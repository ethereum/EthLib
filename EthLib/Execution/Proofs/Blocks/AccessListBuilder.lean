module

public import EthLib.Execution.Blocks.AccessListBuilder
public import EthLib.Execution.Proofs.Blocks.BlockAccessList
public import EthLib.Base.Proofs.U256
import EthLib.Base.Proofs.List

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
theorem pairwise_lt_positions {β γ : Type} (m : Std.ExtTreeMap UInt32 β) (f : UInt32 → β → γ)
    (position : γ → UInt32) (hposition : ∀ i v, position (f i v) = i) :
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

/-- The positions of a map of changes are distinct. -/
theorem nodup_positions {β : Type} (m : Std.ExtTreeMap UInt32 β) :
    (m.toList.map fun p => p.1.toNat).Nodup := by
  have keys : (m.toList.map Prod.fst).Nodup := by
    rw [Std.ExtTreeMap.map_fst_toList_eq_keys]
    exact Std.ExtTreeMap.nodup_keys
  have := nodup_map_of_injective (f := UInt32.toNat) (fun _ _ h => UInt32.toNat_inj.mp h) keys
  rw [List.map_map] at this
  exact this

/-! ## The order of each account -/

/-- No position of a record holds both a code and an adopted code hash. -/
def AccountRecord.CodesApart (r : AccountRecord) : Prop :=
  ∀ index, index ∈ r.codeChanges → index ∉ r.adoptedCodeChanges

/-- No position of any record of a builder holds both a code and an adopted code hash.

The builder keeps it, since an account write sets one of the two and drops the other. -/
def AccessListBuilder.CodesApart (b : AccessListBuilder) : Prop :=
  ∀ (address : Address) (index : UInt32),
    (b.accounts[address]?.bind fun r : AccountRecord => r.codeChanges[index]?).isSome →
    (b.accounts[address]?.bind fun r : AccountRecord => r.adoptedCodeChanges[index]?) = none

/-- Each record of a builder whose codes are apart has its codes apart. -/
theorem AccessListBuilder.CodesApart.get {b : AccessListBuilder} (apart : b.CodesApart)
    {address : Address} {r : AccountRecord} (h : b.accounts[address]? = some r) :
    r.CodesApart := by
  intro index hc ha
  have := apart address index (by
    rw [h]
    exact Std.ExtTreeMap.mem_iff_isSome_getElem?.mp hc)
  rw [h] at this
  exact absurd this (Option.isSome_iff_ne_none.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp ha))

/-- The entry of an account record passes the checks of one account.

No position of the record may hold both a code and an adopted code hash. -/
theorem checkAccount_toChanges (address : Address) (r : AccountRecord) (apart : r.CodesApart) :
    checkAccount (r.toChanges address) = .ok () := by
  simp only [checkAccount, bind_unit_ok_iff, ensure_ok_iff, forM_ok_iff]
  simp only [AccountRecord.toChanges]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ascending_of_pairwise (pairwise_lt_mergeSort (fun s : SlotChanges => s.slot.toNat) ?_)
    simpa [List.map_map, Function.comp_def] using
      nodup_keys_filter r.storageChanges fun x => !x.2.isEmpty
  · intro s hs
    obtain ⟨⟨key, values⟩, hmem, rfl⟩ := List.mem_map.mp (List.mem_mergeSort.mp hs)
    refine ⟨by simpa using (List.mem_filter.mp hmem).2, ascending_of_pairwise ?_⟩
    simpa using pairwise_lt_positions values (fun i v => (⟨i, v⟩ : StorageChange)) (·.index)
      fun _ _ => rfl
  · refine ascending_of_pairwise (pairwise_lt_mergeSort (fun k : U256 => k.toNat) ?_)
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
  · exact ascending_of_pairwise
      (pairwise_lt_positions _ (fun i v => (⟨i, v⟩ : BalanceChange)) (·.index) fun _ _ => rfl)
  · exact ascending_of_pairwise (pairwise_lt_positions _
      (fun i v => (⟨i, UInt64.ofNat v⟩ : NonceChange)) (·.index) fun _ _ => rfl)
  · -- The codes and the adopted code hashes sit at distinct positions.
    have hle : (fun c d : CodeChange => decide (c.index ≤ d.index)) =
        fun c d => decide (c.index.toNat ≤ d.index.toNat) := by
      funext c d
      simp [UInt32.le_iff_toNat_le]
    rw [hle]
    refine ascending_of_pairwise (pairwise_lt_mergeSort (fun c : CodeChange => c.index.toNat) ?_)
    simp only [List.map_append, List.map_map, Function.comp_def]
    refine List.nodup_append.mpr ⟨nodup_positions r.codeChanges,
      nodup_positions r.adoptedCodeChanges, ?_⟩
    simp only [List.mem_map, Prod.exists]
    rintro _ ⟨i, c, hi, rfl⟩ _ ⟨j, h, hj, rfl⟩ heq
    have hij : i = j := UInt32.toNat_inj.mp heq
    subst hij
    exact apart i
      (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr
        (by rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hi]; rfl))
      (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr
        (by rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hj]; rfl))

/-! ## The order of the accounts -/

/-- The accounts of every built list ascend by address. -/
theorem checkAddresses_build (b : AccessListBuilder) : checkAddresses b.build = .ok () := by
  rw [checkAddresses_eq_ok_iff]
  refine ascending_of_pairwise ?_
  have := pairwise_lt_mergeSort (fun x : AccountChanges => addressKey x.address)
    (l := b.accounts.toList.map fun (address, r) => r.toChanges address) ?_
  · simpa [AccessListBuilder.build] using this
  have keys : (b.accounts.toList.map Prod.fst).Nodup := by
    rw [Std.ExtTreeMap.map_fst_toList_eq_keys]
    exact Std.ExtTreeMap.nodup_keys
  have := nodup_map_of_injective addressKey_injective keys
  rw [List.map_map] at this
  simpa [List.map_map, Function.comp_def, AccountRecord.toChanges] using this

/-- Every built list passes the order and uniqueness checks.

So it passes all the checks of a list alone exactly when its size fits the gas limit. -/
theorem check_build (b : AccessListBuilder) (apart : b.CodesApart) (gasLimit : Nat) :
    check b.build gasLimit = .ok () ↔ itemCount b.build ≤ gasLimit / ITEM_COST := by
  rw [check_eq_ok_iff, ← checkAddresses_eq_ok_iff]
  refine ⟨fun h => h.2.2, fun h => ⟨fun a ha => ?_, checkAddresses_build b, h⟩⟩
  obtain ⟨⟨address, r⟩, hmem, rfl⟩ := List.mem_map.mp (List.mem_mergeSort.mp ha)
  exact checkAccount_toChanges address r
    (apart.get (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hmem))

/-! ## Changes and writes that change nothing -/

namespace AccessListBuilder

/-- A field change at the current position sets or drops its value there, and keeps the others.

It sets the value when the field changed, and drops it when it did not. -/
theorem setField_at {α : Type} (b : AccessListBuilder) (address : Address) (changed : Bool)
    (value : α) (field : AccountRecord → Std.ExtTreeMap UInt32 α)
    (update : AccountRecord → Std.ExtTreeMap UInt32 α → AccountRecord)
    (hfield : ∀ r m, field (update r m) = m) (hempty : field {} = ∅) (index : UInt32) :
    ((b.setField address changed value field update).accounts[address]?.bind
        fun r => (field r)[index]?) =
      if index = b.index then (if changed then some value else none)
      else b.accounts[address]?.bind fun r => (field r)[index]? := by
  unfold setField record amend
  cases changed <;> cases h : b.accounts[address]? <;>
    simp [Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_erase,
      Std.ExtTreeMap.getD_eq_getD_getElem?, h, hfield, hempty,
      eq_comm (a := index)] <;> split <;> simp_all

/-- A field change keeps every value of another field. -/
theorem setField_other {α β : Type} (b : AccessListBuilder) (address other : Address)
    (changed : Bool) (value : α) (field : AccountRecord → Std.ExtTreeMap UInt32 α)
    (update : AccountRecord → Std.ExtTreeMap UInt32 α → AccountRecord)
    (get : AccountRecord → Std.ExtTreeMap UInt32 β) (hget : ∀ r m, get (update r m) = get r)
    (hempty : get {} = ∅) (index : UInt32) :
    ((b.setField address changed value field update).accounts[other]?.bind
        fun r => (get r)[index]?) = b.accounts[other]?.bind fun r => (get r)[index]? := by
  unfold setField record amend
  cases changed <;> cases h : b.accounts[address]? <;> cases h' : b.accounts[other]? <;>
    simp [Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_modify,
      Std.ExtTreeMap.getD_eq_getD_getElem?, h, h', hget, hempty] <;>
    first | (rintro rfl; simp_all) | (split <;> simp_all)

/-- A change of a record that keeps a field keeps each value of that field.

The empty record must have no value of that field, for an account that is new. -/
theorem record_at_of_get {β : Type} (b : AccessListBuilder) (address other : Address)
    (f : AccountRecord → AccountRecord) (get : AccountRecord → Std.ExtTreeMap UInt32 β)
    (hget : ∀ r, get (f r) = get r) (hempty : get {} = ∅) (index : UInt32) :
    ((b.record address f).accounts[other]?.bind fun r => (get r)[index]?) =
      b.accounts[other]?.bind fun r => (get r)[index]? := by
  unfold record
  cases h : b.accounts[address]? <;> cases h' : b.accounts[other]? <;>
    simp [Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getD_eq_getD_getElem?, h, h', hempty,
      hget] <;>
    first | (rintro rfl; simp_all) | (split <;> simp_all)

/-- Bringing an account into the list keeps every value of its fields. -/
theorem record_id_at {β : Type} (b : AccessListBuilder) (address other : Address)
    (get : AccountRecord → Std.ExtTreeMap UInt32 β) (hempty : get {} = ∅) (index : UInt32) :
    ((b.record address id).accounts[other]?.bind fun r => (get r)[index]?) =
      b.accounts[other]?.bind fun r => (get r)[index]? :=
  record_at_of_get b address other id get (fun _ => rfl) hempty index

/-- A change of the record of an account keeps the record of every other account. -/
theorem record_ne (b : AccessListBuilder) {address other : Address}
    (f : AccountRecord → AccountRecord) (hne : address ≠ other) :
    (b.record address f).accounts[other]? = b.accounts[other]? := by
  simp [record, Std.ExtTreeMap.getElem?_insert, hne]

/-- A field change keeps the record of every other account. -/
theorem setField_ne {α : Type} (b : AccessListBuilder) {address other : Address}
    (changed : Bool) (value : α) (field : AccountRecord → Std.ExtTreeMap UInt32 α)
    (update : AccountRecord → Std.ExtTreeMap UInt32 α → AccountRecord) (hne : address ≠ other) :
    (b.setField address changed value field update).accounts[other]? = b.accounts[other]? := by
  unfold setField
  split
  · exact record_ne _ _ hne
  · simp [amend, Std.ExtTreeMap.getElem?_modify, hne]

/-- A field change keeps the position and its start. -/
theorem setField_index {α : Type} (b : AccessListBuilder) (address : Address)
    (changed : Bool) (value : α) (field : AccountRecord → Std.ExtTreeMap UInt32 α)
    (update : AccountRecord → Std.ExtTreeMap UInt32 α → AccountRecord) :
    (b.setField address changed value field update).index = b.index ∧
      (b.setField address changed value field update).start = b.start := by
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
    unfold setField record amend
    split <;> simp_all [Std.ExtTreeMap.mem_modify]
  unfold recordAccountWrite at h
  dsimp only at h
  split at h
  · cases h
    exact keep _ _ _ _ _ (keep _ _ _ _ _ (by simp [record]))
  split at h
  all_goals
    obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    cases h
    exact keep _ _ _ _ _ (keep _ _ _ _ _ (keep _ _ _ _ _ (keep _ _ _ _ _ (by
      simp [record]))))

/-- An account write records its balance at the current position when the balance changed.

A balance that ends as the position found it records nothing there, as EIP-7928 asks.

Either way, the balances of the other positions stay. -/
theorem recordAccountWrite_balance_at {b b' : AccessListBuilder} {tx : State.TransactionState}
    {address : Address} {written : Option State.Account}
    (h : b.recordAccountWrite tx address written = .ok b') (index : UInt32) :
    (b'.accounts[address]?.bind fun r => r.balanceChanges[index]?) =
      let before := (b.startAccount address).balance
      let after := (written.getD State.EMPTY_ACCOUNT).balance
      if index = b.index then (if before ≠ after then some after else none)
      else b.accounts[address]?.bind fun r => r.balanceChanges[index]? := by
  unfold recordAccountWrite at h
  dsimp only at h
  split at h
  · cases h
    rw [setField_other (get := fun r => r.balanceChanges) (hget := by intros; rfl) (hempty := rfl),
      setField_at (hfield := by intros; rfl) (hempty := rfl),
      record_id_at (get := fun r => r.balanceChanges) (hempty := rfl)]
    simp only [decide_eq_true_eq]
    rfl
  split at h
  all_goals
    obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    cases h
    rw [setField_other (get := fun r => r.balanceChanges) (hget := by intros; rfl) (hempty := rfl),
      setField_other (get := fun r => r.balanceChanges) (hget := by intros; rfl) (hempty := rfl),
      setField_other (get := fun r => r.balanceChanges) (hget := by intros; rfl) (hempty := rfl),
      setField_at (hfield := by intros; rfl) (hempty := rfl),
      record_id_at (get := fun r => r.balanceChanges) (hempty := rfl)]
    simp only [decide_eq_true_eq]
    rfl

/-- An account write keeps the position and its start. -/
theorem recordAccountWrite_index {b b' : AccessListBuilder} {tx : State.TransactionState}
    {address : Address} {written : Option State.Account}
    (h : b.recordAccountWrite tx address written = .ok b') :
    b'.index = b.index ∧ b'.start = b.start := by
  unfold recordAccountWrite at h
  dsimp only at h
  split at h
  · cases h
    exact ⟨(setField_index _ _ _ _ _ _).1.trans (setField_index _ _ _ _ _ _).1,
      (setField_index _ _ _ _ _ _).2.trans (setField_index _ _ _ _ _ _).2⟩
  split at h
  all_goals
    obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    cases h
    refine ⟨(setField_index _ _ _ _ _ _).1.trans ?_, (setField_index _ _ _ _ _ _).2.trans ?_⟩
    · exact (setField_index _ _ _ _ _ _).1.trans
        ((setField_index _ _ _ _ _ _).1.trans (setField_index _ _ _ _ _ _).1)
    · exact (setField_index _ _ _ _ _ _).2.trans
        ((setField_index _ _ _ _ _ _).2.trans (setField_index _ _ _ _ _ _).2)

/-- An account write keeps the record of every other account. -/
theorem recordAccountWrite_ne {b b' : AccessListBuilder} {tx : State.TransactionState}
    {address other : Address} {written : Option State.Account}
    (h : b.recordAccountWrite tx address written = .ok b') (hne : address ≠ other) :
    b'.accounts[other]? = b.accounts[other]? := by
  unfold recordAccountWrite at h
  dsimp only at h
  split at h
  · cases h
    rw [setField_ne _ _ _ _ _ hne, setField_ne _ _ _ _ _ hne, record_ne _ _ hne]
  split at h
  all_goals
    obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    cases h
    rw [setField_ne _ _ _ _ _ hne, setField_ne _ _ _ _ _ hne, setField_ne _ _ _ _ _ hne,
      setField_ne _ _ _ _ _ hne, record_ne _ _ hne]

/-- An account write keeps the changes of every storage key. -/
theorem recordAccountWrite_slot {b b' : AccessListBuilder} {tx : State.TransactionState}
    {address : Address} {written : Option State.Account}
    (h : b.recordAccountWrite tx address written = .ok b') (other : Address) (key : Bytes32)
    (index : UInt32) :
    (b'.accounts[other]?.bind fun r => (r.storageChanges.getD key ∅)[index]?) =
      b.accounts[other]?.bind fun r => (r.storageChanges.getD key ∅)[index]? := by
  unfold recordAccountWrite at h
  dsimp only at h
  split at h
  · cases h
    rw [setField_other (get := fun r => r.storageChanges.getD key ∅) (hget := by intros; rfl)
        (hempty := rfl),
      setField_other (get := fun r => r.storageChanges.getD key ∅) (hget := by intros; rfl)
        (hempty := rfl),
      record_id_at (get := fun r => r.storageChanges.getD key ∅) (hempty := rfl)]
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
      setField_other (get := fun r => r.storageChanges.getD key ∅) (hget := by intros; rfl)
        (hempty := rfl),
      record_id_at (get := fun r => r.storageChanges.getD key ∅) (hempty := rfl)]

/-- An account write records its nonce at the current position when the nonce changed.

A write that leaves it as the position found it leaves no change there.

Every other position keeps its change. -/
theorem recordAccountWrite_nonce_at {b b' : AccessListBuilder} {tx : State.TransactionState}
    {address : Address} {written : Option State.Account}
    (h : b.recordAccountWrite tx address written = .ok b') (index : UInt32) :
    (b'.accounts[address]?.bind fun r => r.nonceChanges[index]?) =
      let before := (b.startAccount address).nonce
      let after := (written.getD State.EMPTY_ACCOUNT).nonce
      if index = b.index then (if before ≠ after then some after else none)
      else b.accounts[address]?.bind fun r => r.nonceChanges[index]? := by
  unfold recordAccountWrite at h
  dsimp only at h
  split at h
  · cases h
    rw [setField_at (hfield := by intros; rfl) (hempty := rfl),
      setField_other (get := fun r => r.nonceChanges) (hget := by intros; rfl) (hempty := rfl),
      record_id_at (get := fun r => r.nonceChanges) (hempty := rfl),
      (setField_index _ _ _ _ _ _).1]
    simp only [decide_eq_true_eq]
    rfl
  split at h
  all_goals
    obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    cases h
    rw [setField_other (get := fun r => r.nonceChanges) (hget := by intros; rfl) (hempty := rfl),
      setField_other (get := fun r => r.nonceChanges) (hget := by intros; rfl) (hempty := rfl),
      setField_at (hfield := by intros; rfl) (hempty := rfl),
      setField_other (get := fun r => r.nonceChanges) (hget := by intros; rfl) (hempty := rfl),
      record_id_at (get := fun r => r.nonceChanges) (hempty := rfl),
      (setField_index _ _ _ _ _ _).1]
    simp only [decide_eq_true_eq]
    rfl

/-- An account write records its code at the current position when the code hash changed.

From Hegotá, code that SETCODEFROM adopted in the transaction is recorded by its hash instead.

A write that leaves it as the position found it leaves no change there.

A write that leaves it as the call found it, after an earlier call at the position changed it,
keeps the change of that earlier call.

Every other position keeps its change. -/
theorem recordAccountWrite_code_at {b b' : AccessListBuilder} {tx : State.TransactionState}
    {address : Address} {written : Option State.Account}
    (h : b.recordAccountWrite tx address written = .ok b') (index : UInt32) :
    (b'.accounts[address]?.bind fun r : AccountRecord => r.codeChanges[index]?) =
      if index = b.index ∧
          ¬((b.startAccount address).codeHash ≠ (written.getD State.EMPTY_ACCOUNT).codeHash ∧
            ((State.TransactionState.ofBlock tx.parent).getAccount address).codeHash =
              (written.getD State.EMPTY_ACCOUNT).codeHash) then
        (if (b.startAccount address).codeHash ≠ (written.getD State.EMPTY_ACCOUNT).codeHash ∧
            address ∉ tx.adoptedCode then
          (tx.getCode (written.getD State.EMPTY_ACCOUNT).codeHash).toOption else none)
      else b.accounts[address]?.bind fun r : AccountRecord => r.codeChanges[index]? := by
  unfold recordAccountWrite at h
  dsimp only at h
  split at h
  · rename_i hr
    cases h
    rw [setField_other (get := fun r => r.codeChanges) (hget := by intros; rfl) (hempty := rfl),
      setField_other (get := fun r => r.codeChanges) (hget := by intros; rfl) (hempty := rfl),
      record_id_at (get := fun r => r.codeChanges) (hempty := rfl)]
    have hr' := hr
    simp only [show (b.record address id).startAccount address = b.startAccount address from rfl]
      at hr'
    rw [ite_eq_right_of_eq_false _ _ (eq_false fun hc => hc.2 hr')]
  rename_i hr
  have hr2 : (index = b.index ∧
      ¬((b.startAccount address).codeHash ≠ (written.getD State.EMPTY_ACCOUNT).codeHash ∧
        ((State.TransactionState.ofBlock tx.parent).getAccount address).codeHash =
          (written.getD State.EMPTY_ACCOUNT).codeHash)) ↔ index = b.index :=
    ⟨And.left, fun hi => ⟨hi, hr⟩⟩
  simp only [hr2]
  split at h
  all_goals
    obtain ⟨code, hcode, h⟩ := Base.bind_ok_iff.mp h
    cases h
    rw [setField_other (get := fun r => r.codeChanges) (hget := by intros; rfl) (hempty := rfl),
      setField_at (hfield := by intros; rfl) (hempty := rfl),
      setField_other (get := fun r => r.codeChanges) (hget := by intros; rfl) (hempty := rfl),
      setField_other (get := fun r => r.codeChanges) (hget := by intros; rfl) (hempty := rfl),
      record_id_at (get := fun r => r.codeChanges) (hempty := rfl),
      (setField_index _ _ _ _ _ _).1, (setField_index _ _ _ _ _ _).1]
    rename_i hc
    simp only [show (b.record address id).index = b.index from rfl,
      show (b.record address id).startAccount address = b.startAccount address from rfl] at hc ⊢
    first | simp [hc, hcode, Except.toOption] | simp [hc]

/-- An account write records the code hash that SETCODEFROM adopted, when the code hash changed.

From Hegotá, that is the hash of code set last by SETCODEFROM in the transaction.

A write that leaves it as the call found it, after an earlier call at the position changed it,
keeps the change of that earlier call.

Every other position keeps its change. -/
theorem recordAccountWrite_adopted_at {b b' : AccessListBuilder} {tx : State.TransactionState}
    {address : Address} {written : Option State.Account}
    (h : b.recordAccountWrite tx address written = .ok b') (index : UInt32) :
    (b'.accounts[address]?.bind fun r : AccountRecord => r.adoptedCodeChanges[index]?) =
      if index = b.index ∧
          ¬((b.startAccount address).codeHash ≠ (written.getD State.EMPTY_ACCOUNT).codeHash ∧
            ((State.TransactionState.ofBlock tx.parent).getAccount address).codeHash =
              (written.getD State.EMPTY_ACCOUNT).codeHash) then
        (if (b.startAccount address).codeHash ≠ (written.getD State.EMPTY_ACCOUNT).codeHash ∧
            address ∈ tx.adoptedCode then
          some (written.getD State.EMPTY_ACCOUNT).codeHash else none)
      else b.accounts[address]?.bind fun r : AccountRecord => r.adoptedCodeChanges[index]? := by
  unfold recordAccountWrite at h
  dsimp only at h
  split at h
  · rename_i hr
    cases h
    rw [setField_other (get := fun r => r.adoptedCodeChanges) (hget := by intros; rfl)
        (hempty := rfl),
      setField_other (get := fun r => r.adoptedCodeChanges) (hget := by intros; rfl)
        (hempty := rfl),
      record_id_at (get := fun r => r.adoptedCodeChanges) (hempty := rfl)]
    have hr' := hr
    simp only [show (b.record address id).startAccount address = b.startAccount address from rfl]
      at hr'
    rw [ite_eq_right_of_eq_false _ _ (eq_false fun hc => hc.2 hr')]
  rename_i hr
  have hr2 : (index = b.index ∧
      ¬((b.startAccount address).codeHash ≠ (written.getD State.EMPTY_ACCOUNT).codeHash ∧
        ((State.TransactionState.ofBlock tx.parent).getAccount address).codeHash =
          (written.getD State.EMPTY_ACCOUNT).codeHash)) ↔ index = b.index :=
    ⟨And.left, fun hi => ⟨hi, hr⟩⟩
  simp only [hr2]
  split at h
  all_goals
    obtain ⟨code, -, h⟩ := Base.bind_ok_iff.mp h
    cases h
    rw [setField_at (hfield := by intros; rfl) (hempty := rfl),
      setField_other (get := fun r => r.adoptedCodeChanges) (hget := by intros; rfl)
        (hempty := rfl),
      setField_other (get := fun r => r.adoptedCodeChanges) (hget := by intros; rfl)
        (hempty := rfl),
      setField_other (get := fun r => r.adoptedCodeChanges) (hget := by intros; rfl)
        (hempty := rfl),
      record_id_at (get := fun r => r.adoptedCodeChanges) (hempty := rfl),
      (setField_index _ _ _ _ _ _).1, (setField_index _ _ _ _ _ _).1,
      (setField_index _ _ _ _ _ _).1]
    simp only [show (b.record address id).index = b.index from rfl,
      show (b.record address id).startAccount address = b.startAccount address from rfl,
      decide_eq_true_eq]

/-- An account write whose code hash changed, by code it did not adopt, found the new code.

That holds unless the call left the code hash as it found it. -/
theorem recordAccountWrite_getCode {b b' : AccessListBuilder} {tx : State.TransactionState}
    {address : Address} {written : Option State.Account}
    (h : b.recordAccountWrite tx address written = .ok b')
    (hne : (b.startAccount address).codeHash ≠ (written.getD State.EMPTY_ACCOUNT).codeHash)
    (hnr : ((State.TransactionState.ofBlock tx.parent).getAccount address).codeHash ≠
      (written.getD State.EMPTY_ACCOUNT).codeHash)
    (hna : address ∉ tx.adoptedCode) :
    ∃ code, tx.getCode (written.getD State.EMPTY_ACCOUNT).codeHash = .ok code := by
  unfold recordAccountWrite at h
  dsimp only at h
  split at h
  · exact absurd ‹_ ∧ _›.2 hnr
  split at h
  · obtain ⟨code, hcode, -⟩ := Base.bind_ok_iff.mp h
    exact ⟨code, hcode⟩
  · exact absurd (And.intro hne hna) ‹_›

/-- Dropping the value of a slot at a position drops only that value. -/
theorem dropSlotChange_at (changes : Std.ExtTreeMap Bytes32 (Std.ExtTreeMap UInt32 U256))
    (key : Bytes32) (index other : UInt32) :
    ((dropSlotChange changes key index)[key]?.bind (·[other]?)) =
      if other = index then none else (changes[key]?.bind (·[other]?)) := by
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
theorem dropSlotChange_getD_of_ne (changes : Std.ExtTreeMap Bytes32 (Std.ExtTreeMap UInt32 U256))
    {key other : Bytes32} (index : UInt32) (hne : key ≠ other) :
    (dropSlotChange changes key index).getD other ∅ = changes.getD other ∅ := by
  unfold dropSlotChange
  split
  · rfl
  · dsimp only
    split <;> simp [Std.ExtTreeMap.getD_erase, Std.ExtTreeMap.getD_insert, hne]

/-- A storage write records its value at the current position when it changes the slot.

A write that leaves the slot as the position found it records nothing there.

Either way, the values of the other positions stay. -/
theorem recordStorageWrite_at (b : AccessListBuilder) (address : Address) (key : Bytes32)
    (value : U256) (index : UInt32) :
    (((b.recordStorageWrite address key value).accounts[address]?.bind
        fun r => r.storageChanges[key]?).bind (·[index]?)) =
      if index = b.index then (if b.startStorage address key ≠ value then some value else none)
      else ((b.accounts[address]?.bind fun r => r.storageChanges[key]?).bind (·[index]?)) := by
  unfold recordStorageWrite record
  split
  · rename_i hne
    cases h : b.accounts[address]? with
    | none =>
      simp [Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getD_eq_getD_getElem?, h,
        eq_comm (a := index)]
    | some r =>
      simp only [Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getD_eq_getD_getElem?, h,
        Std.compare_eq_iff_eq, ↓reduceIte, Option.getD_some, Option.bind_some,
        eq_comm (a := index)]
      split
      · rfl
      · cases r.storageChanges[key]? <;> simp
  · rename_i heq
    cases h : b.accounts[address]? with
    | none =>
      simp [Std.ExtTreeMap.getD_eq_getD_getElem?, h,
        dropSlotChange]
    | some r =>
      have := dropSlotChange_at r.storageChanges key b.index index
      simp only [Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getD_eq_getD_getElem?, h,
        Std.compare_eq_iff_eq, ↓reduceIte, Option.getD_some, Option.bind_some] at this ⊢
      exact this

/-- A storage write keeps the position and its start. -/
theorem recordStorageWrite_index (b : AccessListBuilder) (address : Address)
    (key : Bytes32) (value : U256) :
    (b.recordStorageWrite address key value).index = b.index ∧
      (b.recordStorageWrite address key value).start = b.start := by
  unfold recordStorageWrite
  split <;> exact ⟨rfl, rfl⟩

/-- A storage write keeps each field outside the storage. -/
theorem recordStorageWrite_keep {β : Type} (b : AccessListBuilder)
    (address other : Address) (key : Bytes32) (value : U256)
    (get : AccountRecord → Std.ExtTreeMap UInt32 β)
    (hget : ∀ r s c, get { r with storageChanges := s, storageReads := c } = get r)
    (hempty : get {} = ∅) (index : UInt32) :
    ((b.recordStorageWrite address key value).accounts[other]?.bind fun r => (get r)[index]?) =
      b.accounts[other]?.bind fun r => (get r)[index]? := by
  unfold recordStorageWrite
  split
  · exact record_at_of_get _ _ _ _ _ (fun r => hget r _ r.storageReads) hempty _
  · exact record_at_of_get _ _ _ _ _ (fun r => hget r _ _) hempty _

/-- The changes of a key, read through the map of keys or through its default, agree. -/
theorem bind_storageChanges_getD (x : Option AccountRecord) (key : Bytes32) (j : UInt32) :
    ((x.bind fun r => r.storageChanges[key]?).bind (·[j]?)) =
      x.bind fun r => (r.storageChanges.getD key ∅)[j]? := by
  cases x with
  | none => rfl
  | some r => cases h : r.storageChanges[key]? <;> simp [Std.ExtTreeMap.getD_eq_getD_getElem?, h]

/-- A storage write records its value at its key and position, when the start differs.

It keeps every other change. -/
theorem recordStorageWrite_slot (b : AccessListBuilder) (address : Address)
    (key : Bytes32) (value : U256) (other : Address) (k : Bytes32) (j : UInt32) :
    ((b.recordStorageWrite address key value).accounts[other]?.bind
        fun r => (r.storageChanges.getD k ∅)[j]?) =
      if other = address ∧ k = key ∧ j = b.index then
        (if b.startStorage address key ≠ value then some value else none)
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
      · exact record_at_of_get _ _ _ _ (fun r => r.storageChanges.getD k ∅)
          (fun r => by simp [Std.ExtTreeMap.getD_insert, Ne.symm hk]) (by simp) _
      · exact record_at_of_get _ _ _ _ (fun r => r.storageChanges.getD k ∅)
          (fun r => dropSlotChange_getD_of_ne _ _ (Ne.symm hk)) (by simp) _
  · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => ha h.1)]
    unfold recordStorageWrite
    split <;> rw [record_ne _ _ (Ne.symm ha)]

/-- A storage write that leaves the slot as the position found it records the key as read.

The account then joins the list, as EIP-7928 counts such a write as a read. -/
theorem mem_storageReads_recordStorageWrite {b : AccessListBuilder} {address : Address}
    {key : Bytes32} {value : U256} (h : b.startStorage address key = value) :
    ∃ r, (b.recordStorageWrite address key value).accounts[address]? = some r ∧
      key ∈ r.storageReads := by
  unfold recordStorageWrite record
  simp only [h, ne_eq, not_true_eq_false, ↓reduceIte, Std.ExtTreeMap.getElem?_insert_self,
    Option.some.injEq, exists_eq_left']
  exact Std.ExtTreeSet.mem_insert_self

/-! ## Codes and adopted code hashes stay apart -/

/-- The first builder of a block has no record. -/
theorem codesApart_init (block : State.BlockState) : (init block).CodesApart := by
  intro address index h
  simp [init] at h

/-- Beginning a position keeps every record. -/
theorem CodesApart.beginIndex {b : AccessListBuilder} (apart : b.CodesApart) (index : UInt32)
    (block : State.BlockState) : (b.beginIndex index block).CodesApart :=
  apart

/-- A change of records that keeps the codes and the adopted code hashes keeps them apart. -/
theorem CodesApart.of_keep {b b' : AccessListBuilder} (apart : b.CodesApart)
    (hc : ∀ (address : Address) (index : UInt32),
      (b'.accounts[address]?.bind fun r : AccountRecord => r.codeChanges[index]?) =
        b.accounts[address]?.bind fun r : AccountRecord => r.codeChanges[index]?)
    (ha : ∀ (address : Address) (index : UInt32),
      (b'.accounts[address]?.bind fun r : AccountRecord => r.adoptedCodeChanges[index]?) =
        b.accounts[address]?.bind fun r : AccountRecord => r.adoptedCodeChanges[index]?) :
    b'.CodesApart := by
  intro address index h
  rw [hc] at h
  rw [ha]
  exact apart address index h

/-- An account write keeps the codes and the adopted code hashes apart.

At its position it records at most one of the two, and drops the other. -/
theorem CodesApart.recordAccountWrite {b b' : AccessListBuilder} {tx : State.TransactionState}
    {address : Address} {written : Option State.Account} (apart : b.CodesApart)
    (h : b.recordAccountWrite tx address written = .ok b') : b'.CodesApart := by
  intro other index hcode
  by_cases hne : address = other
  · subst hne
    rw [recordAccountWrite_code_at h] at hcode
    rw [recordAccountWrite_adopted_at h]
    split
    · rename_i hi
      rw [ite_eq_left_of_eq_true _ _ (eq_true hi)] at hcode
      split at hcode
      · rename_i hc
        rw [ite_eq_right_of_eq_false _ _ (eq_false fun ha => hc.2 ha.2)]
      · cases hcode
    · rename_i hi
      rw [ite_eq_right_of_eq_false _ _ (eq_false hi)] at hcode
      exact apart address index hcode
  · rw [recordAccountWrite_ne h hne] at hcode ⊢
    exact apart other index hcode

/-- A storage write keeps the codes and the adopted code hashes apart. -/
theorem CodesApart.recordStorageWrite {b : AccessListBuilder} (apart : b.CodesApart)
    (address : Address) (key : Bytes32) (value : U256) :
    (b.recordStorageWrite address key value).CodesApart :=
  apart.of_keep
    (fun other index => recordStorageWrite_keep _ _ other _ _ (fun r => r.codeChanges)
      (fun _ _ _ => rfl) rfl index)
    (fun other index => recordStorageWrite_keep _ _ other _ _ (fun r => r.adoptedCodeChanges)
      (fun _ _ _ => rfl) rfl index)

/-- A change of a record that keeps its codes and adopted code hashes keeps them apart. -/
theorem CodesApart.record {b : AccessListBuilder} (apart : b.CodesApart) (address : Address)
    (f : AccountRecord → AccountRecord) (hc : ∀ r, (f r).codeChanges = r.codeChanges)
    (ha : ∀ r, (f r).adoptedCodeChanges = r.adoptedCodeChanges) :
    (b.record address f).CodesApart :=
  apart.of_keep
    (fun other index => record_at_of_get _ _ other f (fun r => r.codeChanges) hc rfl index)
    (fun other index => record_at_of_get _ _ other f (fun r => r.adoptedCodeChanges) ha rfl index)

/-- Recording a call keeps the codes and the adopted code hashes apart. -/
theorem CodesApart.recordTransaction {b b' : AccessListBuilder} {tx : State.TransactionState}
    (apart : b.CodesApart) (h : b.recordTransaction tx = .ok b') : b'.CodesApart := by
  unfold AccessListBuilder.recordTransaction at h
  obtain ⟨b₃, h₃, h⟩ := Base.bind_ok_iff.mp h
  cases h
  rw [Std.ExtTreeMap.foldlM_eq_foldlM_toList, Std.ExtTreeMap.foldl_eq_foldl_toList,
    Std.ExtTreeSet.foldl_eq_foldl_toList] at h₃
  -- The reads only bring accounts in, or add read keys.
  have a₃ : b₃.CodesApart := by
    refine Base.foldlM_ok_invariant (fun c : AccessListBuilder => c.CodesApart)
      (fun _ _ _ hc hx => hc.recordAccountWrite hx) ?_ h₃
    refine List.foldlRecOn (motive := fun c : AccessListBuilder => c.CodesApart) _ _ ?_
      fun c hc _ _ => hc.record _ _ (fun _ => rfl) (fun _ => rfl)
    exact List.foldlRecOn (motive := fun c : AccessListBuilder => c.CodesApart) _ _ apart
      fun c hc _ _ => hc.record _ id (fun _ => rfl) (fun _ => rfl)
  rw [Std.ExtTreeMap.foldl_eq_foldl_toList]
  refine List.foldlRecOn (motive := fun c : AccessListBuilder => c.CodesApart) _ _ a₃
    fun c hc x _ => ?_
  rw [Std.ExtTreeMap.foldl_eq_foldl_toList]
  exact List.foldlRecOn (motive := fun c : AccessListBuilder => c.CodesApart) _ _ hc
    fun d hd y _ => hd.recordStorageWrite _ _ _

end AccessListBuilder

end EthLib.Execution.Blocks
