module

public import EthLib.Execution.Proofs.Blocks.AccessListBuilder

/-!
# Proofs: the builder records every account and key that a call touched

When a transaction or a system call ends, the builder records each account and key that it touched.

A later call never drops a record or a named key.

The list that the builder gives holds an entry for each record, with each named key.

Source: [EIP-7928, Scope and Inclusion][scope], which asks the list to hold every accessed account.

A write that changes nothing counts as a read by [EIP-7928, Storage][storage].

[scope]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#scope-and-inclusion
[storage]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#storage
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.State (TransactionState)

/-- The record of an account names a storage key when the key has a change, or was read. -/
def AccountRecord.NamesKey (r : AccountRecord) (key : Bytes32) : Prop :=
  (r.storageChanges.getD key ∅).isEmpty = false ∨ key ∈ r.storageReads

/-- Every account that the call `tx` read or wrote meets `account`.

Every storage key that it read or wrote meets `key`, with its address.

An account counts as having written storage through the keys that it wrote. -/
structure CoveredBy (account : Address → Prop) (key : Address → Bytes32 → Prop)
    (tx : TransactionState) : Prop where
  /-- Each account that the call read. -/
  accountRead : ∀ address, address ∈ tx.accountReads → account address
  /-- Each account whose storage the call read. -/
  storageRead : ∀ address, address ∈ tx.storageReads → account address
  /-- Each account that the call wrote. -/
  accountWritten : ∀ address, address ∈ tx.accountWrites → account address
  /-- Each storage key that the call read. -/
  keyRead : ∀ address keys k, tx.storageReads[address]? = some keys → k ∈ keys → key address k
  /-- Each storage key that the call wrote. -/
  keyWritten : ∀ address slots k, tx.storageWrites[address]? = some slots → k ∈ slots →
    key address k

/-- Weaker conditions on the accounts and the keys hold for every call that meets stronger ones. -/
theorem CoveredBy.mono {account account' : Address → Prop} {key key' : Address → Bytes32 → Prop}
    {tx : TransactionState} (h : CoveredBy account key tx)
    (haccount : ∀ a, account a → account' a) (hkey : ∀ a k, key a k → key' a k) :
    CoveredBy account' key' tx :=
  ⟨fun a ha => haccount a (h.accountRead a ha), fun a ha => haccount a (h.storageRead a ha),
    fun a ha => haccount a (h.accountWritten a ha),
    fun a ks k hks hk => hkey a k (h.keyRead a ks k hks hk),
    fun a s k hs hk => hkey a k (h.keyWritten a s k hs hk)⟩

namespace BlockAccessList

/-- The list has an entry for an account. -/
def NamesAccount (bal : BlockAccessList) (address : Address) : Prop :=
  ∃ entry ∈ bal, entry.address = address

/-- The entry of an account in the list holds a storage key, among its changed slots or reads. -/
def NamesKey (bal : BlockAccessList) (address : Address) (key : Bytes32) : Prop :=
  ∃ entry ∈ bal, entry.address = address ∧
    (U256.fromBeBytes key ∈ entry.storageChanges.map (·.slot) ∨
      U256.fromBeBytes key ∈ entry.storageReads)

/-- The list has an entry for each account that the call `tx` read or wrote.

That entry holds each storage key that the call read or wrote. -/
def Covers (bal : BlockAccessList) (tx : TransactionState) : Prop :=
  CoveredBy (NamesAccount bal) (NamesKey bal) tx

end BlockAccessList

namespace AccessListBuilder

/-- The builder names a storage key of an account in the record of that account. -/
def NamesKey (b : AccessListBuilder) (address : Address) (key : Bytes32) : Prop :=
  ∃ r, b.accounts[address]? = some r ∧ r.NamesKey key

/-- The builder `b'` keeps every account that `b` records, and every key that `b` names. -/
def Extends (b b' : AccessListBuilder) : Prop :=
  (∀ address, address ∈ b.accounts → address ∈ b'.accounts) ∧
    ∀ address key, b.NamesKey address key → b'.NamesKey address key

/-- The builder records every account that the call `tx` read or wrote.

It also names every storage key that the call read or wrote. -/
def Covers (b : AccessListBuilder) (tx : TransactionState) : Prop :=
  CoveredBy (· ∈ b.accounts) b.NamesKey tx

/-- Every builder extends itself. -/
theorem Extends.refl (b : AccessListBuilder) : b.Extends b :=
  ⟨fun _ h => h, fun _ _ h => h⟩

/-- A builder that extends one that extends a third extends the third. -/
theorem Extends.trans {b b' b'' : AccessListBuilder} (h : b.Extends b') (h' : b'.Extends b'') :
    b.Extends b'' :=
  ⟨fun a ha => h'.1 a (h.1 a ha), fun a k hk => h'.2 a k (h.2 a k hk)⟩

/-- A builder that extends one that covers a call covers it too. -/
theorem Covers.mono {b b' : AccessListBuilder} {tx : TransactionState} (h : b.Covers tx)
    (hb : b.Extends b') : b'.Covers tx :=
  CoveredBy.mono h hb.1 hb.2

/-! ## One step of the builder -/

/-- Changing the record of an account in a way that keeps its named keys extends the builder.

The account then has a record. -/
theorem modifyRecord_extends (b : AccessListBuilder) (address : Address)
    {f : AccountRecord → AccountRecord} (hf : ∀ r key, r.NamesKey key → (f r).NamesKey key) :
    b.Extends (b.modifyRecord address f) ∧ address ∈ (b.modifyRecord address f).accounts := by
  refine ⟨⟨fun a ha => ?_, fun a k ⟨r, hr, hk⟩ => ?_⟩, ?_⟩
  · simp [modifyRecord, Std.ExtTreeMap.mem_insert, ha]
  · by_cases hEq : address = a
    · subst hEq
      refine ⟨f r, ?_, hf r k hk⟩
      simp [modifyRecord, Std.ExtTreeMap.getD_eq_getD_getElem?, hr]
    · refine ⟨r, ?_, hk⟩
      simp [modifyRecord, Std.ExtTreeMap.getElem?_insert, hEq, hr]
  · simp [modifyRecord]

/-- Changing a record that keeps its named keys, if the account has one, extends the builder. -/
theorem modifyExistingRecord_extends (b : AccessListBuilder) (address : Address)
    {f : AccountRecord → AccountRecord} (hf : ∀ r key, r.NamesKey key → (f r).NamesKey key) :
    b.Extends (b.modifyExistingRecord address f) := by
  refine ⟨fun a ha => ?_, fun a k ⟨r, hr, hk⟩ => ?_⟩
  · simpa [modifyExistingRecord, Std.ExtTreeMap.mem_modify] using ha
  · by_cases hEq : address = a
    · subst hEq
      exact ⟨f r, by simp [modifyExistingRecord, hr], hf r k hk⟩
    · exact ⟨r, by simp [modifyExistingRecord, Std.ExtTreeMap.getElem?_modify, hEq, hr], hk⟩

/-- Recording the balance, the nonce or the code at the current position extends the builder. -/
theorem setField_extends {α : Type} (b : AccessListBuilder) (address : Address) (changed : Bool)
    (value : α) (field : AccountRecord → Std.ExtTreeMap BlockAccessIndex α)
    (update : AccountRecord → Std.ExtTreeMap BlockAccessIndex α → AccountRecord)
    (hchanges : ∀ r m, (update r m).storageChanges = r.storageChanges)
    (hreads : ∀ r m, (update r m).storageReads = r.storageReads) :
    b.Extends (b.setField address changed value field update) := by
  have keep : ∀ (m : AccountRecord → Std.ExtTreeMap BlockAccessIndex α) r key,
      r.NamesKey key → (update r (m r)).NamesKey key := by
    intro m r key hk
    simpa [AccountRecord.NamesKey, hchanges, hreads] using hk
  unfold setField
  split
  · exact (modifyRecord_extends b address (keep _)).1
  · exact modifyExistingRecord_extends b address (keep _)

/-- An account write extends the builder, and gives the account a record. -/
theorem recordAccountWrite_extends {b b' : AccessListBuilder} {tx : TransactionState}
    {address : Address} {written : Option State.Account}
    (h : b.recordAccountWrite tx address written = .ok b') :
    b.Extends b' ∧ address ∈ b'.accounts := by
  refine ⟨?_, mem_recordAccountWrite h⟩
  unfold recordAccountWrite at h
  dsimp only at h
  have hid := (modifyRecord_extends b address (f := id) fun _ _ hk => hk).1
  have keep : ∀ {α : Type} {c : AccessListBuilder} {changed : Bool} {value : α}
      {field : AccountRecord → Std.ExtTreeMap BlockAccessIndex α}
      {update : AccountRecord → Std.ExtTreeMap BlockAccessIndex α → AccountRecord},
      (∀ r m, (update r m).storageChanges = r.storageChanges) →
      (∀ r m, (update r m).storageReads = r.storageReads) → b.Extends c →
      b.Extends (c.setField address changed value field update) :=
    fun hchanges hreads hc => hc.trans (setField_extends _ _ _ _ _ _ hchanges hreads)
  split at h
  all_goals
    obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
    cases h
    exact keep (fun _ _ => rfl) (fun _ _ => rfl) (keep (fun _ _ => rfl) (fun _ _ => rfl)
      (keep (fun _ _ => rfl) (fun _ _ => rfl) hid))

/-- A storage write extends the builder, and names its key in the record of its account.

The key has a change when the new value differs from the slot at the start of the position.

Otherwise the key counts as read, and any earlier change at that position is dropped. -/
theorem recordStorageWrite_extends (b : AccessListBuilder) (address : Address) (key : Bytes32)
    (value : U256) :
    b.Extends (b.recordStorageWrite address key value) ∧
      -- A write that changes nothing counts as a read, so a written key may appear among the reads.
      (b.recordStorageWrite address key value).NamesKey address key := by
  unfold recordStorageWrite
  split
  · refine ⟨(modifyRecord_extends b address fun r k hk => ?_).1, ?_⟩
    · by_cases hEq : key = k
      · subst hEq
        left
        simp [Std.ExtTreeMap.getD_insert_self]
      · simpa [AccountRecord.NamesKey, Std.ExtTreeMap.getD_insert, hEq] using hk
    · refine ⟨_, Std.ExtTreeMap.getElem?_insert_self, ?_⟩
      left
      simp [Std.ExtTreeMap.getD_insert_self]
  · refine ⟨(modifyRecord_extends b address fun r k hk => ?_).1, ?_⟩
    · by_cases hEq : key = k
      · subst hEq
        exact Or.inr Std.ExtTreeSet.mem_insert_self
      · rcases hk with hk | hk
        · left
          simpa [dropSlotChange_getD_of_ne _ _ hEq] using hk
        · exact Or.inr (Std.ExtTreeSet.mem_insert.mpr (Or.inr hk))
    · exact ⟨_, Std.ExtTreeMap.getElem?_insert_self, Or.inr Std.ExtTreeSet.mem_insert_self⟩

/-! ## The folds of a call -/

/-- A fold that can fail, whose every step extends the builder and meets a goal.

The goal must keep holding on every later extension of the builder.

When the fold succeeds, its result extends the start and meets the goal for every element. -/
theorem foldlM_extends {α ε : Type} {f : AccessListBuilder → α → Except ε AccessListBuilder}
    (goal : AccessListBuilder → α → Prop)
    (hgoal : ∀ b b' x, b.Extends b' → goal b x → goal b' x)
    (hf : ∀ b x b', f b x = .ok b' → b.Extends b' ∧ goal b' x) {l : List α}
    {b b' : AccessListBuilder} (h : l.foldlM f b = .ok b') :
    b.Extends b' ∧ ∀ x ∈ l, goal b' x := by
  obtain ⟨hext, hsteps⟩ :=
    foldlM_ok_steps Extends Extends.refl Extends.trans (fun b x b' h => (hf b x b' h).1) h
  refine ⟨hext, fun x hx => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨_, next, -, hnext, hend⟩ := hsteps i hi
  exact hgoal _ _ _ hend (hf _ _ _ hnext).2

/-- A fold whose every step extends the builder and meets a goal meets it for every element.

The goal must keep holding on every later extension of the builder. -/
theorem foldl_extends {α : Type} (f : AccessListBuilder → α → AccessListBuilder)
    (goal : AccessListBuilder → α → Prop)
    (hgoal : ∀ b b' x, b.Extends b' → goal b x → goal b' x)
    (hf : ∀ b x, b.Extends (f b x) ∧ goal (f b x) x) (l : List α) (b : AccessListBuilder) :
    b.Extends (l.foldl f b) ∧ ∀ x ∈ l, goal (l.foldl f b) x :=
  foldlM_extends (ε := Empty) (f := fun b x => .ok (f b x)) goal hgoal
    (fun b x _ h => by cases h; exact hf b x) (foldlM_eq_ok_foldl (fun _ _ _ => rfl) b)

/-- The writes to the storage of one account extend the builder and name every written key. -/
theorem extends_foldl_recordStorageWrite (b : AccessListBuilder) (address : Address)
    (slots : Std.ExtTreeMap Bytes32 U256) :
    b.Extends (slots.foldl (fun b key value => b.recordStorageWrite address key value) b) ∧
      ∀ key ∈ slots,
        (slots.foldl (fun b key value => b.recordStorageWrite address key value) b).NamesKey
          address key := by
  rw [Std.ExtTreeMap.foldl_eq_foldl_toList]
  obtain ⟨hext, hall⟩ := foldl_extends _ (fun b (x : Bytes32 × U256) => b.NamesKey address x.1)
    (fun _ _ _ h hk => h.2 _ _ hk)
    (fun b x => recordStorageWrite_extends b address x.1 x.2) slots.toList b
  refine ⟨hext, fun key hkey => ?_⟩
  obtain ⟨value, hvalue⟩ := Option.isSome_iff_exists.mp
    (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp hkey)
  exact hall (key, value) (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hvalue)

/-- After it records a call, the builder extends the builder before, and covers the call.

The call may be a transaction or a system call. -/
theorem recordCall_covers {b b' : AccessListBuilder} {tx : TransactionState}
    (h : b.recordCall tx = .ok b') : b.Extends b' ∧ b'.Covers tx := by
  unfold recordCall at h
  obtain ⟨b₃, h₃, h⟩ := bind_ok_iff.mp h
  cases h
  -- The accounts read.
  rw [Std.ExtTreeSet.foldl_eq_foldl_toList] at h₃
  obtain ⟨e₁, c₁⟩ := foldl_extends (fun b address => b.modifyRecord address id)
    (fun b address => address ∈ b.accounts) (fun _ _ _ h ha => h.1 _ ha)
    (fun b address => modifyRecord_extends b address fun _ _ hk => hk) tx.accountReads.toList b
  -- The storage keys read.
  rw [Std.ExtTreeMap.foldl_eq_foldl_toList] at h₃
  obtain ⟨e₂, c₂⟩ := foldl_extends
    (fun b (x : Address × Std.ExtTreeSet Bytes32) => b.modifyRecord x.1 fun r =>
      { r with storageReads := r.storageReads.insertMany x.2.toList })
    (fun b x => x.1 ∈ b.accounts ∧ ∀ key ∈ x.2, b.NamesKey x.1 key)
    (fun _ _ _ h ⟨ha, hk⟩ => ⟨h.1 _ ha, fun key hkey => h.2 _ _ (hk key hkey)⟩)
    (fun b x => by
      have grow := modifyRecord_extends b x.1 (f := fun r =>
        { r with storageReads := r.storageReads.insertMany x.2.toList }) fun r key hk => by
          rcases hk with hk | hk
          · exact Or.inl hk
          · exact Or.inr (Std.ExtTreeSet.mem_insertMany_list.mpr (Or.inl hk))
      refine ⟨grow.1, grow.2, fun key hkey => ⟨_, Std.ExtTreeMap.getElem?_insert_self, Or.inr ?_⟩⟩
      exact Std.ExtTreeSet.mem_insertMany_list.mpr
        (Or.inr (List.elem_iff.mpr (Std.ExtTreeSet.mem_toList.mpr hkey))))
    tx.storageReads.toList _
  -- The accounts written.
  rw [Std.ExtTreeMap.foldlM_eq_foldlM_toList] at h₃
  obtain ⟨e₃, c₃⟩ := foldlM_extends (fun b (x : Address × Option State.Account) => x.1 ∈ b.accounts)
    (fun _ _ _ h ha => h.1 _ ha) (fun _ _ _ hx => recordAccountWrite_extends hx) h₃
  -- The storage keys written.
  rw [Std.ExtTreeMap.foldl_eq_foldl_toList]
  obtain ⟨e₄, c₄⟩ := foldl_extends
    (fun b (x : Address × Std.ExtTreeMap Bytes32 U256) =>
      x.2.foldl (fun b key value => b.recordStorageWrite x.1 key value) b)
    (fun b x => ∀ key ∈ x.2, b.NamesKey x.1 key)
    (fun _ _ (x : Address × Std.ExtTreeMap Bytes32 U256) h hk key hkey =>
      h.2 x.1 key (hk key hkey))
    (fun b x => extends_foldl_recordStorageWrite b x.1 x.2) tx.storageWrites.toList b₃
  have e₂₄ := e₃.trans e₄
  have e₁₄ := e₂.trans e₂₄
  refine ⟨e₁.trans e₁₄, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_, ?_, ?_⟩
  · exact e₁₄.1 _ (c₁ a (Std.ExtTreeSet.mem_toList.mpr ha))
  · obtain ⟨keys, hkeys⟩ := Option.isSome_iff_exists.mp
      (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp ha)
    exact e₂₄.1 _ (c₂ (a, keys) (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hkeys)).1
  · obtain ⟨written, hw⟩ := Option.isSome_iff_exists.mp
      (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp ha)
    exact e₄.1 _ (c₃ (a, written) (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hw))
  · intro a keys key hkeys hkey
    exact e₂₄.2 _ _
      ((c₂ (a, keys) (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hkeys)).2 key hkey)
  · intro a slots key hslots hkey
    exact c₄ (a, slots) (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hslots) key hkey

/-! ## The list -/

/-- Each account with a record has an entry in the list. -/
theorem namesAccount_build {b : AccessListBuilder} {address : Address}
    (h : address ∈ b.accounts) : BlockAccessList.NamesAccount b.build address := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp h)
  exact ⟨r.toChanges address, toChanges_mem_build hr, rfl⟩

/-- The list names an account exactly when the builder holds a record for it. -/
theorem namesAccount_build_iff (b : AccessListBuilder) (address : Address) :
    BlockAccessList.NamesAccount b.build address ↔ address ∈ b.accounts := by
  refine ⟨?_, namesAccount_build⟩
  rintro ⟨row, mem, rfl⟩
  obtain ⟨x, r, h, rfl⟩ := mem_build_iff.mp mem
  exact Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_iff_exists.mpr ⟨r, h⟩)

/-- Each named key is in the entry of its account: among its changed slots, or its reads. -/
theorem namesKey_build {b : AccessListBuilder} {address : Address} {key : Bytes32}
    (h : b.NamesKey address key) : BlockAccessList.NamesKey b.build address key := by
  obtain ⟨r, hr, hk⟩ := h
  refine ⟨r.toChanges address, toChanges_mem_build hr, rfl, ?_⟩
  simp only [AccountRecord.toChanges]
  by_cases hempty : (r.storageChanges.getD key ∅).isEmpty = false
  · left
    obtain ⟨values, hvalues⟩ : ∃ values, r.storageChanges[key]? = some values := by
      cases hc : r.storageChanges[key]? with
      | none => simp [Std.ExtTreeMap.getD_eq_getD_getElem?, hc] at hempty
      | some values => exact ⟨values, rfl⟩
    rw [Std.ExtTreeMap.getD_eq_getD_getElem?, hvalues, Option.getD_some] at hempty
    refine List.mem_map.mpr ⟨_, List.mem_mergeSort.mpr (List.mem_map.mpr ⟨(key, values),
      List.mem_filter.mpr ⟨Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hvalues, ?_⟩,
      rfl⟩), rfl⟩
    simp [hempty]
  · right
    have hread := hk.resolve_left hempty
    refine List.mem_mergeSort.mpr (List.mem_map.mpr ⟨key, List.mem_filter.mpr
      ⟨Std.ExtTreeSet.mem_toList.mpr hread, ?_⟩, rfl⟩)
    simpa using hempty

/-- Building the list preserves exactly the keys of each account. -/
theorem namesKey_build_iff (b : AccessListBuilder) (a : Address) (k : Bytes32) :
    BlockAccessList.NamesKey b.build a k ↔ b.NamesKey a k := by
  refine ⟨?_, namesKey_build⟩
  rintro ⟨row, mem, rfl, hk⟩
  obtain ⟨x, r, hr, rfl⟩ := mem_build_iff.mp mem
  refine ⟨r, hr, ?_⟩
  -- The two filters keep nonempty changes and reads without changes.
  simp only [AccountRecord.toChanges] at hk
  rcases hk with changed | read
  · obtain ⟨slot, hs, eq⟩ := List.mem_map.mp changed
    obtain ⟨⟨key, values⟩, hv, rfl⟩ := List.mem_map.mp (List.mem_mergeSort.mp hs)
    cases U256.fromBeBytes_injective eq
    obtain ⟨mem, ne⟩ := List.mem_filter.mp hv
    have lookup := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp mem
    left
    simpa [Std.ExtTreeMap.getD_eq_getD_getElem?, lookup] using ne
  · obtain ⟨key, h, eq⟩ := List.mem_map.mp (List.mem_mergeSort.mp read)
    cases U256.fromBeBytes_injective eq
    exact Or.inr (Std.ExtTreeSet.mem_toList.mp (List.mem_filter.mp h).1)

/-- The list of a builder that covers a call covers the call. -/
theorem Covers.build {b : AccessListBuilder} {tx : TransactionState} (h : b.Covers tx) :
    BlockAccessList.Covers b.build tx :=
  CoveredBy.mono h (fun _ ha => namesAccount_build ha) fun _ _ hk => namesKey_build hk

end AccessListBuilder

end EthLib.Execution.Blocks
