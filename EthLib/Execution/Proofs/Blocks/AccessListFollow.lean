module

public import EthLib.Execution.Proofs.Blocks.AccessListBuilder
public import EthLib.Execution.Proofs.State.Tracker

/-!
# Proofs: the builder follows the last value of each field

A field is the balance, the nonce or the code of an account, or a word of its storage.

The last change of each field in a built list, or its value before the body, is its present value.

This holds for every call that meets three conditions, which the builder cannot check itself.

The list keeps a nonce in 64 bits, so the nonce is compared in 64 bits.

A nonce is below 2^64 by [EIP-2681][eip2681], so this loses nothing.

Source: [EIP-7928, Recording Semantics by Change Type][eip7928].

[eip7928]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-7928.md#recording-semantics-by-change-type
[eip2681]: https://eips.ethereum.org/EIPS/eip-2681#specification
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.State (Account BlockState EMPTY_ACCOUNT TransactionState)
open EthLib.Cryptography.Hash.Keccak (keccak256)

/-! ## The values that a list gives -/

namespace BlockAccessList

/-! These read a list in its own order.

On a list that passes the checks of EIP-7928, an account has one entry.

Its changes are sorted by position there, so the last change is the one at the greatest position.
-/

/-- The first entry of an account in the list, if it has one. -/
def entry? (bal : BlockAccessList) (address : Address) : Option AccountChanges :=
  bal.find? (·.address = address)

/-- The balance of an account after the block: its last change in the list, or `base`. -/
def balanceAfter (bal : BlockAccessList) (address : Address) (base : U256) : U256 :=
  (((bal.entry? address).bind (·.balanceChanges.getLast?)).map (·.balance)).getD base

/-- The nonce of an account after the block: its last change in the list, or `base`. -/
def nonceAfter (bal : BlockAccessList) (address : Address) (base : UInt64) : UInt64 :=
  (((bal.entry? address).bind (·.nonceChanges.getLast?)).map (·.nonce)).getD base

/-- The code hash of an account after the block, or `base`.

It is the hash of the code of its last code change in the list. -/
def codeHashAfter (bal : BlockAccessList) (address : Address) (base : Hash32) : Hash32 :=
  (((bal.entry? address).bind (·.codeChanges.getLast?)).map fun c => keccak256 c.code).getD base

/-- The word at a key of an account after the block: its last change in the list, or `base`. -/
def storageAfter (bal : BlockAccessList) (address : Address) (key : Bytes32) (base : U256) :
    U256 :=
  ((((bal.entry? address).bind fun e => e.storageChanges.find? (·.slot = U256.fromBeBytes key)).bind
    (·.changes.getLast?)).map (·.value)).getD base

/-- The list with, in each entry, only the changes at a position of at most `j`. -/
def upTo (bal : BlockAccessList) (j : BlockAccessIndex) : BlockAccessList :=
  bal.map fun e => { e with
    storageChanges := e.storageChanges.map fun s =>
      { s with changes := s.changes.filter (·.blockAccessIndex ≤ j) }
    balanceChanges := e.balanceChanges.filter (·.blockAccessIndex ≤ j)
    nonceChanges := e.nonceChanges.filter (·.blockAccessIndex ≤ j)
    codeChanges := e.codeChanges.filter (·.blockAccessIndex ≤ j) }

end BlockAccessList

/-! ## The calls that the builder follows -/

/-- The builder follows a call that ran on the block state `block` and ends with the state `tx`.

These are three assumptions on the call, which the builder cannot check itself.

A creation wipes no word when no account with nonce 0 and no code holds storage.

The rebuild property keeps that invariant. -/
structure Followable (block : BlockState) (tx : TransactionState) : Prop where
  /-- The call ran on the block state. -/
  blockState : tx.blockState = block
  /-- A key that the call did not write keeps its word, so a wipe hides no word.

  This excludes the deletion of an empty account with storage, which wipes that storage.

  It also excludes a creation at an account with nonce 0, no code and storage, which wipes it. -/
  storage : ∀ address key, tx.storageWrites.slot address key = none →
    tx.getStorage address key = (TransactionState.ofBlock block).getStorage address key
  /-- The code of each account that the call wrote has the code hash of that account.

  A code map is a plain map, so nothing else ties the code that it gives to its hash. -/
  code : ∀ (address : Address) (written : Option Account) code,
    tx.accountWrites[address]? = some written →
    tx.getCode (written.getD EMPTY_ACCOUNT).codeHash = .ok code →
    keccak256 code = (written.getD EMPTY_ACCOUNT).codeHash

namespace AccessListBuilder

/-! ## The changes of one field -/

/-- The value of the change at the greatest position, read through `view`, or `base` if none. -/
def lastOr {α β : Type} (view : α → β) (changes : Std.ExtTreeMap BlockAccessIndex α)
    (base : β) : β :=
  (changes.toList.getLast?.map fun change => view change.2).getD base

/-- The balance changes of an account. -/
def balances (b : AccessListBuilder) (address : Address) : Std.ExtTreeMap BlockAccessIndex U256 :=
  (b.accounts[address]?.map (·.balanceChanges)).getD ∅

/-- The nonce changes of an account. -/
def nonces (b : AccessListBuilder) (address : Address) : Std.ExtTreeMap BlockAccessIndex UInt64 :=
  (b.accounts[address]?.map (·.nonceChanges)).getD ∅

/-- The code changes of an account. -/
def codes (b : AccessListBuilder) (address : Address) : Std.ExtTreeMap BlockAccessIndex ByteArray :=
  (b.accounts[address]?.map (·.codeChanges)).getD ∅

/-- The changes of the word at a key of an account. -/
def slotChanges (b : AccessListBuilder) (address : Address) (key : Bytes32) :
    Std.ExtTreeMap BlockAccessIndex U256 :=
  (b.accounts[address]?.bind (·.storageChanges[key]?)).getD ∅

/-- The changes of a field follow it, read through `view`, up to the position `blockAccessIndex`.

The field is `base` before the body, `start` when the position began, and `now` at present. -/
structure FieldTracks {α β : Type} (view : α → β) (changes : Std.ExtTreeMap BlockAccessIndex α)
    (blockAccessIndex : BlockAccessIndex) (base start now : β) : Prop where
  /-- No change is past the position. -/
  le : ∀ j ∈ changes, j ≤ blockAccessIndex
  /-- The last change before the position, or `base`, is the value when the position began. -/
  before : lastOr view (changes.erase blockAccessIndex) base = start
  /-- The position holds no change when the field is as it began. -/
  unchanged : now = start → changes[blockAccessIndex]? = none
  /-- The position holds the present value when the field differs from its start. -/
  changed : now ≠ start → changes[blockAccessIndex]?.map view = some now

/-- Erasing a position with no change leaves the changes as they are. -/
private theorem erase_eq_self_of_getElem? {α : Type} {changes : Std.ExtTreeMap BlockAccessIndex α}
    {blockAccessIndex : BlockAccessIndex}
      (h : changes[blockAccessIndex]? = none) : changes.erase blockAccessIndex = changes := by
  apply Std.ExtTreeMap.ext_getElem?
  intro j
  rw [Std.ExtTreeMap.getElem?_erase]
  split
  · rename_i hj
    rw [Std.compare_eq_iff_eq] at hj
    subst hj
    exact h.symm
  · rfl

/-- A field that the builder follows has its present value as its last change.

With no change, its value before the body is its present value. -/
theorem FieldTracks.lastOr_eq {α β : Type} {view : α → β}
    {changes : Std.ExtTreeMap BlockAccessIndex α}
    {blockAccessIndex : BlockAccessIndex} {base start now : β}
    (h : FieldTracks view changes blockAccessIndex base start now) :
    lastOr view changes base = now := by
  cases hat : changes[blockAccessIndex]? with
  | none =>
    have herase := erase_eq_self_of_getElem? hat
    have hnow : now = start := by
      refine Classical.byContradiction fun hne => ?_
      have := h.changed hne
      rw [hat] at this
      cases this
    rw [hnow, ← h.before, herase]
  | some v =>
    have hne : now ≠ start := fun heq => by
      have := h.unchanged heq
      rw [hat] at this
      cases this
    have hview := h.changed hne
    rw [hat] at hview
    have hmax : changes.maxKey? = some blockAccessIndex := by
      rw [Std.ExtTreeMap.maxKey?_eq_some_iff_mem_and_forall]
      refine ⟨Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by simp [hat]), fun j hj => ?_⟩
      have := h.le j hj
      simp only [Ordering.isLE_iff_ne_gt, Std.compare_eq_gt]
      exact UInt32.not_lt.mpr this
    rw [Std.ExtTreeMap.maxKey?_eq_getLast?_keys, ← Std.ExtTreeMap.map_fst_toList_eq_keys,
      List.getLast?_map] at hmax
    obtain ⟨⟨k, w⟩, hlast, hk⟩ := Option.map_eq_some_iff.mp hmax
    cases hk
    have hmem := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_of_getLast? hlast)
    rw [hat] at hmem
    cases hmem
    simpa [lastOr, hlast] using hview

/-- No changes follow a field that kept one value, at any position. -/
private theorem FieldTracks.empty {α β : Type} (view : α → β) (blockAccessIndex : BlockAccessIndex)
    (value : β) :
    FieldTracks view ∅ blockAccessIndex value value value :=
  ⟨fun _ h => absurd h Std.ExtTreeMap.not_mem_empty,
    by simp [lastOr, Std.ExtTreeMap.toList_eq_nil_iff.mpr rfl],
    fun _ => Std.ExtTreeMap.getElem?_empty, fun h => absurd rfl h⟩

/-- A later position starts each field from its present value. -/
theorem FieldTracks.begin {α β : Type} {view : α → β}
    {changes : Std.ExtTreeMap BlockAccessIndex α}
    {blockAccessIndex blockAccessIndex' : BlockAccessIndex} {base start now : β}
    (h : FieldTracks view changes blockAccessIndex base start now)
    (hindex : blockAccessIndex < blockAccessIndex') :
    FieldTracks view changes blockAccessIndex' base now now := by
  have hnone : changes[blockAccessIndex']? = none := by
    refine Std.ExtTreeMap.getElem?_eq_none fun hmem => ?_
    exact absurd (h.le _ hmem) (UInt32.not_le.mpr hindex)
  refine ⟨fun j hj => UInt32.le_of_lt (UInt32.lt_of_le_of_lt (h.le j hj) hindex), ?_,
    fun _ => hnone, fun h => absurd rfl h⟩
  rw [erase_eq_self_of_getElem? hnone]
  exact h.lastOr_eq

/-- Changes that differ only at the position follow a field that is new only there. -/
private theorem FieldTracks.step {α β : Type} {view : α → β}
    {changes changes' : Std.ExtTreeMap BlockAccessIndex α} {blockAccessIndex : BlockAccessIndex}
    {base start now now' : β}
    -- The changes follow the field at the position.
    (h : FieldTracks view changes blockAccessIndex base start now)
    -- The new changes agree with them at every other position.
    (hother : ∀ j, j ≠ blockAccessIndex → changes'[j]? = changes[j]?)
    -- At the position, they hold no change when the field is back at its start.
    (hunchanged : now' = start → changes'[blockAccessIndex]? = none)
    -- Otherwise, they hold the new value of the field there.
    (hchanged : now' ≠ start → changes'[blockAccessIndex]?.map view = some now') :
    -- So the new changes follow the new value of the field.
    FieldTracks view changes' blockAccessIndex base start now' := by
  refine ⟨fun j hj => ?_, ?_, hunchanged, hchanged⟩
  · by_cases hji : j = blockAccessIndex
    · exact hji ▸ UInt32.le_refl _
    · refine h.le j (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr ?_)
      rw [← hother j hji]
      exact Std.ExtTreeMap.mem_iff_isSome_getElem?.mp hj
  · have : changes'.erase blockAccessIndex = changes.erase blockAccessIndex := by
      apply Std.ExtTreeMap.ext_getElem?
      intro j
      simp only [Std.ExtTreeMap.getElem?_erase, Std.compare_eq_iff_eq]
      split
      · rfl
      · exact hother j (Ne.symm ‹_›)
    rw [this]
    exact h.before

/-! ## The builder -/

/-- The builder follows each field of each account, from the block state `base` to `now`.

The balance and the nonce are followed as they are.

The code is followed by its hash.

The block state when the current position began is the start of the builder. -/
structure Tracks (b : AccessListBuilder) (base now : BlockState) : Prop where
  /-- The builder follows each balance. -/
  balance : ∀ address, FieldTracks id (b.balances address) b.blockAccessIndex
    ((TransactionState.ofBlock base).getAccount address).balance
    (b.positionStartAccount address).balance
      ((TransactionState.ofBlock now).getAccount address).balance
  /-- The builder follows each nonce. -/
  nonce : ∀ address, FieldTracks id (b.nonces address) b.blockAccessIndex
    ((TransactionState.ofBlock base).getAccount address).nonce
    (b.positionStartAccount address).nonce ((TransactionState.ofBlock now).getAccount address).nonce
  /-- The builder follows each code by its hash. -/
  code : ∀ address, FieldTracks keccak256 (b.codes address) b.blockAccessIndex
    ((TransactionState.ofBlock base).getAccount address).codeHash
    (b.positionStartAccount address).codeHash
    ((TransactionState.ofBlock now).getAccount address).codeHash
  /-- The builder follows each word of storage. -/
  storage : ∀ address key, FieldTracks id (b.slotChanges address key) b.blockAccessIndex
    ((TransactionState.ofBlock base).getStorage address key) (b.positionStartStorage address key)
    ((TransactionState.ofBlock now).getStorage address key)

/-- A builder at its start follows the block state that it starts from. -/
theorem Tracks.init (block : BlockState) : (init block).Tracks block block :=
  ⟨fun _ => FieldTracks.empty _ _ _, fun _ => FieldTracks.empty _ _ _,
    fun _ => FieldTracks.empty _ _ _, fun _ _ => FieldTracks.empty _ _ _⟩

/-- A builder that begins a later position from the present block state still follows it. -/
theorem Tracks.beginBlockAccessIndex {b : AccessListBuilder} {base now : BlockState}
    {blockAccessIndex : BlockAccessIndex}
    (h : b.Tracks base now) (hindex : b.blockAccessIndex < blockAccessIndex) :
    (b.beginBlockAccessIndex blockAccessIndex now).Tracks base now :=
  ⟨fun a => (h.balance a).begin hindex, fun a => (h.nonce a).begin hindex,
    fun a => (h.code a).begin hindex, fun a k => (h.storage a k).begin hindex⟩

/-- A builder follows a block state with the same accounts and storage as one it follows. -/
theorem Tracks.congr {b : AccessListBuilder} {base now now' : BlockState}
    (h : b.Tracks base now)
    (hacc : ∀ address, (TransactionState.ofBlock now').getAccount address =
      (TransactionState.ofBlock now).getAccount address)
    (hsto : ∀ address key, (TransactionState.ofBlock now').getStorage address key =
      (TransactionState.ofBlock now).getStorage address key) :
    b.Tracks base now' :=
  ⟨fun a => by rw [hacc a]; exact h.balance a, fun a => by rw [hacc a]; exact h.nonce a,
    fun a => by rw [hacc a]; exact h.code a, fun a k => by rw [hsto a k]; exact h.storage a k⟩

/-! ## One call -/

/-- Changes equal at every position follow the same field, now at the same value. -/
private theorem FieldTracks.congr {α β : Type} {view : α → β}
    {changes changes' : Std.ExtTreeMap BlockAccessIndex α} {blockAccessIndex : BlockAccessIndex}
      {base start now : β}
    (h : FieldTracks view changes blockAccessIndex base start now)
    (hchanges : ∀ j : BlockAccessIndex, changes'[j]? = changes[j]?) :
    FieldTracks view changes' blockAccessIndex base start now := by
  rw [Std.ExtTreeMap.ext_getElem? hchanges]
  exact h

/-- Changes that hold the new value at the position, when it differs, follow the field there. -/
theorem FieldTracks.write {α β : Type} [DecidableEq β] {view : α → β}
    {changes changes' : Std.ExtTreeMap BlockAccessIndex α} {blockAccessIndex : BlockAccessIndex}
      {base start now : β}
    (h : FieldTracks view changes blockAccessIndex base start now) (after : β)
    (hother : ∀ j, j ≠ blockAccessIndex → changes'[j]? = changes[j]?)
    (hat : changes'[blockAccessIndex]?.map view = if start ≠ after then some after else none) :
    FieldTracks view changes' blockAccessIndex base start after := by
  refine h.step hother (fun he => ?_) (fun hne => ?_)
  · simp only [he, ne_eq, not_true_eq_false, ↓reduceIte] at hat
    exact Option.map_eq_none_iff.mp hat
  · simp [hat, Ne.symm hne]

/-- A field of the record of an account, read at a position. -/
private theorem getElem?_field {β : Type} (b : AccessListBuilder) (address : Address)
    (get : AccountRecord → Std.ExtTreeMap BlockAccessIndex β) (j : BlockAccessIndex) :
    ((b.accounts[address]?.map get).getD ∅)[j]? =
      b.accounts[address]?.bind fun r => (get r)[j]? := by
  cases b.accounts[address]? <;> simp

/-- The changes of a key of an account, read at a position. -/
private theorem getElem?_slotChanges (b : AccessListBuilder) (address : Address)
    (key : Bytes32) (j : BlockAccessIndex) :
    (b.slotChanges address key)[j]? =
      b.accounts[address]?.bind fun r => (r.storageChanges.getD key ∅)[j]? := by
  rw [← bind_storageChanges_getD, slotChanges]
  cases b.accounts[address]?.bind fun r => r.storageChanges[key]? <;> simp

/-- An account write keeps the position of the builder and its start state. -/
private theorem accountWrite_position {b c c' : AccessListBuilder} {tx : TransactionState}
    {x : Address × Option Account}
      (hc : c.blockAccessIndex = b.blockAccessIndex ∧ c.positionStartState = b.positionStartState)
    (h : c.recordAccountWrite tx x.1 x.2 = .ok c') : c'.blockAccessIndex = b.blockAccessIndex ∧
      c'.positionStartState = b.positionStartState :=
  ⟨(recordAccountWrite_position h).1.trans hc.1, (recordAccountWrite_position h).2.trans hc.2⟩

/-- Split a successful record into folds, with the position and start state before each write. -/
private theorem recordCall_eq
    -- The builders before and after the record, and the call.
    {b b' : AccessListBuilder} {tx : TransactionState}
    -- Recording the call `tx` in `b` succeeds and gives `b'`.
    (h : b.recordCall tx = .ok b') :
    -- There are a builder `b₂` after the reads and a builder `b₃` after the account writes.
    ∃ b₂ b₃ : AccessListBuilder,
      -- Each value of a builder that the records of reads keep is the same on `b₂` as on `b`.
      (∀ {γ : Type} (g : AccessListBuilder → γ),
        -- Recording an account with no change keeps the value.
        (∀ c a, g (c.modifyRecord a id) = g c) →
        -- Adding storage keys to the reads of an account keeps the value.
        (∀ c a (keys : List Bytes32), g (c.modifyRecord a fun r =>
          { r with storageReads := r.storageReads.insertMany keys }) = g c) →
        -- Then the value is the same on `b₂` and on `b`.
        g b₂ = g b) ∧
      -- The account writes of the call, recorded in order from `b₂`, give `b₃`.
      tx.accountWrites.toList.foldlM (fun c x => c.recordAccountWrite tx x.1 x.2) b₂ = .ok b₃ ∧
      -- The builder `b₂` has the position and the start state of `b`.
      (b₂.blockAccessIndex = b.blockAccessIndex ∧ b₂.positionStartState = b.positionStartState) ∧
      -- The builder `b₃` has the position and the start state of `b`.
      (b₃.blockAccessIndex = b.blockAccessIndex ∧ b₃.positionStartState = b.positionStartState) ∧
      -- The builder `b'` is the storage writes of the call, recorded in order from `b₃`.
      b' = tx.storageWrites.toList.foldl
        (fun c x => x.2.toList.foldl (fun c y => c.recordStorageWrite x.1 y.1 y.2) c) b₃ := by
  unfold recordCall at h
  obtain ⟨b₃, h₃, h⟩ := bind_ok_iff.mp h
  cases h
  rw [Std.ExtTreeMap.foldlM_eq_foldlM_toList] at h₃
  refine ⟨_, b₃, (fun hkeep => ⟨hkeep, h₃, ?_⟩) ?_⟩
  · intro γ g h₁ h₂
    rw [Std.ExtTreeMap.foldl_eq_foldl_toList, Std.ExtTreeSet.foldl_eq_foldl_toList]
    refine List.foldlRecOn _ _ (motive := fun c => g c = g b) ?_
      fun c hc (x : Address × Std.ExtTreeSet Bytes32) _ => (h₂ c x.1 x.2.toList).trans hc
    exact List.foldlRecOn _ _ (motive := fun c => g c = g b) rfl fun c hc x _ => (h₁ c x).trans hc
  · have hP₂ :=
      Prod.mk.inj (hkeep (fun c => (c.blockAccessIndex,
        c.positionStartState)) (fun _ _ => rfl) (fun _ _ _ => rfl))
    have hP₃ :=
      foldlM_ok_invariant (fun c : AccessListBuilder => c.blockAccessIndex = b.blockAccessIndex ∧
        c.positionStartState = b.positionStartState)
        (fun _ _ _ => accountWrite_position) hP₂ h₃
    exact ⟨hP₂, hP₃, by simp only [Std.ExtTreeMap.foldl_eq_foldl_toList]⟩

/-- The storage writes of a call keep every value that each storage write keeps. -/
private theorem storageWrites_keep {γ : Type} (tx : TransactionState) (c : AccessListBuilder)
    (g : AccessListBuilder → γ) (hg : ∀ d a k v, g (d.recordStorageWrite a k v) = g d) :
    g (tx.storageWrites.toList.foldl
      (fun c x => x.2.toList.foldl (fun c y => c.recordStorageWrite x.1 y.1 y.2) c) c) = g c :=
  List.foldlRecOn _ _ (motive := fun d => g d = g c) rfl fun d hd x _ =>
    (List.foldlRecOn _ _ (motive := fun e => g e = g d) rfl fun e he y _ =>
      (hg e x.1 y.1 y.2).trans he).trans hd

/-- The storage writes of a call record each written word at its key, and nothing else. -/
private theorem storageWrites_slot
    -- The call, the builder, an address, a key and a position.
    (tx : TransactionState) (c : AccessListBuilder)
    (a : Address) (k : Bytes32) (j : BlockAccessIndex) :
    -- Take the change of key `k` of `a` at `j` after the storage writes of the call, from `c`.
    ((tx.storageWrites.toList.foldl
        (fun c x => x.2.toList.foldl (fun c y => c.recordStorageWrite x.1 y.1 y.2) c)
        c).accounts[a]?.bind fun r => (r.storageChanges.getD k ∅)[j]?) =
      -- It depends on the word that the call wrote at `k` of `a`, as follows.
      match tx.storageWrites.slot a k with
      -- With a word `v`, the position of `c` holds `v` if it differs from the start word, or none.
      | some v => if j = c.blockAccessIndex then
        (if c.positionStartStorage a k ≠ v then some v else none)
        -- At any other position it is the change in `c`.
        else c.accounts[a]?.bind fun r => (r.storageChanges.getD k ∅)[j]?
      -- With no write at `k`, it is the change in `c`.
      | none => c.accounts[a]?.bind fun r => (r.storageChanges.getD k ∅)[j]? := by
  let P : AccessListBuilder → Prop :=
    fun d => d.blockAccessIndex = c.blockAccessIndex ∧ d.positionStartState = c.positionStartState
  let g : AccessListBuilder → Option U256 :=
    fun d => d.accounts[a]?.bind fun r => (r.storageChanges.getD k ∅)[j]?
  let H : Bytes32 × U256 → Option U256 → Option U256 := fun y old =>
    if j = c.blockAccessIndex then
      (if c.positionStartStorage a k ≠ y.2 then some y.2 else none) else old
  have hstep : ∀ d (address : Address) (y : Bytes32 × U256), P d →
      P (d.recordStorageWrite address y.1 y.2) := fun d address y hd =>
    ⟨(recordStorageWrite_position d address y.1 y.2).1.trans hd.1,
      (recordStorageWrite_position d address y.1 y.2).2.trans hd.2⟩
  have inner : ∀ slots : Std.ExtTreeMap Bytes32 U256, ∀ d, P d →
      ((∀ y ∈ slots.toList, y.1 ≠ k) →
        g (slots.toList.foldl (fun c y => c.recordStorageWrite a y.1 y.2) d) = g d) ∧
      (∀ y ∈ slots.toList, y.1 = k →
        g (slots.toList.foldl (fun c y => c.recordStorageWrite a y.1 y.2) d) = H y (g d)) := by
    intro slots d hd
    refine (foldl_pointwise (fun c y => c.recordStorageWrite a y.1 y.2) P g Prod.fst k H
      (Std.ExtTreeMap.map_fst_toList_eq_keys (t := slots) ▸ slots.nodup_keys)
      (fun y _ e he => hstep e a y he) (fun y _ e _ hne => ?_) (fun y _ e he hy => ?_) hd).2
    · simp only [g]
      rw [recordStorageWrite_slot, ite_eq_right_of_eq_false _ _ (eq_false fun h => hne h.2.1.symm)]
    · simp only [g, H]
      rw [recordStorageWrite_slot, he.1, hy]
      unfold positionStartStorage
      rw [he.2]
      simp
  have outer := foldl_pointwise
    (fun c x => x.2.toList.foldl (fun c y => c.recordStorageWrite x.1 y.1 y.2) c) P g Prod.fst a
    (fun x old => match x.2[k]? with
      | some v => H (k, v) old
      | none => old)
    (Std.ExtTreeMap.map_fst_toList_eq_keys (t := tx.storageWrites) ▸ tx.storageWrites.nodup_keys)
    (fun x _ d hd => List.foldlRecOn _ _ hd fun e he y _ => hstep e x.1 y he)
    (fun x _ d _ hne => List.foldlRecOn _ _ (motive := fun e => g e = g d) rfl fun e he y _ => by
      simp only [g] at he ⊢
      rw [recordStorageWrite_slot,
        ite_eq_right_of_eq_false _ _ (eq_false fun h => hne h.1.symm)]
      exact he)
    (fun x _ d hd hx => by
      obtain ⟨x, slots⟩ := x
      dsimp only at hx
      subst hx
      dsimp only
      cases hk : slots[k]? with
      | some v =>
        exact (inner slots d hd).2 (k, v)
          (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hk) rfl
      | none =>
        refine (inner slots d hd).1 fun y hy hyk => ?_
        rw [← hyk, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hy] at hk
        cases hk)
    (b := c) ⟨rfl, rfl⟩
  simp only [State.StorageMap.slot]
  cases hw : tx.storageWrites[a]? with
  | none =>
    refine outer.2.1 fun x hx hxa => ?_
    rw [← hxa, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hx] at hw
    cases hw
  | some slots =>
    refine (outer.2.2 (a, slots)
      (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hw) rfl).trans ?_
    simp only [Option.bind_some]
    cases slots[k]? <;> rfl

/-- Recording a call sets a field of each account that it wrote, at the position of the builder.

It keeps every other change of the field. -/
private theorem recordCall_field
    -- The type of the field, the builders before and after the record, and the call.
    {β : Type} {b b' : AccessListBuilder} {tx : TransactionState}
    -- Recording the call `tx` in `b` succeeds and gives `b'`.
    (hrecord : b.recordCall tx = .ok b')
    -- A field `get` of a record, by position; the empty record has no value of it.
    (get : AccountRecord → Std.ExtTreeMap BlockAccessIndex β) (hempty : get {} = ∅)
    -- The field lies outside the storage.
    (hget : ∀ r s c, get { r with storageChanges := s, storageReads := c } = get r)
    -- The value `V` that an account write gives the field.
    (V : Address → Option Account → Option β)
    -- One account write with the position and start of `b` sets the field as follows.
    (hat : ∀ (c c' : AccessListBuilder) (a : Address) (w : Option Account),
      c.blockAccessIndex = b.blockAccessIndex → c.positionStartState = b.positionStartState →
      c.recordAccountWrite tx a w = .ok c' → ∀ j,
        -- At the position of `b` the field is `V a w`; elsewhere it stays as it was.
        (c'.accounts[a]?.bind fun r => (get r)[j]?) =
          if j = b.blockAccessIndex then V a w else c.accounts[a]?.bind fun r => (get r)[j]?)
    -- An address and a position.
    (a : Address) (j : BlockAccessIndex) :
    -- The field of `a` at `j` in `b'` depends on the write of `a` in the call, as follows.
    ((b'.accounts[a]?.map get).getD ∅)[j]? =
      match tx.accountWrites[a]? with
      -- With a write `w` of `a`, it is `V a w` at the position of `b`, and is as in `b` elsewhere.
      | some w => if j = b.blockAccessIndex then V a w else ((b.accounts[a]?.map get).getD ∅)[j]?
      -- With no write of `a`, it is the field of `a` at `j` in `b`.
      | none => ((b.accounts[a]?.map get).getD ∅)[j]? := by
  obtain ⟨b₂, b₃, hkeep, h₃, hP₂, -, hb'⟩ := recordCall_eq hrecord
  -- The reads and the storage writes keep the field.
  rw [getElem?_field, getElem?_field, hb',
    storageWrites_keep tx b₃ (fun c => c.accounts[a]?.bind fun r => (get r)[j]?)
      (fun d a' k v => recordStorageWrite_keep d a' a k v get hget hempty j),
    ← hkeep (fun c => c.accounts[a]?.bind fun r => (get r)[j]?)
      (fun c a' => modifyRecord_id_at c a' a get hempty j)
      (fun c a' _ => modifyRecord_at_of_get c a' a _ get
        (fun r => hget r r.storageChanges _) hempty j)]
  have point := foldlM_ok_pointwise
    (fun c => c.blockAccessIndex = b.blockAccessIndex ∧ c.positionStartState = b.positionStartState)
    (fun c => c.accounts[a]?.bind fun r => (get r)[j]?) Prod.fst a
    (fun x old => if j = b.blockAccessIndex then V a x.2 else old)
    (Std.ExtTreeMap.map_fst_toList_eq_keys (t := tx.accountWrites) ▸ tx.accountWrites.nodup_keys)
    (fun _ _ c c' hc h => ⟨(recordAccountWrite_position h).1.trans hc.1,
      (recordAccountWrite_position h).2.trans hc.2⟩)
    (fun _ _ c c' _ h hne => by simp only [recordAccountWrite_ne h hne])
    (fun x _ c c' hc h hx => by
      obtain ⟨x, w⟩ := x
      dsimp only at hx h ⊢
      subst hx
      exact hat c c' x w hc.1 hc.2 h j)
    hP₂ h₃
  cases hw : tx.accountWrites[a]? with
  | none =>
    refine point.2.1 fun x hx hxa => ?_
    rw [← hxa, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hx] at hw
    cases hw
  | some w =>
    exact point.2.2 (a, w) (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hw) rfl

/-- Recording a call sets the nonce change of each account it wrote, at the builder's position.

The change is cleared when the nonce written equals the nonce at the start of the position.

It keeps every other nonce change. -/
theorem recordCall_nonces {b b' : AccessListBuilder} {tx : TransactionState}
    -- Recording the call `tx` in `b` succeeds and gives `b'`.
    (hrecord : b.recordCall tx = .ok b')
    -- An address and a position.
    (a : Address) (j : BlockAccessIndex) :
    -- The nonce change of `a` at `j` in `b'` depends on what the call wrote at `a`.
    (b'.nonces a)[j]? =
      match tx.accountWrites[a]? with
      -- With a write, the position of `b` holds the nonce written, if it differs from the start.
      | some w => if j = b.blockAccessIndex then
        (if (b.positionStartAccount a).nonce ≠ (w.getD EMPTY_ACCOUNT).nonce then
          some (w.getD EMPTY_ACCOUNT).nonce else none)
        -- At any other position it is the change in `b`.
        else (b.nonces a)[j]?
      -- With no write of `a`, it is the change in `b`.
      | none => (b.nonces a)[j]? :=
  recordCall_field hrecord (·.nonceChanges) rfl (fun _ _ _ => rfl)
    (fun a w => if (b.positionStartAccount a).nonce ≠ (w.getD EMPTY_ACCOUNT).nonce then
      some (w.getD EMPTY_ACCOUNT).nonce else none)
    (fun c c' a w hi hs h j => by
      simp only [recordAccountWrite_nonce_at h j, hi]
      unfold positionStartAccount
      rw [hs]) a j

/-- Recording a call sets the balance change of each account it wrote, at the builder's position.

The change is cleared when the balance written equals the balance at the start of the position.

It keeps every other balance change. -/
theorem recordCall_balances {b b' : AccessListBuilder} {tx : TransactionState}
    -- Recording the call `tx` in `b` succeeds and gives `b'`.
    (hrecord : b.recordCall tx = .ok b')
    -- An address and a position.
    (a : Address) (j : BlockAccessIndex) :
    -- The balance change of `a` at `j` in `b'` depends on what the call wrote at `a`.
    (b'.balances a)[j]? = match tx.accountWrites[a]? with
      -- With a write, the position of `b` holds the balance written, if it differs from the start.
      | some w => if j = b.blockAccessIndex then
          (if (b.positionStartAccount a).balance ≠ (w.getD EMPTY_ACCOUNT).balance then
            some (w.getD EMPTY_ACCOUNT).balance else none)
          -- At any other position it is the change in `b`.
          else (b.balances a)[j]?
      -- With no write of `a`, it is the change in `b`.
      | none => (b.balances a)[j]? :=
  recordCall_field hrecord (·.balanceChanges) rfl (fun _ _ _ => rfl)
    (fun a w => if (b.positionStartAccount a).balance ≠ (w.getD EMPTY_ACCOUNT).balance then
      some (w.getD EMPTY_ACCOUNT).balance else none)
    (fun c c' a w hi hs h j => by
      simp only [recordAccountWrite_balance_at h j, hi]
      unfold positionStartAccount
      rw [hs]) a j

/-- Recording a call sets the code change of each account it wrote, at the builder's position.

The code has changed when its hash differs from the hash at the start of the position.

Otherwise the change there is cleared, and every other code change is kept. -/
theorem recordCall_codes {b b' : AccessListBuilder} {tx : TransactionState}
    -- Recording the call `tx` in `b` succeeds and gives `b'`.
    (hrecord : b.recordCall tx = .ok b')
    -- An address and a position.
    (a : Address) (j : BlockAccessIndex) :
    -- The code change of `a` at `j` in `b'` depends on what the call wrote at `a`.
    (b'.codes a)[j]? = match tx.accountWrites[a]? with
      -- With a write whose code hash differs from the start, the position of `b` holds its code.
      | some w => if j = b.blockAccessIndex then
          (if (b.positionStartAccount a).codeHash ≠ (w.getD EMPTY_ACCOUNT).codeHash then
            (tx.getCode (w.getD EMPTY_ACCOUNT).codeHash).toOption else none)
          -- At any other position it is the change in `b`.
          else (b.codes a)[j]?
      -- With no write of `a`, it is the change in `b`.
      | none => (b.codes a)[j]? :=
  recordCall_field hrecord (·.codeChanges) rfl (fun _ _ _ => rfl)
    (fun a w => if (b.positionStartAccount a).codeHash ≠ (w.getD EMPTY_ACCOUNT).codeHash then
      (tx.getCode (w.getD EMPTY_ACCOUNT).codeHash).toOption else none)
    (fun c c' a w hi hs h j => by
      simp only [recordAccountWrite_code_at h j, hi]
      unfold positionStartAccount
      rw [hs]) a j

/-- After a call joins the block, a written account reads as the call left it. -/
private theorem getAccount_incorporate_some {tx : TransactionState} {address : Address}
    {written : Option Account} (hw : tx.accountWrites[address]? = some written) :
    (TransactionState.ofBlock tx.incorporateTxIntoBlock.blockState).getAccount address =
      written.getD EMPTY_ACCOUNT := by
  show tx.incorporateTxIntoBlock.getAccount address = _
  unfold TransactionState.getAccount
  rw [TransactionState.getAccountOptional_incorporateTxIntoBlock]
  simp [TransactionState.getAccountOptional, hw]

/-- After a call joins the block, an account it did not write reads as in its block. -/
private theorem getAccount_incorporate_none {tx : TransactionState} {address : Address}
    (hw : tx.accountWrites[address]? = none) :
    (TransactionState.ofBlock tx.incorporateTxIntoBlock.blockState).getAccount address =
      (TransactionState.ofBlock tx.blockState).getAccount address := by
  show tx.incorporateTxIntoBlock.getAccount address = _
  unfold TransactionState.getAccount
  rw [TransactionState.getAccountOptional_incorporateTxIntoBlock]
  simp [TransactionState.getAccountOptional, TransactionState.ofBlock, hw]

/-- Recording a call keeps the position of the builder and its start state. -/
theorem recordCall_position {b b' : AccessListBuilder} {tx : TransactionState}
    (h : b.recordCall tx = .ok b') : b'.blockAccessIndex = b.blockAccessIndex ∧
      b'.positionStartState = b.positionStartState := by
  obtain ⟨_, b₃, _, _, _, hP₃, hb'⟩ := recordCall_eq h
  have := storageWrites_keep tx b₃ (fun c => (c.blockAccessIndex, c.positionStartState))
    (fun d a k v => Prod.ext (recordStorageWrite_position d a k v).1
      (recordStorageWrite_position d a k v).2)
  rw [← hb'] at this
  exact ⟨(Prod.mk.inj this).1.trans hP₃.1, (Prod.mk.inj this).2.trans hP₃.2⟩

/-- Recording a call sets the changes of a key at the position of the builder, and keeps the rest.

At the position, the change is the word that the call wrote there, if it differs from the start. -/
theorem recordCall_slotChanges {b b' : AccessListBuilder} {tx : TransactionState}
    -- Recording the call `tx` in `b` succeeds and gives `b'`.
    (hrecord : b.recordCall tx = .ok b')
    -- An address, a key and a position.
    (a : Address) (k : Bytes32) (j : BlockAccessIndex) :
    -- The change of key `k` of `a` at `j` in `b'` depends on the word that the call wrote there.
    (b'.slotChanges a k)[j]? =
      match tx.storageWrites.slot a k with
      -- With a word `v`, the position of `b` holds `v` if it differs from the start word.
      | some v => if j = b.blockAccessIndex then
        (if b.positionStartStorage a k ≠ v then some v else none)
        -- At any other position it is the change in `b`.
        else (b.slotChanges a k)[j]?
      -- With no write at `k`, it is the change in `b`.
      | none => (b.slotChanges a k)[j]? := by
  obtain ⟨b₂, b₃, hkeep, h₃, -, hP₃, hb'⟩ := recordCall_eq hrecord
  have h3 := foldlM_ok_rel (fun x y : AccessListBuilder =>
      (y.accounts[a]?.bind fun r => (r.storageChanges.getD k ∅)[j]?) =
        x.accounts[a]?.bind fun r => (r.storageChanges.getD k ∅)[j]?)
    (fun _ => rfl) (fun one two => two.trans one) (fun _ _ _ h => recordAccountWrite_slot h a k j)
    h₃
  have h2 := hkeep
    (fun c => c.accounts[a]?.bind fun r => (r.storageChanges.getD k ∅)[j]?)
    (fun c a' => modifyRecord_id_at c a' a (fun r => r.storageChanges.getD k ∅) (by simp) j)
    (fun c a' keys => modifyRecord_at_of_get c a' a
      (fun r => { r with storageReads := r.storageReads.insertMany keys })
      (fun r => r.storageChanges.getD k ∅) (fun _ => rfl) (by simp) j)
  rw [getElem?_slotChanges, getElem?_slotChanges, hb', storageWrites_slot, hP₃.1]
  unfold positionStartStorage
  rw [hP₃.2, h3, h2]
  rfl

/-- A builder that records a call it can follow then follows the block state after the call. -/
theorem Tracks.recordCall {b b' : AccessListBuilder} {base block : BlockState}
    {tx : TransactionState} (h : b.Tracks base block) (hfollow : Followable block tx)
    (hrecord : b.recordCall tx = .ok b') :
    b'.Tracks base tx.incorporateTxIntoBlock.blockState := by
  obtain ⟨_, _, -, h₃, hP₂, -, -⟩ := recordCall_eq hrecord
  have hidx := recordCall_position hrecord
  -- Only the storage writes change the storage changes.
  have hslot := recordCall_slotChanges hrecord
  -- A field of an account follows the block, given what the call records for it.
  have hfield : ∀ {β γ : Type} [DecidableEq γ] (view : β → γ)
      {changes changes' : Std.ExtTreeMap BlockAccessIndex β} (F : Account → γ)
      (V : Option Account → Option β) (a : Address) (old : γ),
      (∀ j, changes'[j]? = match tx.accountWrites[a]? with
        | some w => if j = b.blockAccessIndex then V w else changes[j]?
        | none => changes[j]?) →
      (∀ w, tx.accountWrites[a]? = some w → (V w).map view =
        if F (b.positionStartAccount a) ≠ F (w.getD EMPTY_ACCOUNT) then some (F
          (w.getD EMPTY_ACCOUNT))
        else none) →
      FieldTracks view changes b.blockAccessIndex old (F (b.positionStartAccount a))
        (F ((TransactionState.ofBlock block).getAccount a)) →
      FieldTracks view changes' b.blockAccessIndex old (F (b.positionStartAccount a))
        (F ((TransactionState.ofBlock tx.incorporateTxIntoBlock.blockState).getAccount a)) := by
    intro β γ _ view changes changes' F V a old hdata hV ht
    cases hw : tx.accountWrites[a]? with
    | none =>
      rw [getAccount_incorporate_none hw, hfollow.blockState]
      exact ht.congr fun j => by simp only [hdata, hw]
    | some w =>
      rw [getAccount_incorporate_some hw]
      refine ht.write _ (fun j hj => ?_) ?_
      · simp only [hdata, hw, hj, ↓reduceIte]
      · simp only [hdata, hw, ↓reduceIte]
        exact hV w hw
  refine ⟨fun a => ?_, fun a => ?_, fun a => ?_, fun a k => ?_⟩
  · -- The balance.
    simp only [hidx.1, positionStartAccount, hidx.2]
    exact hfield id (·.balance) _ a _ (recordCall_balances hrecord a) (fun _ _ => by simp)
      (h.balance a)
  · -- The nonce.
    simp only [hidx.1, positionStartAccount, hidx.2]
    exact hfield id (·.nonce) _ a _ (recordCall_nonces hrecord a) (fun _ _ => by simp) (h.nonce a)
  · -- The code, by its hash.
    simp only [hidx.1, positionStartAccount, hidx.2]
    refine hfield keccak256 (·.codeHash) _ a _ (recordCall_codes hrecord a) (fun w hw => ?_)
      (h.code a)
    · by_cases hc : (b.positionStartAccount a).codeHash ≠ (w.getD EMPTY_ACCOUNT).codeHash
      · -- The write ran, so it found the code, whose hash is the new code hash.
        obtain ⟨i, hi, hx⟩ :=
          List.getElem_of_mem (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hw)
        obtain ⟨c, c', hc₁, hstep, -⟩ := (foldlM_ok_steps (fun _ _ => True)
          (fun _ => trivial) (fun _ _ => trivial) (fun _ _ _ _ => trivial) h₃).2 i hi
        have hc' := foldlM_ok_invariant _ (fun _ _ _ => accountWrite_position) hP₂ hc₁
        simp only [hx] at hstep
        obtain ⟨code, hcode⟩ := recordAccountWrite_getCode hstep
          (by simpa only [positionStartAccount, hc'.2] using hc)
        have hcode' : tx.getCode (w.getD EMPTY_ACCOUNT).codeHash = .ok code := hcode
        rw [hcode']
        -- The two conditions agree; the hash type differs only by its name.
        split <;> split <;>
          first
          | exact congrArg some (hfollow.code a w code hw hcode')
          | exact absurd hc ‹_›
      · simp only [hc, ↓reduceIte, Option.map_none]
        split
        · exact absurd ‹_› hc
        · rfl
  · -- The word at a key.
    simp only [hidx.1, positionStartStorage, hidx.2]
    have hnow : (TransactionState.ofBlock tx.incorporateTxIntoBlock.blockState).getStorage a k =
        tx.getStorage a k := TransactionState.getStorage_incorporateTxIntoBlock tx a k
    cases hs : tx.storageWrites.slot a k with
    | none =>
      rw [hnow, hfollow.storage a k hs]
      exact (h.storage a k).congr fun j => by simp only [hslot, hs]
    | some v =>
      have hv : tx.getStorage a k = v := by
        unfold TransactionState.getStorage
        rw [hs]
      rw [hnow, hv]
      refine (h.storage a k).write v (fun j hj => ?_) ?_
      · simp only [hslot, hs, hj, ↓reduceIte]
      · simp [hslot, hs]

/-! ## The changes at earlier positions -/

/-- Two builders hold the same changes of each field at positions of at most `j`. -/
structure SameChangesThrough (j : BlockAccessIndex) (b c : AccessListBuilder) : Prop where
  /-- The same balance changes. -/
  balance : ∀ address k, k ≤ j → (b.balances address)[k]? = (c.balances address)[k]?
  /-- The same nonce changes. -/
  nonce : ∀ address k, k ≤ j → (b.nonces address)[k]? = (c.nonces address)[k]?
  /-- The same code changes. -/
  code : ∀ address k, k ≤ j → (b.codes address)[k]? = (c.codes address)[k]?
  /-- The same changes of each word of storage. -/
  storage : ∀ address key k, k ≤ j →
    (b.slotChanges address key)[k]? = (c.slotChanges address key)[k]?

/-- A builder holds its own changes at positions of at most `j`. -/
theorem SameChangesThrough.refl (j : BlockAccessIndex) (b : AccessListBuilder) :
    SameChangesThrough j b b :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- Holding the same changes at positions of at most `j` is transitive. -/
theorem SameChangesThrough.trans {j : BlockAccessIndex} {b c d : AccessListBuilder}
    (hbc : SameChangesThrough j b c) (hcd : SameChangesThrough j c d) : SameChangesThrough j b d :=
  ⟨fun a k hk => (hbc.balance a k hk).trans (hcd.balance a k hk),
    fun a k hk => (hbc.nonce a k hk).trans (hcd.nonce a k hk),
    fun a k hk => (hbc.code a k hk).trans (hcd.code a k hk),
    fun a key k hk => (hbc.storage a key k hk).trans (hcd.storage a key k hk)⟩

/-- Builders with the same changes up to `j` have the same changes up to an earlier position. -/
theorem SameChangesThrough.mono {i j : BlockAccessIndex} {b c : AccessListBuilder}
    (h : SameChangesThrough j b c) (hij : i ≤ j) : SameChangesThrough i b c :=
  ⟨fun a k hk => h.balance a k (UInt32.le_trans hk hij),
    fun a k hk => h.nonce a k (UInt32.le_trans hk hij),
    fun a k hk => h.code a k (UInt32.le_trans hk hij),
    fun a key k hk => h.storage a key k (UInt32.le_trans hk hij)⟩

/-- Builders with the same records hold the same changes. -/
theorem SameChangesThrough.of_accounts {b c : AccessListBuilder} (h : c.accounts = b.accounts)
    (j : BlockAccessIndex) : SameChangesThrough j b c := by
  constructor <;> intros <;> simp only [balances, nonces, codes, slotChanges, h]

/-- Recording a call at a position past `j` keeps every change at a position of at most `j`. -/
theorem recordCall_sameChangesThrough {b b' : AccessListBuilder} {tx : TransactionState}
    {j : BlockAccessIndex} (hrecord : b.recordCall tx = .ok b') (hj : j < b.blockAccessIndex) :
    SameChangesThrough j b' b := by
  have hne : ∀ k, k ≤ j → k ≠ b.blockAccessIndex := fun k hk heq =>
    absurd (UInt32.lt_of_le_of_lt hk hj) (heq ▸ UInt32.lt_irrefl _)
  refine ⟨fun a k hk => ?_, fun a k hk => ?_, fun a k hk => ?_, fun a key k hk => ?_⟩
  · rw [recordCall_balances hrecord]
    split <;> simp only [hne k hk, ↓reduceIte]
  · rw [recordCall_nonces hrecord]
    split <;> simp only [hne k hk, ↓reduceIte]
  · rw [recordCall_codes hrecord]
    split <;> simp only [hne k hk, ↓reduceIte]
  · rw [recordCall_slotChanges hrecord]
    split <;> simp only [hne k hk, ↓reduceIte]

/-- Starting a position keeps every change of the builder. -/
theorem sameChangesThrough_beginBlockAccessIndex (j : BlockAccessIndex) (b : AccessListBuilder)
    (blockAccessIndex : BlockAccessIndex) (positionStartState : BlockState) :
    SameChangesThrough j (b.beginBlockAccessIndex blockAccessIndex positionStartState) b :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

/-! ## The list -/

/-- A map with no entry lists nothing. -/
private theorem toList_empty {α : Type} : (∅ : Std.ExtTreeMap BlockAccessIndex α).toList = [] :=
  Std.ExtTreeMap.toList_eq_nil_iff.mpr rfl

/-- The entry of an account in the built list comes from its record, if it has one. -/
private theorem entry?_build (b : AccessListBuilder) (address : Address) :
    b.build.entry? address = b.accounts[address]?.map (AccountRecord.toChanges address) := by
  cases hr : b.accounts[address]? with
  | none =>
    simp only [Option.map_none, BlockAccessList.entry?]
    rw [List.find?_eq_none]
    intro e he heq
    obtain ⟨a, r, ha, rfl⟩ := mem_build_iff.mp he
    replace heq : a = address := of_decide_eq_true heq
    subst heq
    simp_all
  | some r =>
    simp only [Option.map_some, BlockAccessList.entry?]
    cases hf : b.build.find? (·.address = address) with
    | none =>
      rw [List.find?_eq_none] at hf
      exact absurd (by simp [AccountRecord.toChanges]) (hf _ (toChanges_mem_build hr))
    | some e =>
      have hp := List.find?_some hf
      obtain ⟨a, r', ha, rfl⟩ := mem_build_iff.mp (List.mem_of_find?_eq_some hf)
      replace hp : a = address := of_decide_eq_true hp
      subst hp
      rw [hr] at ha
      cases ha
      rfl

/-- The changes of the slot of a key in the entry of a record are the changes of that key. -/
private theorem storage_find (r : AccountRecord) (address : Address) (key : Bytes32) :
    (((r.toChanges address).storageChanges.find? (·.slot = U256.fromBeBytes key)).bind
        (·.changes.getLast?)).map (·.value) =
      ((r.storageChanges.getD key ∅).toList.getLast?).map (·.2) := by
  cases hf : (r.toChanges address).storageChanges.find? (·.slot = U256.fromBeBytes key) with
  | some s =>
    have hp := List.find?_some hf
    have hs := List.mem_of_find?_eq_some hf
    simp only [AccountRecord.toChanges] at hs
    obtain ⟨⟨k, vs⟩, hmem, rfl⟩ := List.mem_map.mp (List.mem_mergeSort.mp hs)
    obtain ⟨hmem, -⟩ := List.mem_filter.mp hmem
    simp only [decide_eq_true_eq] at hp
    have hk := U256.fromBeBytes_injective hp
    subst hk
    rw [Std.ExtTreeMap.getD_eq_getD_getElem?,
      Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hmem]
    simp only [Option.bind_some, Option.getD_some, List.getLast?_map, Option.map_map]
    rfl
  | none =>
    rw [List.find?_eq_none] at hf
    simp only [Option.bind_none, Option.map_none, Std.ExtTreeMap.getD_eq_getD_getElem?]
    cases hk : r.storageChanges[key]? with
    | none => simp [toList_empty]
    | some vs =>
      cases he : vs.isEmpty
      · refine absurd (by simp) (hf ⟨U256.fromBeBytes key,
          vs.toList.map fun (blockAccessIndex, value) => ⟨blockAccessIndex, value⟩⟩ ?_)
        simp only [AccountRecord.toChanges]
        refine List.mem_mergeSort.mpr (List.mem_map.mpr ⟨(key, vs), ?_, rfl⟩)
        exact List.mem_filter.mpr
          ⟨Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hk, by simp [he]⟩
      · simp [Std.ExtTreeMap.isEmpty_iff.mp he, toList_empty]

/-- The list of a builder that follows a balance gives that balance as it is now.

With no balance change in the list, the balance is still `base`. -/
theorem FieldTracks.balance_build {b : AccessListBuilder} {address : Address}
    {base start now : U256}
    (h : FieldTracks id (b.balances address) b.blockAccessIndex base start now) :
    now = b.build.balanceAfter address base := by
  rw [← h.lastOr_eq]
  simp only [BlockAccessList.balanceAfter, entry?_build, balances, lastOr]
  cases b.accounts[address]? <;>
    simp [AccountRecord.toChanges, List.getLast?_map, toList_empty]
  rfl

/-- The list of a builder that follows the block gives each balance as it is now.

An account with no balance change in the list keeps its balance from `base`. -/
theorem Tracks.balance_build {b : AccessListBuilder} {base now : BlockState}
    (h : b.Tracks base now) (address : Address) :
    ((TransactionState.ofBlock now).getAccount address).balance =
      b.build.balanceAfter address
        ((TransactionState.ofBlock base).getAccount address).balance :=
  (h.balance address).balance_build

/-- The list of a builder that follows the block gives each nonce as it is now.

An account with no nonce change in the list keeps its nonce from `base`. -/
theorem Tracks.nonce_build {b : AccessListBuilder} {base now : BlockState}
    (h : b.Tracks base now) (address : Address) :
    ((TransactionState.ofBlock now).getAccount address).nonce =
      b.build.nonceAfter address ((TransactionState.ofBlock base).getAccount address).nonce := by
  rw [← (h.nonce address).lastOr_eq]
  simp only [BlockAccessList.nonceAfter, entry?_build, nonces, lastOr]
  cases b.accounts[address]? with
  | none => simp [toList_empty]
  | some r =>
    simp only [Option.map_some, Option.getD_some, Option.bind_some, AccountRecord.toChanges,
      List.getLast?_map, Option.map_map]
    cases r.nonceChanges.toList.getLast? <;> rfl

/-- The list of a builder that follows the block gives each code hash as it is now.

The list keeps code, not code hashes.

So the code hash is the Keccak-256 hash of the last code in the list.

An account with no code change in the list keeps its code hash from `base`. -/
theorem Tracks.codeHash_build {b : AccessListBuilder} {base now : BlockState}
    (h : b.Tracks base now) (address : Address) :
    ((TransactionState.ofBlock now).getAccount address).codeHash =
      b.build.codeHashAfter address
        ((TransactionState.ofBlock base).getAccount address).codeHash := by
  rw [← (h.code address).lastOr_eq]
  simp only [BlockAccessList.codeHashAfter, entry?_build, codes, lastOr]
  cases b.accounts[address]? <;>
    simp [AccountRecord.toChanges, List.getLast?_map, toList_empty] <;>
    rfl

/-- The list of a builder that follows the block gives each word of storage as it is now.

A key with no change in the list keeps its word from `base`. -/
theorem Tracks.storage_build {b : AccessListBuilder} {base now : BlockState}
    (h : b.Tracks base now) (address : Address) (key : Bytes32) :
    (TransactionState.ofBlock now).getStorage address key =
      b.build.storageAfter address key
        ((TransactionState.ofBlock base).getStorage address key) := by
  rw [← (h.storage address key).lastOr_eq]
  simp only [BlockAccessList.storageAfter, entry?_build, slotChanges, lastOr]
  cases b.accounts[address]? with
  | none => simp [toList_empty]
  | some r =>
    simp only [Option.map_some, Option.bind_some]
    rw [storage_find, Std.ExtTreeMap.getD_eq_getD_getElem?]
    cases (r.storageChanges[key]?.getD ∅).toList.getLast? <;> rfl

/-! ## The list up to a position -/

/-- The entry of an account in the list up to `j` is its entry, with only the changes up to `j`. -/
private theorem entry?_upTo (bal : BlockAccessList) (j : BlockAccessIndex) (address : Address) :
    (bal.upTo j).entry? address = (bal.entry? address).map fun e => { e with
      storageChanges := e.storageChanges.map fun s =>
        { s with changes := s.changes.filter (·.blockAccessIndex ≤ j) }
      balanceChanges := e.balanceChanges.filter (·.blockAccessIndex ≤ j)
      nonceChanges := e.nonceChanges.filter (·.blockAccessIndex ≤ j)
      codeChanges := e.codeChanges.filter (·.blockAccessIndex ≤ j) } := by
  simp only [BlockAccessList.upTo, BlockAccessList.entry?, List.find?_map]
  rfl

/-- The changes up to `j` are those of a map whose positions are at most `j`, where both agree. -/
private theorem filter_le_eq {α : Type} {changes changes' : Std.ExtTreeMap BlockAccessIndex α}
    {j : BlockAccessIndex} (hle : ∀ k ∈ changes, k ≤ j)
    (hsame : ∀ k, k ≤ j → changes'[k]? = changes[k]?) :
    changes'.filter (fun k _ => decide (k ≤ j)) = changes := by
  apply Std.ExtTreeMap.ext_getElem?
  intro k
  rw [Std.ExtTreeMap.getElem?_filter']
  by_cases hk : k ≤ j
  · simp only [hk, decide_true, hsame k hk]
    cases changes[k]? <;> rfl
  · have hnone : changes[k]? = none :=
      Std.ExtTreeMap.getElem?_eq_none fun hmem => hk (hle k hmem)
    simp [hk, hnone]

/-- The list up to `j` gives each balance as the last balance change up to `j`, or `base`. -/
private theorem balanceAfter_upTo_build (b : AccessListBuilder) (address : Address)
    (j : BlockAccessIndex) (base : U256) :
    (b.build.upTo j).balanceAfter address base =
      lastOr id ((b.balances address).filter fun k _ => decide (k ≤ j)) base := by
  simp only [BlockAccessList.balanceAfter, entry?_upTo, entry?_build, balances, lastOr]
  cases b.accounts[address]? <;>
    simp [AccountRecord.toChanges, List.getLast?_map, toList_empty, List.filter_map,
      Function.comp_def]

/-- The list up to `j` gives each nonce as the last nonce change up to `j`, or `base`. -/
private theorem nonceAfter_upTo_build (b : AccessListBuilder) (address : Address)
    (j : BlockAccessIndex) (base : UInt64) :
    (b.build.upTo j).nonceAfter address base =
      lastOr id ((b.nonces address).filter fun k _ => decide (k ≤ j)) base := by
  simp only [BlockAccessList.nonceAfter, entry?_upTo, entry?_build, nonces, lastOr]
  cases b.accounts[address]? with
  | none => simp [toList_empty]
  | some r =>
    simp only [Option.map_some, Option.getD_some, Option.bind_some, AccountRecord.toChanges,
      List.filter_map, Function.comp_def, List.getLast?_map, Option.map_map,
      Std.ExtTreeMap.toList_filter]
    cases (r.nonceChanges.toList.filter fun p => decide (p.1 ≤ j)).getLast? <;> rfl

/-- The list up to `j` gives each code hash as that of the last code change up to `j`, or `base`. -/
private theorem codeHashAfter_upTo_build (b : AccessListBuilder) (address : Address)
    (j : BlockAccessIndex) (base : Hash32) :
    (b.build.upTo j).codeHashAfter address base =
      lastOr keccak256 ((b.codes address).filter fun k _ => decide (k ≤ j)) base := by
  simp only [BlockAccessList.codeHashAfter, entry?_upTo, entry?_build, codes, lastOr]
  cases b.accounts[address]? <;>
    simp [AccountRecord.toChanges, List.getLast?_map, toList_empty, List.filter_map,
      Function.comp_def] <;>
    rfl

/-- The changes up to `j` of the slot of a key in the entry of a record are those of that key. -/
private theorem storage_find_upTo (r : AccountRecord) (address : Address) (key : Bytes32)
    (j : BlockAccessIndex) :
    ((((r.toChanges address).storageChanges.find? (·.slot = U256.fromBeBytes key)).map fun s =>
        { s with changes := s.changes.filter (·.blockAccessIndex ≤ j) }).bind
        (·.changes.getLast?)).map (·.value) =
      ((((r.storageChanges.getD key ∅).filter fun k _ => decide (k ≤ j)).toList.getLast?).map
        (·.2)) := by
  cases hf : (r.toChanges address).storageChanges.find? (·.slot = U256.fromBeBytes key) with
  | some s =>
    have hp := List.find?_some hf
    have hs := List.mem_of_find?_eq_some hf
    simp only [AccountRecord.toChanges] at hs
    obtain ⟨⟨k, vs⟩, hmem, rfl⟩ := List.mem_map.mp (List.mem_mergeSort.mp hs)
    obtain ⟨hmem, -⟩ := List.mem_filter.mp hmem
    simp only [decide_eq_true_eq] at hp
    have hk := U256.fromBeBytes_injective hp
    subst hk
    rw [Std.ExtTreeMap.getD_eq_getD_getElem?,
      Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hmem]
    simp only [Option.map_some, Option.bind_some, Option.getD_some, List.getLast?_map,
      Option.map_map, List.filter_map, Function.comp_def, Std.ExtTreeMap.toList_filter]
  | none =>
    rw [List.find?_eq_none] at hf
    simp only [Option.map_none, Option.bind_none, Std.ExtTreeMap.getD_eq_getD_getElem?]
    cases hk : r.storageChanges[key]? with
    | none => simp [toList_empty]
    | some vs =>
      cases he : vs.isEmpty
      · refine absurd (by simp) (hf ⟨U256.fromBeBytes key,
          vs.toList.map fun (blockAccessIndex, value) => ⟨blockAccessIndex, value⟩⟩ ?_)
        simp only [AccountRecord.toChanges]
        refine List.mem_mergeSort.mpr (List.mem_map.mpr ⟨(key, vs), ?_, rfl⟩)
        exact List.mem_filter.mpr
          ⟨Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hk, by simp [he]⟩
      · simp [Std.ExtTreeMap.isEmpty_iff.mp he, toList_empty]

/-- The list up to `j` gives each word of storage as its last change up to `j`, or `base`. -/
private theorem storageAfter_upTo_build (b : AccessListBuilder) (address : Address)
    (key : Bytes32) (j : BlockAccessIndex) (base : U256) :
    (b.build.upTo j).storageAfter address key base =
      lastOr id ((b.slotChanges address key).filter fun k _ => decide (k ≤ j)) base := by
  simp only [BlockAccessList.storageAfter, entry?_upTo, entry?_build, slotChanges, lastOr]
  cases b.accounts[address]? with
  | none => simp [toList_empty]
  | some r =>
    simp only [Option.map_some, Option.bind_some, List.find?_map, Function.comp_def]
    rw [storage_find_upTo, Std.ExtTreeMap.getD_eq_getD_getElem?]
    cases ((r.storageChanges[key]?.getD ∅).filter fun k _ => decide (k ≤ j)).toList.getLast? <;>
      rfl

/-- The list of `b` up to `j` gives each balance in `now`.

There, `c` follows the block from `base` to `now`, at a position of at most `j`.

And `b` holds the changes of `c` at positions of at most `j`. -/
theorem Tracks.balance_build_upTo {b c : AccessListBuilder} {base now : BlockState}
    {j : BlockAccessIndex} (h : c.Tracks base now) (hc : c.blockAccessIndex ≤ j)
    (hsame : SameChangesThrough j b c) (address : Address) :
    ((TransactionState.ofBlock now).getAccount address).balance =
      (b.build.upTo j).balanceAfter address
        ((TransactionState.ofBlock base).getAccount address).balance := by
  rw [balanceAfter_upTo_build, filter_le_eq (fun k hk => UInt32.le_trans
    ((h.balance address).le k hk) hc) (hsame.balance address)]
  exact (h.balance address).lastOr_eq.symm

/-- The list of `b` up to `j` gives each nonce in `now`.

There, `c` follows the block from `base` to `now`, at a position of at most `j`.

And `b` holds the changes of `c` at positions of at most `j`. -/
theorem Tracks.nonce_build_upTo {b c : AccessListBuilder} {base now : BlockState}
    {j : BlockAccessIndex} (h : c.Tracks base now) (hc : c.blockAccessIndex ≤ j)
    (hsame : SameChangesThrough j b c) (address : Address) :
    ((TransactionState.ofBlock now).getAccount address).nonce =
      (b.build.upTo j).nonceAfter address
        ((TransactionState.ofBlock base).getAccount address).nonce := by
  rw [nonceAfter_upTo_build, filter_le_eq (fun k hk => UInt32.le_trans
    ((h.nonce address).le k hk) hc) (hsame.nonce address)]
  exact (h.nonce address).lastOr_eq.symm

/-- The list of `b` up to `j` gives each code hash in `now`.

There, `c` follows the block from `base` to `now`, at a position of at most `j`.

And `b` holds the changes of `c` at positions of at most `j`. -/
theorem Tracks.codeHash_build_upTo {b c : AccessListBuilder} {base now : BlockState}
    {j : BlockAccessIndex} (h : c.Tracks base now) (hc : c.blockAccessIndex ≤ j)
    (hsame : SameChangesThrough j b c) (address : Address) :
    ((TransactionState.ofBlock now).getAccount address).codeHash =
      (b.build.upTo j).codeHashAfter address
        ((TransactionState.ofBlock base).getAccount address).codeHash := by
  rw [codeHashAfter_upTo_build, filter_le_eq (fun k hk => UInt32.le_trans
    ((h.code address).le k hk) hc) (hsame.code address)]
  exact (h.code address).lastOr_eq.symm

/-- The list of `b` up to `j` gives each word of storage in `now`.

There, `c` follows the block from `base` to `now`, at a position of at most `j`.

And `b` holds the changes of `c` at positions of at most `j`. -/
theorem Tracks.storage_build_upTo {b c : AccessListBuilder} {base now : BlockState}
    {j : BlockAccessIndex} (h : c.Tracks base now) (hc : c.blockAccessIndex ≤ j)
    (hsame : SameChangesThrough j b c) (address : Address) (key : Bytes32) :
    (TransactionState.ofBlock now).getStorage address key =
      (b.build.upTo j).storageAfter address key
        ((TransactionState.ofBlock base).getStorage address key) := by
  rw [storageAfter_upTo_build, filter_le_eq (fun k hk => UInt32.le_trans
    ((h.storage address key).le k hk) hc) (hsame.storage address key)]
  exact (h.storage address key).lastOr_eq.symm

end AccessListBuilder

end EthLib.Execution.Blocks
