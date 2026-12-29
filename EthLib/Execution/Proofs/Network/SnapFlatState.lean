module

public import EthLib.Execution.Network.SnapFlatState
public import EthLib.Execution.Network.SnapSync
public import EthLib.Execution.Proofs.Network.SnapFlatRange
public import EthLib.Execution.Proofs.Trie.Binding
import Mathlib.Data.List.Induction
import EthLib.Base.Proofs.ExtTreeMap
import EthLib.Execution.Proofs.Network.SnapSync
import EthLib.Execution.Proofs.State.Root
import EthLib.Execution.Proofs.State.Tracker
import EthLib.Execution.Proofs.Trie.Total
import EthLib.Serialization.Proofs.Rlp.Scalar

/-!
# Proofs: downloads, block access lists and the state root on a flat state

For inputs keyed by address, lists, downloads and roots agree before and after hashing the keys.

The only other case is a Keccak-256 collision of two addresses, or of two slot keys of one address.

The search reads the addresses of the initial state, the downloaded parts and the lists.

At each address, it reads the slot keys of all these states and those that the lists write.

See Synchronization Algorithm in [EIP-8189][eip8189] (steps 3 to 7) and [snap][snap] (2 to 5).

[eip8189]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8189.md#synchronization-algorithm
[snap]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/snap.md#synchronization-algorithm
-/

@[expose] public section

namespace EthLib.Execution.Network

open EthLib.Base
open EthLib.Cryptography.Hash (IsCollision)
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Execution.Blocks
open EthLib.Execution.State
open EthLib.Execution.Trie
open FlatState (keyHash underHashes)

/-! ## Writes at one key -/

section Write

variable {α β γ : Type} [Ord α] [Std.TransOrd α] {entries : Std.ExtTreeMap α β}

/-- A key at which a map has a value is a key of the map. -/
private theorem mem_of_found {key : α} {value : β} (found : entries[key]? = some value) :
    key ∈ entries :=
  Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl)

variable [Std.LawfulEqOrd α]

/-- A write at one key removes the value there or sets it, and keeps every other value. -/
private theorem getElem?_write [DecidableEq α] (key : α) (new : β) (gone : Prop) [Decidable gone]
    (other : α) :
    (if gone then entries.erase key else entries.insert key new)[other]? =
      if key = other then if gone then none else some new else entries[other]? := by
  by_cases empty : gone <;>
    simp [empty, Std.ExtTreeMap.getElem?_erase, Std.ExtTreeMap.getElem?_insert]

/-- After a write at a key of a set, every key of the map is still in the set. -/
private theorem known_of_mem_write {known : α → Prop} (keys : ∀ key ∈ entries, known key) {key : α}
    (here : known key) (new : β) (gone : Prop) [Decidable gone] :
    ∀ other ∈ (if gone then entries.erase key else entries.insert key new), known other := by
  intro other member
  by_cases empty : gone
  · rw [ite_eq_left empty] at member
    exact keys other (Std.ExtTreeMap.mem_of_mem_erase member)
  · rw [ite_eq_right empty] at member
    exact (Std.ExtTreeMap.mem_insert.mp member).elim
      (fun same => Std.LawfulEqOrd.eq_of_compare same ▸ here) (keys other)

/-- A function on the values of a map goes through a write at one key. -/
private theorem map_write [DecidableEq α] (value : β → γ) (key : α) (new : β) (gone : Prop)
    [Decidable gone] :
    (if gone then entries.erase key else entries.insert key new).map (fun _ => value) =
      if gone then (entries.map fun _ => value).erase key
      else (entries.map fun _ => value).insert key (value new) := by
  refine Std.ExtTreeMap.ext_getElem? fun other => ?_
  rw [Std.ExtTreeMap.getElem?_map, getElem?_write, getElem?_write, Std.ExtTreeMap.getElem?_map]
  by_cases same : key = other <;> by_cases empty : gone <;> simp [same, empty]

end Write

/-! ## Maps under hashes -/

section UnderHashes

variable {n : Nat} {β : Type} {entries : Std.ExtTreeMap (Vector UInt8 n) β}
  {known : Vector UInt8 n → Prop}

/-- No two different keys of a set have one hash. -/
private def Apart (known : Vector UInt8 n → Prop) : Prop :=
  ∀ ⦃first second⦄, known first → known second → keyHash first = keyHash second → first = second

/-- At the hash of a key of the set, a map under hashes has what the map has at the key. -/
private theorem getElem?_underHashes
    -- Each key of the map is in a set without a collision, and so is the key.
    (apart : Apart known) (keys : ∀ key ∈ entries, known key) {key : Vector UInt8 n}
    (here : known key) :
    (underHashes entries)[keyHash key]? = entries[key]? := by
  have listed {entry : Vector UInt8 n × β} (member : entry ∈ entries.toList) :=
    Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp member
  cases found : entries[key]? with
  | some value =>
    refine Std.ExtTreeMap.getElem?_ofList_of_mem (k := keyHash key) (by simp)
      (List.pairwise_map.mpr (Std.ExtTreeMap.distinct_keys_toList.imp_of_mem ?_))
      (List.mem_map.mpr
        ⟨(key, value), Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr found, rfl⟩)
    intro first second inFirst inSecond differ same
    -- Two entries of the map with one hash would have one key.
    exact differ (by simp [apart (keys _ (mem_of_found (listed inFirst)))
      (keys _ (mem_of_found (listed inSecond))) (by simpa using same)])
  | none =>
    refine Option.eq_none_iff_forall_ne_some.mpr fun value there => ?_
    obtain ⟨entry, member, same⟩ := List.mem_map.mp (mem_of_getElem?_ofList there)
    -- An entry with the hash of the key would be at the key.
    have inside := listed member
    rw [apart (keys _ (mem_of_found inside)) here (Prod.mk.inj same).1, found] at inside
    cases inside

/-- At a hash that no key of the set has, a map under hashes has nothing. -/
private theorem getElem?_underHashes_eq_none (keys : ∀ key ∈ entries, known key) {hash : Hash32}
    (absent : ∀ key, known key → keyHash key ≠ hash) : (underHashes entries)[hash]? = none := by
  refine Option.eq_none_iff_forall_ne_some.mpr fun value there => ?_
  obtain ⟨entry, member, same⟩ := List.mem_map.mp (mem_of_getElem?_ofList there)
  exact absent entry.1 (keys _ (mem_of_found
    (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp member))) (Prod.mk.inj same).1

/-- What a map has at each hash decides whether it is a given map under hashes. -/
private theorem eq_underHashes (apart : Apart known) (keys : ∀ key ∈ entries, known key)
    {flat : Std.ExtTreeMap Hash32 β}
    -- At the hash of a key of the set, it has what the given map has at the key.
    (here : ∀ key, known key → flat[keyHash key]? = entries[key]?)
    -- At every other hash, it has nothing.
    (absent : ∀ hash, (∀ key, known key → keyHash key ≠ hash) → flat[hash]? = none) :
    flat = underHashes entries := by
  refine Std.ExtTreeMap.ext_getElem? fun hash => ?_
  by_cases reached : ∃ key, known key ∧ keyHash key = hash
  · obtain ⟨key, inside, rfl⟩ := reached
    rw [here key inside, getElem?_underHashes apart keys inside]
  · have other := fun key inside same => reached ⟨key, inside, same⟩
    rw [absent hash other, getElem?_underHashes_eq_none keys other]

/-- A write at the hash of a key gives the map after a write at the key, under hashes. -/
private theorem write_underHashes (apart : Apart known) (keys : ∀ key ∈ entries, known key)
    {key : Vector UInt8 n} (here : known key) (new : β) (gone : Prop) [Decidable gone] :
    (if gone then (underHashes entries).erase (keyHash key)
      else (underHashes entries).insert (keyHash key) new) =
      underHashes (if gone then entries.erase key else entries.insert key new) := by
  refine eq_underHashes apart (known_of_mem_write keys here new gone) (fun other inside => ?_)
    fun hash absent => ?_
  · have sameKey : keyHash key = keyHash other ↔ key = other :=
      ⟨fun same => apart here inside same, congrArg keyHash⟩
    simp only [getElem?_write, getElem?_underHashes apart keys inside, sameKey]
  · rw [getElem?_write, ite_eq_right (absent key here), getElem?_underHashes_eq_none keys absent]

/-- With distinct hashes, a map under hashes has the same entries up to order. -/
private theorem toList_underHashes_perm (apart : Apart known)
    (keys : ∀ key ∈ entries, known key) :
    (underHashes entries).toList.Perm
      (entries.toList.map fun entry => (keyHash entry.1, entry.2)) := by
  have distinct : (entries.toList.map fun entry => keyHash entry.1).Nodup := by
    refine List.pairwise_map.mpr (Std.ExtTreeMap.distinct_keys_toList.imp_of_mem ?_)
    intro a b ha hb differ same
    have inside (x : Vector UInt8 n × β) (hx : x ∈ entries.toList) :=
      keys _ (mem_of_found (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hx))
    exact differ (by simp [apart (inside a ha) (inside b hb) same])
  -- With distinct keys on both sides, membership determines the list up to order.
  refine (List.perm_ext_iff_of_nodup (nodup_of_map _ (nodup_bytes_keys _))
    (nodup_of_map Prod.fst (by rw [List.map_map]; exact distinct))).mpr ?_
  rintro ⟨hash, value⟩
  rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some]
  refine ⟨fun found => mem_of_getElem?_ofList found, fun member => ?_⟩
  obtain ⟨⟨key, word⟩, inside, same⟩ := List.mem_map.mp member
  cases same
  have found := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp inside
  rwa [getElem?_underHashes apart keys (keys _ (mem_of_found found))]

/-- A map under hashes is empty exactly when the map is. -/
private theorem isEmpty_underHashes : (underHashes entries).isEmpty = entries.isEmpty := by
  rw [Bool.eq_iff_iff, Std.ExtTreeMap.isEmpty_iff, Std.ExtTreeMap.isEmpty_iff, underHashes,
    Std.ExtTreeMap.ofList_eq_empty_iff, List.map_eq_nil_iff, Std.ExtTreeMap.toList_eq_nil_iff]

/-- After words are written over slots, each slot key is one of the slots or of the words. -/
private theorem known_of_mem_applySlots {known : Bytes32 → Prop}
    {slots words : Std.ExtTreeMap Bytes32 U256} (keys : ∀ key ∈ slots, known key)
    (writes : ∀ key ∈ words, known key) : ∀ key ∈ BlockState.applySlots slots words, known key := by
  intro key member
  rw [Std.ExtTreeMap.mem_iff_isSome_getElem?, BlockState.getElem?_applySlots] at member
  cases found : words[key]? with
  | some word => exact writes key (mem_of_found found)
  | none =>
    rw [found] at member
    exact keys key (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr member)

/-- Words under hashes, written over slots under hashes, give the slots after the words. -/
private theorem applySlots_underHashes {known : Bytes32 → Prop} (apart : Apart known)
    {slots words : Std.ExtTreeMap Bytes32 U256} (keys : ∀ key ∈ slots, known key)
    (writes : ∀ key ∈ words, known key) :
    BlockState.applySlots (underHashes slots) (underHashes words) =
      underHashes (BlockState.applySlots slots words) := by
  refine eq_underHashes apart (known_of_mem_applySlots keys writes) (fun key here => ?_)
    fun hash absent => ?_
  · rw [BlockState.getElem?_applySlots, BlockState.getElem?_applySlots,
      getElem?_underHashes apart keys here, getElem?_underHashes apart writes here]
  · rw [BlockState.getElem?_applySlots, getElem?_underHashes_eq_none writes absent,
      getElem?_underHashes_eq_none keys absent]

end UnderHashes

/-! ## The search -/

/-- Search the initial state, downloaded parts and list for a pair with one Keccak-256 hash.

The pair consists of two different addresses or two different slot keys at one address. -/
def findFlatCollisionWithParts (state : State) (parts : List State) (bal : BlockAccessList) :
    Option (ByteArray × ByteArray) :=
  -- Include addresses with storage even when their accounts have yet to arrive.
  let addresses := state.accounts.keys ++ state.storage.keys ++
    ((parts.flatMap fun part => part.accounts.keys ++ part.storage.keys) ++ bal.map (·.address))
  -- Compare slot keys across downloads and list entries only at the same address.
  let slotKeys (address : Address) := (state.storage.getD address ∅).keys ++
    ((parts.flatMap fun part => (part.storage.getD address ∅).keys) ++
      (bal.filter (·.address = address)).flatMap fun changes => changes.wordsAfter.map (·.1))
  (findKeyCollision keccak256 (addresses.map fun address => ⟨address.toArray⟩)).or
    (addresses.findSome? fun address =>
      findKeyCollision keccak256 ((slotKeys address).map fun key => ⟨key.toArray⟩))

/-- Every pair that the search returns is a collision. -/
theorem findFlatCollisionWithParts_valid {state : State} {parts : List State}
    {bal : BlockAccessList} {pair : ByteArray × ByteArray}
    (found : findFlatCollisionWithParts state parts bal = some pair) :
    IsCollision keccak256 pair := by
  rcases Option.or_eq_some_iff.mp found with found | ⟨-, found⟩
  · exact findKeyCollision_valid _ _ found
  · obtain ⟨_, -, found⟩ := List.exists_of_findSome?_eq_some found
    exact findKeyCollision_valid _ _ found

/-- Two different addresses, or two different slot keys of one address, with one Keccak-256 hash.

The search reads the addresses that the state and the list hold.

At each of them, it reads the slot keys that the state holds and those that the list writes. -/
def findFlatCollision (state : State) (bal : BlockAccessList) : Option (ByteArray × ByteArray) :=
  findFlatCollisionWithParts state [] bal

/-- Every pair that the search returns is a collision. -/
theorem findFlatCollision_valid {state : State} {bal : BlockAccessList}
    {pair : ByteArray × ByteArray} (found : findFlatCollision state bal = some pair) :
    IsCollision keccak256 pair :=
  findFlatCollisionWithParts_valid found

/-- The search finds nothing in a state with no account and no storage, for an empty list. -/
theorem findFlatCollision_empty :
    findFlatCollision { accounts := ∅, storage := ∅, code := ∅ } [] = none := by
  have noAccounts : (∅ : Std.ExtTreeMap Address Account).keys = [] :=
    Std.ExtTreeMap.keys_eq_nil_iff.mpr rfl
  have noStorage : (∅ : Std.ExtTreeMap Address (Std.ExtTreeMap Bytes32 U256)).keys = [] :=
    Std.ExtTreeMap.keys_eq_nil_iff.mpr rfl
  simp [findFlatCollision, findFlatCollisionWithParts, findKeyCollision, noAccounts, noStorage]

/-- No two different keys of a list have one hash when the search on it finds nothing. -/
private theorem apart_of_findKeyCollision {n : Nat} {keys : List (Vector UInt8 n)}
    (search : findKeyCollision keccak256 (keys.map fun key => ⟨key.toArray⟩) = none) :
    Apart (· ∈ keys) := fun first second inFirst inSecond same =>
  Decidable.byContradiction fun differ =>
    hash_ne_of_findKeyCollision keccak256 _ search _ (List.mem_map.mpr ⟨first, inFirst, rfl⟩) _
      (List.mem_map.mpr ⟨second, inSecond, rfl⟩)
      (fun equal => differ (Vector.toArray_inj.mp (congrArg ByteArray.data equal))) same

/-! ## One entry of a list -/

/-- The state after one entry of a list, field by field. -/
private theorem applyAccountChanges_eq (state : State) (changes : AccountChanges) :
    -- Take the account and the slots after the entry.
    let after := changes.accountAfter (state.accounts[changes.address]?.getD EMPTY_ACCOUNT)
    let slots := BlockState.applySlots (state.storage.getD changes.address ∅)
      (.ofList changes.wordsAfter)
    applyAccountChanges state changes =
      { -- An account that the entry leaves empty goes.
        accounts :=
          if after = EMPTY_ACCOUNT then state.accounts.erase changes.address
          else state.accounts.insert changes.address after
        -- Its storage goes with it, and so does a storage with no slot left.
        storage :=
          if after = EMPTY_ACCOUNT ∨ slots.isEmpty then state.storage.erase changes.address
          else state.storage.insert changes.address slots
        -- Each new code joins the codes.
        code := (Std.ExtTreeMap.ofList changes.newCodes).foldl
          (fun acc codeHash code => acc.insert codeHash code) state.code } := by
  intro after slots
  have same : changes.accountAfter ((state.getAccountOptional changes.address).getD
    EMPTY_ACCOUNT) = after := rfl
  by_cases empty : after = EMPTY_ACCOUNT <;>
    simp only [applyAccountChanges, BlockState.applyChanges, same, empty, decide_true,
      decide_false, Bool.false_eq_true, ↓reduceIte, true_or, false_or] <;>
    rfl

/-- Two sets have every address of a state, and every slot key at each address. -/
private structure Known (addresses : Address → Prop) (slotKeys : Address → Bytes32 → Prop)
    (state : State) : Prop where
  /-- Each address with an account is in the first set. -/
  accounts : ∀ address ∈ state.accounts, addresses address
  /-- So is each address with storage. -/
  storage : ∀ address ∈ state.storage, addresses address
  /-- Each slot key at an address is in the second set for that address. -/
  slots : ∀ address, ∀ key ∈ state.storage.getD address ∅, slotKeys address key

namespace FlatState

variable {addresses : Address → Prop} {slotKeys : Address → Bytes32 → Prop} {state : State}
  {changes : AccountChanges}

/-- After an entry, the sets still have what the state holds. -/
private theorem known_applyAccountChanges
    -- The sets have the addresses and the slot keys of the state before the entry.
    (known : Known addresses slotKeys state)
    -- They have the address of the entry.
    (address : addresses changes.address)
    -- They have each slot key that the entry writes.
    (words : ∀ key ∈ Std.ExtTreeMap.ofList changes.wordsAfter compare,
      slotKeys changes.address key) :
    -- They have the addresses and the slot keys of the state after the entry.
    Known addresses slotKeys (Blocks.applyAccountChanges state changes) := by
  rw [applyAccountChanges_eq]
  refine {
    accounts := known_of_mem_write known.accounts address _ _
    storage := known_of_mem_write known.storage address _ _
    slots := fun other key member => ?_ }
  simp only [Std.ExtTreeMap.getD_eq_getD_getElem?, getElem?_write] at member
  by_cases same : changes.address = other
  · subst same
    rw [ite_eq_left rfl] at member
    split at member
    · exact absurd member (by simp)
    · exact known_of_mem_applySlots (known.slots changes.address) words key
        (by simpa [Std.ExtTreeMap.getD_eq_getD_getElem?] using member)
  · rw [ite_eq_right same, ← Std.ExtTreeMap.getD_eq_getD_getElem?] at member
    exact known.slots other key member

/-- The sets cover each address of the storage, after its slot keys are hashed. -/
private theorem storage_addresses (known : Known addresses slotKeys state) :
    ∀ a ∈ state.storage.map (fun _ slots => underHashes slots), addresses a :=
  fun a member => known.storage a (by simpa using member)

/-- A lookup under the address hash gives the slots under their hashes, or the empty map. -/
private theorem getD_storage_ofState (apart : Apart addresses)
    (storage : ∀ a ∈ state.storage, addresses a) {a : Address} (here : addresses a) :
    (ofState state).storage.getD (keyHash a) ∅ = underHashes (state.storage.getD a ∅) := by
  have keys : ∀ k ∈ state.storage.map (fun _ slots => underHashes slots), addresses k :=
    fun k h => storage k (by simpa using h)
  rw [Std.ExtTreeMap.getD_eq_getD_getElem?, Std.ExtTreeMap.getD_eq_getD_getElem?]
  refine (congrArg (Option.getD · ∅) (getElem?_underHashes apart keys here)).trans ?_
  rw [Std.ExtTreeMap.getElem?_map]
  cases state.storage[a]? <;> rfl

/-- An entry changes the flat state of a state into that of the state after the entry. -/
private theorem applyAccountChanges_ofState
    -- No two different addresses of the first set have one hash.
    (apart : Apart addresses)
    -- No two different slot keys of one address have one hash.
    (apartSlots : ∀ address, addresses address → Apart (slotKeys address))
    -- The sets have the addresses and the slot keys of the state.
    (known : Known addresses slotKeys state)
    -- They have the address of the entry.
    (address : addresses changes.address)
    -- They have each slot key that the entry writes.
    (words : ∀ key ∈ Std.ExtTreeMap.ofList changes.wordsAfter compare,
      slotKeys changes.address key) :
    -- The entry, applied to the flat state, gives the flat state of the state after the entry.
    (ofState state).applyAccountChanges changes =
      ofState (Blocks.applyAccountChanges state changes) := by
  have account : (ofState state).accounts[keyHash changes.address]? =
      state.accounts[changes.address]? := getElem?_underHashes apart known.accounts address
  have before := getD_storage_ofState apart known.storage address
  have slots := applySlots_underHashes (apartSlots _ address) (known.slots changes.address) words
  rw [applyAccountChanges_eq]
  simp only [applyAccountChanges, account, before, slots, isEmpty_underHashes]
  simp only [ofState, map_write, FlatState.mk.injEq, and_true]
  exact ⟨write_underHashes apart known.accounts address _ _,
    write_underHashes apart (storage_addresses known) address _ _⟩

/-! ## Whole lists -/

/-- The sets cover each address of the list and each slot key that the list writes. -/
private def Listed (addresses : Address → Prop) (slotKeys : Address → Bytes32 → Prop)
    (bal : BlockAccessList) : Prop :=
  ∀ changes ∈ bal, addresses changes.address ∧
    ∀ key ∈ Std.ExtTreeMap.ofList changes.wordsAfter compare, slotKeys changes.address key

/-- Without a collision, one choice of sets covers all inputs, even across pivot moves. -/
private theorem apart_of_search {parts : List State} {bal : BlockAccessList}
    (search : findFlatCollisionWithParts state parts bal = none) :
    ∃ addresses slotKeys, Apart addresses ∧
      (∀ a, addresses a → Apart (slotKeys a)) ∧ Known addresses slotKeys state ∧
      (∀ part ∈ parts, Known addresses slotKeys part) ∧ Listed addresses slotKeys bal := by
  obtain ⟨addresses, slotKeys⟩ := Option.or_eq_none_iff.mp search
  refine ⟨_, _, apart_of_findKeyCollision addresses, fun a inside =>
    apart_of_findKeyCollision (List.findSome?_eq_none_iff.mp slotKeys a inside), ?_, ?_, ?_⟩
  -- The initial state contributes both account and storage addresses.
  · simp only [List.mem_append, Std.ExtTreeMap.mem_keys]
    exact {
      accounts := fun _ h => .inl (.inl h)
      storage := fun _ h => .inl (.inr h)
      slots := fun _ _ h => .inl h }
  -- The search includes the same keys of every downloaded part.
  · intro part member
    simp only [List.mem_append, List.mem_flatMap, Std.ExtTreeMap.mem_keys]
    exact {
      accounts := fun _ h => .inr (.inl ⟨part, member, .inl h⟩)
      storage := fun _ h => .inr (.inl ⟨part, member, .inr h⟩)
      slots := fun _ _ h => .inr (.inl ⟨part, member, h⟩) }
  -- A list adds its addresses and the slot keys that it writes there.
  · intro changes member
    simp only [List.mem_append]
    exact ⟨.inr (.inr (List.mem_map.mpr ⟨changes, member, rfl⟩)), fun key inside =>
      .inr (.inr (List.mem_flatMap.mpr
        ⟨changes, List.mem_filter.mpr ⟨member, by simp⟩, by simpa using inside⟩))⟩

/-- The entries of a list change the flat state of a state into that of the state after them. -/
private theorem applyAccessList_ofState_of_apart
    -- No two different addresses of the first set have one hash.
    (apart : Apart addresses)
    -- No two different slot keys of one address have one hash.
    (apartSlots : ∀ address, addresses address → Apart (slotKeys address))
    -- The sets have the addresses and the slot keys of the state.
    (known : Known addresses slotKeys state)
    -- They have the address of each entry of the list, and each slot key that it writes.
    {bal : BlockAccessList} (listed : Listed addresses slotKeys bal) :
    -- The list, applied to the flat state, gives the flat state of the state after the list.
    (ofState state).applyAccessList bal = ofState (Blocks.applyAccessList state bal) ∧
      -- The same sets cover the result, so they still apply at the next download.
      Known addresses slotKeys (Blocks.applyAccessList state bal) := by
  unfold applyAccessList Blocks.applyAccessList
  induction bal generalizing state with
  | nil => exact ⟨rfl, known⟩
  | cons changes rest ih =>
    obtain ⟨address, words⟩ := listed changes List.mem_cons_self
    rw [List.foldl_cons, List.foldl_cons,
      applyAccountChanges_ofState apart apartSlots known address words]
    exact ih (known_applyAccountChanges known address words)
      fun changes member => listed changes (.tail _ member)

/-- A list changes the flat state of a state into that of the state after the list.

The state can be any state, such as the part that a node holds so far.

The only other case is a collision of two addresses, or of two slot keys of one address. -/
theorem applyAccessList_ofState (state : State) (bal : BlockAccessList) :
    -- Case 1: the node gets the flat state of the state after the list.
    (ofState state).applyAccessList bal = ofState (Blocks.applyAccessList state bal) ∨
      -- Case 2: the search over the state and the list returns a Keccak-256 collision.
      ∃ pair, findFlatCollision state bal = some pair ∧ IsCollision keccak256 pair := by
  cases search : findFlatCollision state bal with
  | some pair => exact .inr ⟨pair, rfl, findFlatCollision_valid search⟩
  | none =>
    obtain ⟨_, _, apart, slots, known, -, listed⟩ := apart_of_search
      (state := state) (parts := []) (bal := bal) search
    exact .inl (applyAccessList_ofState_of_apart apart slots known listed).1

/-- The lists of several blocks change a flat state as they change the state.

The only other case is a collision of two addresses, or of two slot keys of one address. -/
theorem foldl_applyAccessList_ofState (state : State) (bals : List BlockAccessList) :
    -- Case 1: the node gets the flat state of the state after the lists.
    bals.foldl applyAccessList (ofState state) =
        ofState (bals.foldl Blocks.applyAccessList state) ∨
      -- Case 2: the search over the state and all the lists returns a Keccak-256 collision.
      ∃ pair, findFlatCollision state bals.flatten = some pair ∧ IsCollision keccak256 pair := by
  have all := applyAccessList_ofState state bals.flatten
  rw [applyAccessList, Blocks.applyAccessList, List.foldl_flatten, List.foldl_flatten] at all
  exact all

/-! ## Downloaded parts -/

variable {part : State}

private abbrev Slots := Std.ExtTreeMap Bytes32 U256

/-- Merging slots at each written key gives the merged storage there, and keeps every other key. -/
private theorem storage_foldl {α : Type} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α]
    -- The outer keys can be addresses or their hashes.
    [DecidableEq α] (base writes : Std.ExtTreeMap α Slots) (address : α) :
    -- The node merges the slots at each key that the download supplies.
    (writes.foldl (fun acc a slots =>
      let merged := BlockState.applySlots (acc.getD a ∅) slots
      if merged.isEmpty then acc.erase a else acc.insert a merged) base)[address]? =
      match writes[address]? with
      -- An omitted key keeps its storage, even if the map there is empty.
      | none => base[address]?
      -- A supplied key loses its storage if no slot remains.
      | some slots =>
        let merged := BlockState.applySlots (base.getD address ∅) slots
        if merged.isEmpty then none else some merged := by
  rw [getElem?_foldl_of_step (F := fun _ slots old =>
    let merged := BlockState.applySlots (old.getD ∅) slots
    if merged.isEmpty then none else some merged)]
  · cases writes[address]? <;> simp [Std.ExtTreeMap.getD_eq_getD_getElem?]
  · intro acc a slots other
    rw [getElem?_write, Std.ExtTreeMap.getD_eq_getD_getElem?]

/-- Writing a flat part keeps omitted slots and deletes a slot only for an explicit zero. -/
theorem slot_writePart (held part : FlatState) (hash key : Hash32) :
    ((held.writePart part).storage.getD hash ∅)[key]? =
      match (part.storage.getD hash ∅)[key]? with
      | some word => if word = 0 then none else some word
      | none => (held.storage.getD hash ∅)[key]? := by
  rw [Std.ExtTreeMap.getD_eq_getD_getElem?, writePart]
  simp only [storage_foldl]
  simp only [Std.ExtTreeMap.getD_eq_getD_getElem?]
  cases supplied : part.storage[hash]? with
  | none => simp
  | some slots =>
    -- Dropping the last slot leaves the same lookup as an empty map.
    have drop (merged : Slots) :
        ((if merged.isEmpty then none else some merged).getD ∅)[key]? = merged[key]? := by
      split
      · rename_i empty
        rw [Std.ExtTreeMap.isEmpty_iff.mp empty]
        rfl
      · rfl
    simp only [drop, Option.getD_some, BlockState.getElem?_applySlots]
    cases slots[key]? <;> rfl

/-- A download keeps the storage of an omitted address, and what is left at a supplied one. -/
private theorem storage_writePart (state part : State) (address : Address) :
    -- The storage at the address after the download.
    (Network.writePart state part).storage[address]? =
      match part.storage[address]? with
      -- An omitted address keeps its storage.
      | none => state.storage[address]?
      -- A supplied address keeps the slots left after the writes, if any.
      | some slots =>
        let merged := BlockState.applySlots (state.storage.getD address ∅) slots
        if merged.isEmpty then none else some merged := by
  simp only [Network.writePart, BlockState.applyChanges, Std.ExtTreeSet.foldl_eq_foldl_toList,
    Std.ExtTreeSet.toList_eq_nil_iff.mpr rfl, List.foldl_nil, storage_foldl]

/-- Each address and slot after a download was held before it or came from the part. -/
private theorem known_writePart
    -- The sets cover the held state.
    (known : Known addresses slotKeys state)
    -- They also cover the part.
    (download : Known addresses slotKeys part) :
    -- They cover the state after the download.
    Known addresses slotKeys (Network.writePart state part) := by
  refine { accounts := ?_, storage := ?_, slots := ?_ }
  · intro a member
    rw [Std.ExtTreeMap.mem_iff_isSome_getElem?, ← State.getAccountOptional,
      getAccountOptional_writePart] at member
    cases found : part.getAccountOptional a with
    | some _ => exact download.accounts a (mem_of_found found)
    | none =>
      rw [found] at member
      exact known.accounts a (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr member)
  · intro a member
    rw [Std.ExtTreeMap.mem_iff_isSome_getElem?, storage_writePart] at member
    cases found : part.storage[a]? with
    | some _ => exact download.storage a (mem_of_found found)
    | none =>
      rw [found] at member
      exact known.storage a (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr member)
  · intro a key member
    rw [Std.ExtTreeMap.getD_eq_getD_getElem?, storage_writePart] at member
    cases found : part.storage[a]? with
    | none =>
      rw [found] at member
      exact known.slots a key (by simpa [Std.ExtTreeMap.getD_eq_getD_getElem?] using member)
    | some slots =>
      simp only [found] at member
      split at member
      · exact absurd member (by simp)
      · have keys := download.slots a
        rw [Std.ExtTreeMap.getD_eq_getD_getElem?, found] at keys
        exact known_of_mem_applySlots (known.slots a) keys key member

/-- A download gives the flat state of the state after the download. -/
private theorem writePart_ofState_of_apart
    -- Distinct addresses in the set have distinct hashes.
    (apart : Apart addresses)
    -- So do distinct slot keys in the set at each address.
    (apartSlots : ∀ address, addresses address → Apart (slotKeys address))
    -- The sets cover the state.
    (known : Known addresses slotKeys state)
    -- They also cover the download.
    (download : Known addresses slotKeys part) :
    -- Writing under hashes gives the same result as hashing after the write.
    (ofState state).writePart (ofState part) = ofState (Network.writePart state part) := by
  have after := known_writePart known download
  simp only [writePart, ofState, FlatState.mk.injEq]
  refine ⟨?_, ?_, rfl⟩
  · refine eq_underHashes apart after.accounts (fun a here => ?_) fun hash absent => ?_
    · rw [Std.ExtTreeMap.getElem?_union, getElem?_underHashes apart known.accounts here,
        getElem?_underHashes apart download.accounts here]
      exact (getAccountOptional_writePart state part a).symm
    · rw [Std.ExtTreeMap.getElem?_union, getElem?_underHashes_eq_none known.accounts absent,
        getElem?_underHashes_eq_none download.accounts absent]
      rfl
  · refine eq_underHashes apart (storage_addresses after) (fun a here => ?_) fun hash absent => ?_
    · rw [storage_foldl, getElem?_underHashes apart (storage_addresses download) here,
        Std.ExtTreeMap.getElem?_map, Std.ExtTreeMap.getElem?_map, storage_writePart]
      cases found : part.storage[a]? with
      | none =>
        simp only [Option.map_none]
        rw [getElem?_underHashes apart (storage_addresses known) here, Std.ExtTreeMap.getElem?_map]
      | some slots =>
        -- The old slots and the downloaded words share one set of keys at this address.
        have keys := download.slots a
        rw [Std.ExtTreeMap.getD_eq_getD_getElem?, found] at keys
        have before := getD_storage_ofState apart known.storage here
        simp only [ofState] at before
        simp only [Option.map_some, before, applySlots_underHashes (apartSlots a here)
          (known.slots a) (show ∀ k ∈ slots, slotKeys a k from keys), isEmpty_underHashes]
        split <;> rfl
    · rw [storage_foldl, getElem?_underHashes_eq_none (storage_addresses download) absent]
      exact getElem?_underHashes_eq_none (storage_addresses known) absent

/-- A download changes a flat state as it changes the state, unless two keys collide. -/
theorem writePart_ofState (state part : State) :
    -- Case 1: the node gets the flat state of the state after the download.
    (ofState state).writePart (ofState part) = ofState (Network.writePart state part) ∨
      -- Case 2: the search over the state and the part returns a Keccak-256 collision.
      ∃ pair, findFlatCollisionWithParts state [part] [] = some pair ∧
        IsCollision keccak256 pair := by
  cases search : findFlatCollisionWithParts state [part] [] with
  | some pair => exact .inr ⟨pair, rfl, findFlatCollisionWithParts_valid search⟩
  | none =>
    obtain ⟨_, _, apart, slots, known, parts, -⟩ := apart_of_search search
    exact .inl (writePart_ofState_of_apart apart slots known (parts part List.mem_cons_self))

/-- Each list and the download that follows it preserve agreement under hashes. -/
private theorem snapSync_ofState_of_apart
    -- Distinct addresses in the set have distinct hashes.
    (apart : Apart addresses)
    -- The same holds for slot keys in the set at one address.
    (apartSlots : ∀ a, addresses a → Apart (slotKeys a))
    -- The sets cover the initial state.
    (known : Known addresses slotKeys state)
    {moves : List (BlockAccessList × State)}
    -- They cover the list and the part at every move.
    (inputs : ∀ move ∈ moves,
      Listed addresses slotKeys move.1 ∧ Known addresses slotKeys move.2) :
    -- The node gets the flat state of the state after the moves.
    (ofState state).snapSync (moves.map fun (bal, part) => (bal, ofState part)) =
      ofState (Network.snapSync state moves) := by
  unfold snapSync Network.snapSync
  induction moves generalizing state with
  | nil => rfl
  | cons move rest ih =>
    obtain ⟨listed, download⟩ := inputs move List.mem_cons_self
    obtain ⟨step, after⟩ := applyAccessList_ofState_of_apart apart apartSlots known listed
    simp only [List.map_cons, List.foldl_cons, step,
      writePart_ofState_of_apart apart apartSlots after download]
    exact ih (known_writePart after download) fun m h => inputs m (.tail _ h)

/-- Moving the pivot gives the flat state of the state after the moves, or a collision. -/
theorem snapSync_ofState (held : State) (moves : List (BlockAccessList × State)) :
    -- Case 1: the node gets the flat state of the state after the moves.
    (ofState held).snapSync (moves.map fun (bal, part) => (bal, ofState part)) =
        ofState (Network.snapSync held moves) ∨
      -- Case 2: the search over the state, the parts and the lists returns a Keccak-256 collision.
      ∃ pair, findFlatCollisionWithParts held (moves.map Prod.snd) (moves.flatMap Prod.fst) =
        some pair ∧ IsCollision keccak256 pair := by
  cases search : findFlatCollisionWithParts held (moves.map Prod.snd) (moves.flatMap Prod.fst) with
  | some pair => exact .inr ⟨pair, rfl, findFlatCollisionWithParts_valid search⟩
  | none =>
    obtain ⟨_, _, apart, slots, known, parts, listed⟩ := apart_of_search search
    refine .inl (snapSync_ofState_of_apart apart slots known fun move member => ⟨?_, ?_⟩)
    · exact fun changes h => listed changes (List.mem_flatMap.mpr ⟨move, member, h⟩)
    · exact parts move.2 (List.mem_map.mpr ⟨move, member, rfl⟩)

/-! ## Reconstruct the tries -/

open EthLib.Serialization.Rlp

/-- Setting a word to zero has the same effect on the storage root as removing the slot. -/
theorem storageRoot_insert_zero (slots : Std.ExtTreeMap Hash32 U256) (key : Hash32) :
    storageRoot (slots.insert key 0) = storageRoot (slots.erase key) := by
  have same : (slots.insert key 0).filter (fun _ v => v != 0) =
      (slots.erase key).filter (fun _ v => v != 0) := by
    refine Std.ExtTreeMap.ext_getElem? fun other => ?_
    by_cases h : key = other <;> simp [Std.ExtTreeMap.getElem?_filter,
      Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_erase, h]
  simp only [storageRoot, storageEntries, same]

/-- Equal accounts with equal nonzero storage give the same root, regardless of available code. -/
theorem stateRoot_congr {held flat : FlatState}
    -- The account maps agree.
    (accounts : held.accounts = flat.accounts)
    -- At each account the maps agree after dropping zero words.
    (slots : ∀ hash ∈ flat.accounts,
      (held.storage.getD hash ∅).filter (fun _ v => v != 0) =
      (flat.storage.getD hash ∅).filter (fun _ v => v != 0)) :
    -- Storage without an account contributes no trie entry.
    held.stateRoot = flat.stateRoot := by
  have entries : held.trieEntries = flat.trieEntries := by
    rw [trieEntries, trieEntries, accounts]
    refine mapM_congr fun entry member => ?_
    have present := mem_of_found (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp member)
    simp only [storageRoot, storageEntries, slots entry.1 present]
  rw [stateRoot, stateRoot, entries]

/-- Reading the same entries in hash order gives the secured root. -/
private theorem root_of_hashed_keys {n : Nat} {β : Type}
    -- The flat map lists the same entries under the hashes of their keys.
    {entries : Std.ExtTreeMap (Vector UInt8 n) β} {flat : Std.ExtTreeMap Hash32 β}
    (order : flat.toList.Perm (entries.toList.map fun entry => (keyHash entry.1, entry.2)))
    -- Both tries give each entry the same bytes.
    (value : Hash32 → β → ByteArray) :
    -- The plain trie of the flat map has the root of the secured trie.
    root keccak256 { secured := false, data := flat.toList.map fun (hash, v) =>
      (⟨hash.toArray⟩, value hash v) } =
    root keccak256 { secured := true, data := entries.toList.map fun (key, v) =>
      (⟨key.toArray⟩, value (keyHash key) v) } := by
  rw [root_secured_eq_plain keccak256]
  -- Only the order changes when the secured trie hashes its keys.
  have perm := order.map fun (hash, v) => ((⟨hash.toArray⟩ : ByteArray), value hash v)
  rw [List.map_map] at perm ⊢
  have distinct := nodup_bytes_keys flat
  apply root_plain_eq keccak256 _ _ (fun _ => perm.mem_iff)
  · rw [List.map_map]
    exact distinct
  · apply (perm.map Prod.fst).nodup_iff.mp
    rw [List.map_map]
    exact distinct

/-- A 256-bit word has a nonempty encoding of at most 33 bytes. -/
private theorem word_encodes (v : U256) :
    ∃ e, Codec.encode v = .ok e ∧ 1 ≤ e.size ∧ e.size ≤ 33 := by
  obtain ⟨e, he, bound⟩ := encode_scalar_exists_ok _ v.isLt
  exact ⟨e, he, one_le_encode_size _ _ he, bound⟩

/-- Every storage trie has a root, since its keys and encoded words are short. -/
private theorem storageRoot_ok (slots : Std.ExtTreeMap Hash32 U256) :
    ∃ hash, storageRoot slots = .ok hash := by
  have entries : ∃ data, storageEntries slots = .ok data ∧
      ∀ entry ∈ data, entry.1.size = 32 ∧ 1 ≤ entry.2.size ∧ entry.2.size ≤ 33 := by
    refine mapM_exists_ok_forall _ ?_
    rintro ⟨key, v⟩ _
    obtain ⟨e, he, bounds⟩ := word_encodes v
    exact ⟨(⟨key.toArray⟩, e), by simp only [he]; rfl, by simp [ByteArray.size], bounds⟩
  obtain ⟨data, made, small⟩ := entries
  unfold storageRoot
  rw [made]
  change ∃ hash, root keccak256 { secured := false, data } = .ok hash
  -- Each key and value has fewer than 2^32 bytes and no value is empty.
  apply (root_exists_ok_iff _ _ ?_).mpr
  · intro entry h
    have := small entry h
    omega
  · intro entry h
    have := small entry h
    dsimp
    omega

/-- A storage under hashes has the same root if its slot keys have distinct hashes. -/
private theorem storageRoot_underHashes {slots : Std.ExtTreeMap Bytes32 U256}
    (apart : Apart (· ∈ slots)) :
    storageRoot (underHashes slots) = State.storageRoot keccak256 slots := by
  -- Fix the encoding of each word so the two orders can use the same function.
  obtain ⟨bytes, encoded⟩ := Classical.axiomOfChoice word_encodes
  have entries (m : Std.ExtTreeMap Hash32 U256) :
      storageEntries m = .ok ((m.filter fun _ v => v != 0).toList.map fun (k, v) =>
        (⟨k.toArray⟩, bytes v)) := by
    refine mapM_eq_ok_map ?_
    rintro ⟨key, v⟩ _
    simp only [(encoded v).1]
    rfl
  rw [storageRoot, State.storageRoot_eq keccak256, entries, entries]
  -- Filtering out zero words preserves the permutation of the two lists.
  have order := (toList_underHashes_perm apart (fun key h => h)).filter (fun p => p.2 != 0)
  rw [List.filter_map] at order
  exact root_of_hashed_keys (entries := slots.filter fun _ v => v != 0)
    (flat := (underHashes slots).filter fun _ v => v != 0)
    (by rw [Std.ExtTreeMap.toList_filter, Std.ExtTreeMap.toList_filter]; exact order)
    (fun _ => bytes)

/-- The flat state gives the state root unless the search returns two keys with one hash. -/
theorem stateRoot_ofState (state : State) :
    -- The flat state gives the same result as the state keyed by addresses and slot keys.
    (ofState state).stateRoot = State.stateRoot keccak256 state ∨
      -- The search checks each address with an account or storage, then the slot keys at each.
      --
      -- It also checks keys that cannot change the root, such as those of storage without account.
      ∃ pair, findFlatCollision state [] = some pair ∧ IsCollision keccak256 pair := by
  cases search : findFlatCollision state [] with
  | some pair => exact .inr ⟨pair, rfl, findFlatCollision_valid search⟩
  | none =>
    left
    simp only [findFlatCollision, findFlatCollisionWithParts, List.map_nil, List.append_nil,
      List.filter_nil, List.flatMap_nil, Option.or_eq_none_iff] at search
    obtain ⟨addresses, slots⟩ := search
    have apart := apart_of_findKeyCollision addresses
    have accounts (a : Address) (h : a ∈ state.accounts) :=
      List.mem_append_left state.storage.keys (Std.ExtTreeMap.mem_keys.mpr h)
    have storage (a : Address) (h : a ∈ state.storage) :=
      List.mem_append_right state.accounts.keys (Std.ExtTreeMap.mem_keys.mpr h)
    -- At each account the search covers all keys, including those with a zero word.
    have same (a : Address) (h : a ∈ state.accounts) :
        storageRoot ((ofState state).storage.getD (keyHash a) ∅) =
          State.storageRoot keccak256 (state.storage.getD a ∅) := by
      rw [getD_storage_ofState apart storage (accounts a h)]
      have keys := apart_of_findKeyCollision
        (List.findSome?_eq_none_iff.mp slots a (accounts a h))
      exact storageRoot_underHashes fun _ _ x y =>
        keys (Std.ExtTreeMap.mem_keys.mpr x) (Std.ExtTreeMap.mem_keys.mpr y)
    -- Fix the storage roots and account encodings for both orders of traversal.
    obtain ⟨digest, hashed⟩ := Classical.axiomOfChoice fun hash =>
      storageRoot_ok ((ofState state).storage.getD hash ∅)
    obtain ⟨value, encoded⟩ := Classical.axiomOfChoice fun hash =>
      Classical.axiomOfChoice fun account =>
        (encodeAccount_exists_ok account (digest hash)).imp fun _ h => h.1
    have ordinary : stateEntries keccak256 state = .ok (state.accounts.toList.map fun (a, v) =>
        (⟨a.toArray⟩, value (keyHash a) v)) := by
      rw [stateEntries_eq keccak256]
      refine mapM_eq_ok_map ?_
      rintro ⟨a, v⟩ member
      have inside := mem_of_found (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp member)
      simp only [← same a inside, hashed, encoded, bind, Except.bind, Except.mapError]
      rfl
    rw [stateRoot, trieEntries, State.stateRoot_eq keccak256, ordinary]
    rw [mapM_eq_ok_map (g := fun p : Hash32 × Account =>
      ((⟨p.1.toArray⟩ : ByteArray), value p.1 p.2))]
    · exact root_of_hashed_keys (toList_underHashes_perm apart accounts) value
    · rintro ⟨hash, v⟩ _
      simp only [hashed, encoded, bind, Except.bind, Except.mapError]
      rfl

end FlatState

/-! ## Reconstruct a fixed pivot from empty account and storage maps

Complete checked ranges give the trusted root unless a range search finds a collision.
-/

namespace SnapRanges

variable {pivot : Hash32} {flat : FlatState} {replies : List (Received pivot)}

/-- If all writes agree, one covering reply suffices for a lookup from an empty map. -/
private theorem lookup_foldl {α : Type} (read : FlatState → Option α) (value : Option α)
    (covered : Received pivot → Prop) {initial : FlatState}
    -- The initial map has no entry here.
    (empty : read initial = none)
    -- An omitted entry stays and a supplied entry replaces it.
    (write : ∀ held part, read part = none ∨ read part = value →
      read (held.writePart part) = (read part).or (read held))
    -- Supplied and covered entries agree with the pivot.
    (agree : ∀ r ∈ replies, covered r ∨ read r.part ≠ none → read r.part = value)
    -- A present entry needs at least one covering reply.
    (cover : value = none ∨ ∃ r ∈ replies, covered r) :
    -- The final lookup agrees even when the last reply omits this entry.
    read ((replies.map Received.part).foldl FlatState.writePart initial) = value := by
  induction replies using List.reverseRecOn with
  | nil =>
    simp only [List.not_mem_nil, false_and, exists_false, or_false] at cover
    exact empty.trans cover.symm
  | append_singleton rs r ih =>
    rw [List.map_append, List.foldl_append, List.map_singleton, List.foldl_cons, List.foldl_nil]
    have last := agree r (by simp)
    by_cases absent : read r.part = none
    · rw [write _ _ (.inl absent), absent, Option.none_or]
      apply ih (fun x hx => agree x (List.mem_append_left _ hx))
      -- A covering reply that omitted the entry proves absence.
      rcases cover with gone | ⟨x, member, inside⟩
      · exact .inl gone
      rcases List.mem_append.mp member with earlier | here
      · exact .inr ⟨x, earlier, inside⟩
      obtain rfl := List.mem_singleton.mp here
      exact .inl ((last (.inl inside)).symm.trans absent)
    · have same := last (.inr absent)
      rw [write _ _ (.inr same), ← same]
      cases h : read r.part with
      | none => exact absurd h absent
      | some => rfl

/-- The slot map committed by the account trie omits zeros and storage without an account. -/
def committedSlots (flat : FlatState) (hash : Hash32) : Std.ExtTreeMap Hash32 U256 :=
  if hash ∈ flat.accounts then (flat.storage.getD hash ∅).filter fun _ v => v != 0 else ∅

/-- Complete downloads from empty maps agree on accounts, slots and root, or a hash collides. -/
theorem stateRoot_of_complete
    -- The reference flat state has the trusted root.
    (built : flat.stateRoot = .ok pivot)
    -- The replies together cover the account and slot ranges.
    (complete : Complete replies flat)
    -- The node may already hold code.
    (code : Std.ExtTreeMap Hash32 ByteArray) :
    -- The node writes the parts in the order received.
    let held := (replies.map Received.part).foldl FlatState.writePart
      { accounts := ∅, storage := ∅, code }
    -- All account lookups agree.
    (held.accounts = flat.accounts ∧
      -- Each account has exactly its nonzero slots and absent accounts have none.
      (∀ hash, held.storage.getD hash ∅ = committedSlots flat hash) ∧
      -- The recomputed root agrees with the pivot.
      held.stateRoot = .ok pivot) ∨
    -- Otherwise one of these range checks yields a collision.
    DownloadCollision replies flat := by
  intro held
  by_cases collision : DownloadCollision replies flat
  · exact .inr collision
  left
  have accounts : held.accounts = flat.accounts := by
    refine Std.ExtTreeMap.ext_getElem? fun hash => ?_
    refine lookup_foldl (fun part => part.accounts[hash]?) _ (fun r =>
      r.accounts.Covers r.ranges.accountOrigin (r.ranges.accounts.getLast?.map (·.hash)) hash)
      (by simp) (fun _ _ _ => Std.ExtTreeMap.getElem?_union) ?_ (.inr (complete.accounts hash))
    intro r member inside
    exact (accounts_of_receive built r.checked hash inside).resolve_right fun bad =>
      collision ⟨r, member, hash, .inl bad⟩
  have slots (hash : Hash32) : held.storage.getD hash ∅ = committedSlots flat hash := by
    refine Std.ExtTreeMap.ext_getElem? fun key => ?_
    refine lookup_foldl (fun part => (part.storage.getD hash ∅)[key]?) _
      (fun r => r.ranges.CoversSlot r.slots hash key) (by simp) ?_ ?_ ?_
    · intro before part supplied
      simp only [FlatState.slot_writePart]
      rcases supplied with absent | same
      · rw [absent]; rfl
      -- A supplied word of the pivot is nonzero, so the write cannot erase it.
      rw [same]
      cases found : (committedSlots flat hash)[key]? with
      | none => rfl
      | some word =>
        have nonzero : word ≠ 0 := by
          rintro rfl
          unfold committedSlots at found
          split at found <;> simp at found
        exact ite_eq_right nonzero
    · intro r member inside
      rcases account_and_storage_of_receive built r.checked hash key inside with
        ⟨present, same⟩ | bad | bad
      · rw [same, committedSlots, ite_eq_left present, Std.ExtTreeMap.getElem?_filter',
          Std.ExtTreeMap.getD_eq_getD_getElem?]
        cases (flat.storage.getD hash ∅)[key]? with
        | none => rfl
        | some word => by_cases h : word = 0 <;> simp [Option.filter_some, h]
      · exact (collision ⟨r, member, hash, .inl bad⟩).elim
      · exact (collision ⟨r, member, hash, .inr ⟨key, bad⟩⟩).elim
    · by_cases present : hash ∈ flat.accounts
      · exact .inr (complete.slots hash present key)
      · exact .inl (by simp [committedSlots, present])
  refine ⟨accounts, slots, (FlatState.stateRoot_congr accounts ?_).trans built⟩
  intro hash present
  rw [slots, committedSlots, ite_eq_left present]
  refine Std.ExtTreeMap.ext_getElem? fun key => ?_
  simp

end SnapRanges

end EthLib.Execution.Network
