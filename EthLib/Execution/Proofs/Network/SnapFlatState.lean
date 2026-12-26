module

public import EthLib.Execution.Network.SnapFlatState
public import EthLib.Execution.Proofs.Trie.Binding
import EthLib.Base.Proofs.ExtTreeMap
import EthLib.Execution.Proofs.State.Tracker

/-!
# Proofs: block access lists change a flat state as they change the state

One list, and several lists in turn, give the flat state of the state after them.

The only other case is a Keccak-256 collision of two addresses, or of two slot keys of one address.

A search returns it: it reads the addresses of the state and of the lists.

At each address, it reads the slot keys that the state holds and those that the lists write.

Source: Synchronization Algorithm of [snap][snap], step 3.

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

/-- Two different addresses, or two different slot keys of one address, with one Keccak-256 hash.

The search reads the addresses that the state and the list hold.

At each of them, it reads the slot keys that the state holds and those that the list writes. -/
def findFlatCollision (state : State) (bal : BlockAccessList) : Option (ByteArray × ByteArray) :=
  -- Each address with an account or with storage, and the address of each entry of the list.
  let addresses := state.accounts.keys ++ state.storage.keys ++ bal.map (·.address)
  -- The slot keys in the storage of an address, and those that its entries write.
  let slotKeys (address : Address) := (state.storage.getD address ∅).keys ++
    (bal.filter (·.address = address)).flatMap fun changes => changes.wordsAfter.map (·.1)
  (findKeyCollision keccak256 (addresses.map fun address => ⟨address.toArray⟩)).or
    (addresses.findSome? fun address =>
      findKeyCollision keccak256 ((slotKeys address).map fun key => ⟨key.toArray⟩))

/-- Every pair that the search returns is a collision. -/
theorem findFlatCollision_valid {state : State} {bal : BlockAccessList}
    {pair : ByteArray × ByteArray} (found : findFlatCollision state bal = some pair) :
    IsCollision keccak256 pair := by
  rcases Option.or_eq_some_iff.mp found with found | ⟨-, found⟩
  · exact findKeyCollision_valid _ _ found
  · obtain ⟨_, -, found⟩ := List.exists_of_findSome?_eq_some found
    exact findKeyCollision_valid _ _ found

/-- The search finds nothing in a state with no account and no storage, for an empty list. -/
theorem findFlatCollision_empty :
    findFlatCollision { accounts := ∅, storage := ∅, code := ∅ } [] = none := by
  have noAccounts : (∅ : Std.ExtTreeMap Address Account).keys = [] :=
    Std.ExtTreeMap.keys_eq_nil_iff.mpr rfl
  have noStorage : (∅ : Std.ExtTreeMap Address (Std.ExtTreeMap Bytes32 U256)).keys = [] :=
    Std.ExtTreeMap.keys_eq_nil_iff.mpr rfl
  simp [findFlatCollision, findKeyCollision, noAccounts, noStorage]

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
  have storage : ∀ address ∈ state.storage.map (fun _ slots => underHashes slots),
      addresses address := fun other member => known.storage other (by simpa using member)
  have account : (ofState state).accounts[keyHash changes.address]? =
      state.accounts[changes.address]? := getElem?_underHashes apart known.accounts address
  have before : (ofState state).storage.getD (keyHash changes.address) ∅ =
      underHashes (state.storage.getD changes.address ∅) := by
    rw [Std.ExtTreeMap.getD_eq_getD_getElem?, Std.ExtTreeMap.getD_eq_getD_getElem?]
    refine (congrArg (Option.getD · ∅) (getElem?_underHashes apart storage address)).trans ?_
    rw [Std.ExtTreeMap.getElem?_map]
    cases state.storage[changes.address]? <;> rfl
  have slots := applySlots_underHashes (apartSlots _ address) (known.slots changes.address) words
  rw [applyAccountChanges_eq]
  simp only [applyAccountChanges, account, before, slots, isEmpty_underHashes]
  simp only [ofState, map_write, FlatState.mk.injEq, and_true]
  exact ⟨write_underHashes apart known.accounts address _ _,
    write_underHashes apart storage address _ _⟩

/-! ## Whole lists -/

/-- The entries of a list change the flat state of a state into that of the state after them. -/
private theorem applyAccessList_ofState_of_apart
    -- No two different addresses of the first set have one hash.
    (apart : Apart addresses)
    -- No two different slot keys of one address have one hash.
    (apartSlots : ∀ address, addresses address → Apart (slotKeys address))
    -- The sets have the addresses and the slot keys of the state.
    (known : Known addresses slotKeys state)
    -- They have the address of each entry of the list, and each slot key that it writes.
    {bal : BlockAccessList} (listed : ∀ changes ∈ bal, addresses changes.address ∧
      ∀ key ∈ Std.ExtTreeMap.ofList changes.wordsAfter compare, slotKeys changes.address key) :
    -- The list, applied to the flat state, gives the flat state of the state after the list.
    (ofState state).applyAccessList bal = ofState (Blocks.applyAccessList state bal) := by
  unfold applyAccessList Blocks.applyAccessList
  induction bal generalizing state with
  | nil => rfl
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
    obtain ⟨addresses, slotKeys⟩ := Option.or_eq_none_iff.mp search
    refine .inl (applyAccessList_ofState_of_apart (apart_of_findKeyCollision addresses)
      (fun address inside => apart_of_findKeyCollision
        (List.findSome?_eq_none_iff.mp slotKeys address inside)) ?_ fun changes member => ⟨?_, ?_⟩)
    -- The search reads each address and each slot key of the state.
    · exact {
        accounts := fun address inside => List.mem_append_left _
          (List.mem_append_left _ (Std.ExtTreeMap.mem_keys.mpr inside))
        storage := fun address inside => List.mem_append_left _
          (List.mem_append_right _ (Std.ExtTreeMap.mem_keys.mpr inside))
        slots := fun address key inside =>
          List.mem_append_left _ (Std.ExtTreeMap.mem_keys.mpr inside) }
    -- It reads the address of each entry.
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨changes, member, rfl⟩)
    -- It reads each slot key that the entry writes.
    · exact fun key inside => List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨changes, List.mem_filter.mpr ⟨member, by simp⟩, by simpa using inside⟩)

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

end FlatState

end EthLib.Execution.Network
