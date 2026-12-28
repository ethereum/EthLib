module

public import EthLib.Execution.Proofs.Network.SnapRangeBinding
public import EthLib.Execution.Proofs.State.Agreement
public import EthLib.Execution.State.Root
import EthLib.Execution.Proofs.State.Account
import EthLib.Execution.Proofs.State.Root
import EthLib.Serialization.Proofs.Rlp.Codec

/-!
# Proofs: an accepted snap range is a part of the state

An accepted answer has the right account at each covered address, or word at each covered slot.

So what a node takes from it is a part of the state, and misses nothing there.

The only other case is a Keccak-256 collision.

By GetAccountRange (0x00), a proof of the starting hash prevents a reply that skips ahead.

Source: [`execution/snap.md`][snap], from AccountRange (0x01) to StorageRanges (0x03).

[snap]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/snap.md
-/

@[expose] public section

namespace EthLib.Execution.Network

open EthLib.Base
open EthLib.Cryptography.Hash (IsCollision)
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Execution.State
open EthLib.Execution.Trie
open EthLib.Serialization.Rlp

/-! ## What an accepted answer says -/

/-- The hashes that an accepted range covers: from `start` to its last entry, with hash `last?`.

If the check shows that no key follows, it covers every hash from `start` on. -/
def RangeAnswer.Covers (answer : RangeAnswer) (start : Hash32) (last? : Option Hash32)
    (hash : Hash32) : Prop :=
  -- The empty reply of a peer without the state covers no hash.
  answer ≠ .noState ∧ bytesToNibbleList ⟨start.toArray⟩ ≤ bytesToNibbleList ⟨hash.toArray⟩ ∧
    -- A proof with no entry covers every hash from `start` on, and the trie has no key there.
    (answer = .toEnd ∨ last?.all fun last =>
      bytesToNibbleList ⟨hash.toArray⟩ ≤ bytesToNibbleList ⟨last.toArray⟩)

/-- The account that an AccountRange answer has for an address, with its storage root. -/
def accountAt? (accounts : List (RangeEntry Item)) (address : Address) :
    Option (Account × Hash32) :=
  (accounts.find? fun entry => entry.hash = keccak256 ⟨address.toArray⟩).bind fun entry =>
    (fullAccount entry.data).bind fun value => (decodeAccount value).toOption

/-- The word that one range of a StorageRanges answer has for a key. -/
def wordAt? (range : List (RangeEntry ByteArray)) (key : Bytes32) : Option U256 :=
  (range.find? fun entry => entry.hash = keccak256 ⟨key.toArray⟩).bind fun entry =>
    (Codec.decode entry.data : Except RlpError U256).toOption

/-- The range search at one hash returns two trie nodes with one Keccak-256 hash.

`data` holds the keys and the values of the plain trie, whose keys are already hashes. -/
def RangeCollides (data : List (ByteArray × ByteArray)) (root' start : Hash32)
    (entries : List (Hash32 × ByteArray)) (proof : List ByteArray) (hash : Hash32) : Prop :=
  ∃ pair, findRangeCollision keccak256 { secured := false, data } root' start entries proof hash =
    some pair ∧ IsCollision keccak256 pair

/-- A Keccak-256 collision that the check of a range can meet at one key.

`data` holds the keys and the values of the secured trie. -/
def CollidesInRange (data : List (ByteArray × ByteArray)) (root' start : Hash32)
    (entries : List (Hash32 × ByteArray)) (proof : List ByteArray) (key : ByteArray) : Prop :=
  -- The range search returns two trie nodes with one hash, one of the range and one of the trie.
  RangeCollides (data.map fun entry => (⟨(keccak256 entry.1).toArray⟩, entry.2)) root' start
      entries proof (keccak256 key) ∨
    -- Or the key search returns two keys with one hash, among the key and those of the trie.
    ∃ pair, findKeyCollision keccak256 (key :: data.map Prod.fst) = some pair ∧
      IsCollision keccak256 pair

/-- The value that an accepted range has for the hash of a key is that of the key in the trie. -/
private theorem find_key_or_collides {data : List (ByteArray × ByteArray)} {root' start : Hash32}
    {entries : List (Hash32 × ByteArray)} {proof : List ByteArray} {key : ByteArray}
    {value : Option ByteArray}
    -- The trie has the value `value` under the hash of the key, or there is a collision.
    (sound : (data.find? fun entry =>
        decide ((show Hash32 from keccak256 entry.1) = (show Hash32 from keccak256 key))).map
          Prod.snd = value ∨
      (∃ pair, findRangeCollision keccak256
        { secured := false, data := data.map fun entry => (⟨(keccak256 entry.1).toArray⟩, entry.2) }
        root' start entries proof (keccak256 key) = some pair ∧ IsCollision keccak256 pair) ∨
      ∃ pair, findPathCollision keccak256 { secured := true, data } = some pair ∧
        IsCollision keccak256 pair) :
    -- The trie has that value under the key itself, or there is a collision.
    (data.find? fun entry => entry.1 = key).map Prod.snd = value ∨
      CollidesInRange data root' start entries proof key := by
  cases search : findKeyCollision keccak256 (key :: data.map Prod.fst) with
  | some pair => exact .inr (.inr ⟨pair, search, findKeyCollision_valid keccak256 _ search⟩)
  | none =>
    -- Two different keys, among the key and those of the trie, have two hashes.
    have apart := hash_ne_of_findKeyCollision keccak256 _ search
    rcases sound with same | found | ⟨pair, found, collides⟩
    · refine .inl (.trans (congrArg _ (find?_congr data fun entry member => ?_)) same)
      exact decide_eq_decide.mpr ⟨fun same => by rw [same],
        fun same => Decidable.byContradiction fun ne =>
          apart _ (.tail _ (List.mem_map_of_mem member)) _ List.mem_cons_self ne same⟩
    · exact .inr (.inl found)
    · obtain ⟨first, second⟩ := mem_of_findKeyCollision keccak256 (data.map Prod.fst)
        (by simpa [findPathCollision] using found)
      exact absurd collides.2 (apart _ (.tail _ first) _ (.tail _ second) collides.1)

/-! ## Accounts -/

/-- An accepted AccountRange answer has the right account and storage root at a covered address.

The only other case is a Keccak-256 collision. -/
theorem accountAt?_of_verifyAccountRange
    -- A state, the entries of its trie and its root.
    {state : State} {data : List (ByteArray × ByteArray)} {root' : Hash32}
    -- An answer with its proof, the hash that it starts from, and what the check says.
    {accounts : List (RangeEntry Item)} {proof : List ByteArray} {start : Hash32}
    {answer : RangeAnswer} {address : Address}
    -- The trie of the state has the entries `data`.
    (hdata : stateEntries keccak256 state = .ok data)
    -- The state has the root `root'`.
    (hroot : stateRoot keccak256 state = .ok root')
    -- The check accepts the answer against that root.
    (hverify : verifyAccountRange root' start accounts proof = .ok answer)
    -- The answer covers the hash of the address.
    (covered : answer.Covers start (accounts.getLast?.map (·.hash)) (keccak256 ⟨address.toArray⟩)) :
    -- Case 1: the answer has what the state has at the address.
    (match state.getAccountOptional address with
      -- An account comes with the root of its storage, against which the node checks its slots.
      | some account => ∃ storageHash,
        storageRoot keccak256 (state.storage.getD address ∅) = .ok storageHash ∧
          accountAt? accounts address = some (account, storageHash)
      -- No account in the state is no account in the answer.
      | none => accountAt? accounts address = none) ∨
      -- Case 2: two trie nodes have one hash, or two addresses do.
      CollidesInRange data root' start
        (accounts.filterMap fun account =>
          (fullAccount account.data).map fun value => (account.hash, value))
        proof ⟨address.toArray⟩ := by
  obtain ⟨entries, hentries, htrie⟩ := stateRoot_eq_ok_iff.mp hroot
  cases hdata.symm.trans hentries
  refine (find_key_or_collides (verifyAccountRange_sound htrie (stateEntries_nodup hdata) hverify
    covered.1 _ covered.2.1 (covered.2.2.imp_right fun last => by
      simpa [Option.all_map, Function.comp_def] using last))).imp_left fun value => ?_
  have held : accountAt? accounts address =
      ((data.find? fun entry => entry.1 = ⟨address.toArray⟩).map Prod.snd).bind
        fun value => (decodeAccount value).toOption := by
    rw [value, Option.bind_assoc]
    rfl
  have found := find_stateEntries hdata address
  split at found
  · rename_i same
    obtain ⟨account, storageHash, stored, hstorage, encoded⟩ := found
    rw [held, same, show state.getAccountOptional address = some account from stored]
    exact ⟨storageHash, hstorage, by simp [decodeAccount_encodeAccount encoded, Except.toOption]⟩
  · rename_i same
    rw [held, same, show state.getAccountOptional address = none from found]
    rfl

/-- What a node takes from an accepted AccountRange answer is a part of the state.

It is a part on the addresses that the node reads, which form a finite list.

The only other case is a Keccak-256 collision at one of them. -/
theorem partOf_of_verifyAccountRange
    -- A state, and what the store of the node reads at each address, by the hash of the address.
    {state part : State}
    -- The addresses that the node reads, such as those of the blocks after the pivot.
    {addresses : List Address}
    -- The entries of the trie of the state, and its root.
    {data : List (ByteArray × ByteArray)} {root' : Hash32}
    -- An answer with its proof, the hash that it starts from, and what the check says.
    {accounts : List (RangeEntry Item)} {proof : List ByteArray} {start : Hash32}
    {answer : RangeAnswer}
    -- The trie of the state has the entries `data`.
    (hdata : stateEntries keccak256 state = .ok data)
    -- The state has the root `root'`.
    (hroot : stateRoot keccak256 state = .ok root')
    -- Assumed of the state, as on mainnet: no address without an account has a nonzero word.
    (noStorage : ∀ address key, state.getAccountOptional address = none →
      state.getStorage address key = 0)
    -- The check accepts the answer against that root.
    (hverify : verifyAccountRange root' start accounts proof = .ok answer)
    -- At each listed address that the answer covers, the node takes the account of the answer.
    (reads : ∀ address ∈ addresses,
      answer.Covers start (accounts.getLast?.map (·.hash)) (keccak256 ⟨address.toArray⟩) →
        part.getAccountOptional address = (accountAt? accounts address).map (·.1))
    -- The node takes no account at any other address.
    (outside : ∀ address : Address, ¬(address ∈ addresses ∧
      answer.Covers start (accounts.getLast?.map (·.hash)) (keccak256 ⟨address.toArray⟩)) →
        part.getAccountOptional address = none)
    -- The node takes no word of storage.
    (noWords : ∀ address key, StorageMap.slot part.storage address key = none) :
    -- Case 1: the node has a part of the state, which misses no listed account that it covers.
    part.PartOf (fun address => address ∈ addresses ∧
        answer.Covers start (accounts.getLast?.map (·.hash)) (keccak256 ⟨address.toArray⟩))
      -- Nor does it miss a slot of a listed address that the answer proves absent.
      (fun address _ => address ∈ addresses ∧
        answer.Covers start (accounts.getLast?.map (·.hash)) (keccak256 ⟨address.toArray⟩) ∧
          accountAt? accounts address = none) state ∨
      -- Case 2: take a listed address that the answer covers.
      ∃ address ∈ addresses,
        answer.Covers start (accounts.getLast?.map (·.hash)) (keccak256 ⟨address.toArray⟩) ∧
        -- There, two trie nodes have one hash, or two addresses do.
        CollidesInRange data root' start
          (accounts.filterMap fun account =>
            (fullAccount account.data).map fun value => (account.hash, value))
          proof ⟨address.toArray⟩ := by
  refine Classical.or_iff_not_imp_right.mpr fun intact => ?_
  have same : ∀ address, address ∈ addresses ∧
      answer.Covers start (accounts.getLast?.map (·.hash)) (keccak256 ⟨address.toArray⟩) →
        state.getAccountOptional address = part.getAccountOptional address := by
    rintro address ⟨listed, covered⟩
    have held := (accountAt?_of_verifyAccountRange hdata hroot hverify covered).resolve_right
      fun found => intact ⟨address, listed, covered, found⟩
    rw [reads address listed covered]
    split at held
    · obtain ⟨_, -, held⟩ := held
      rw [held, ‹state.getAccountOptional address = _›]
      rfl
    · rw [held, ‹state.getAccountOptional address = _›]
      rfl
  refine ⟨fun address found held => ?_, fun address key word held => ?_, ⟨same, ?_⟩⟩
  · by_cases covered : address ∈ addresses ∧
      answer.Covers start (accounts.getLast?.map (·.hash)) (keccak256 ⟨address.toArray⟩)
    · exact (same address covered).trans held
    · cases (outside address covered).symm.trans held
  · cases (noWords address key).symm.trans held
  · rintro address key ⟨listed, covered, absent⟩
    have missing := (same address ⟨listed, covered⟩).trans (reads address listed covered)
    rw [noStorage address key (missing.trans (congrArg _ absent))]
    simp [State.getStorage, noWords]

/-! ## Slots -/

/-- The slot hashes that the range at place `index` of a StorageRanges answer covers.

An account with no range in the answer has no covered hash. -/
def RangeAnswer.CoversSlotHash (answer : RangeAnswer) (roots : List Hash32) (start : Hash32)
    (ranges : List (List (RangeEntry ByteArray))) (index : Nat) (hash : Hash32) : Prop :=
  -- By GetStorageRanges (0x02), each range but the last is a whole storage, so it covers every key.
  (answer ≠ .noState ∧ index + 1 < ranges.length) ∨
    -- In EthLib's reading of GetStorageRanges (0x02), a request for several accounts starts at 0.
    (index + 1 = ranges.length ∧
      answer.Covers (if roots.length = 1 then start else Vector.replicate 32 0)
        ((ranges[index]?.bind List.getLast?).map (·.hash)) hash)

/-- The slot keys that the range at place `index` of a StorageRanges answer covers, by their hash. -/
def RangeAnswer.CoversSlot (answer : RangeAnswer) (roots : List Hash32) (start : Hash32)
    (ranges : List (List (RangeEntry ByteArray))) (index : Nat) (key : Bytes32) : Prop :=
  answer.CoversSlotHash roots start ranges index (keccak256 ⟨key.toArray⟩)

/-- What a node takes from one range of an accepted StorageRanges answer is a part of the state.

It is a part on the slot keys that the node reads, which form a finite list.

The only other case is a Keccak-256 collision at one of them. -/
theorem partOf_of_verifyStorageRanges
    -- A state, and what the store of the node reads at each slot, by its hashes.
    {state part : State}
    -- The slot keys that the node reads, such as those of the blocks after the pivot.
    {keys : List Bytes32}
    -- An address, the entries of its storage trie, and the root of that trie.
    {address : Address} {data : List (ByteArray × ByteArray)} {root' : Hash32}
    -- The storage roots and the starting hash of the request.
    {roots : List Hash32} {start : Hash32}
    -- An answer with its proof, and what the check says.
    {slots ranges : List (List (RangeEntry ByteArray))} {proof : List ByteArray}
    {answer : RangeAnswer} {index : Nat} {range : List (RangeEntry ByteArray)}
    -- The storage trie of the address has the entries `data`.
    (hdata : storageEntries (state.storage.getD address ∅) = .ok data)
    -- The storage of the address has the root `root'`.
    (hroot : storageRoot keccak256 (state.storage.getD address ∅) = .ok root')
    -- The check accepts the answer against the requested roots.
    (hverify : verifyStorageRanges roots start slots proof = .ok answer)
    -- The ranges are those of the answer, or one empty range when it holds a proof alone.
    (hranges : ranges = if slots.isEmpty then [[]] else slots)
    -- The range at place `index` is `range`.
    (hrange : ranges[index]? = some range)
    -- The root at place `index` is that of the address.
    (hrootIndex : roots[index]? = some root')
    -- At each listed key that the range covers, the node takes the word of the range.
    (reads : ∀ key ∈ keys, answer.CoversSlot roots start ranges index key →
      StorageMap.slot part.storage address key = wordAt? range key)
    -- The node takes no other word.
    (outside : ∀ other key,
      ¬(other = address ∧ key ∈ keys ∧ answer.CoversSlot roots start ranges index key) →
      StorageMap.slot part.storage other key = none)
    -- The node takes no account.
    (noAccounts : ∀ other, part.getAccountOptional other = none) :
    -- Case 1: the node has a part of the state, which misses no listed word that the range covers.
    part.PartOf (fun _ => False)
        (fun other key =>
          other = address ∧ key ∈ keys ∧ answer.CoversSlot roots start ranges index key) state ∨
      -- Case 2: take a listed slot key that the range covers.
      ∃ key ∈ keys, answer.CoversSlot roots start ranges index key ∧
        -- There, two trie nodes have one hash, or two slot keys do.
        CollidesInRange data root' (if roots.length = 1 then start else Vector.replicate 32 0)
          (range.map fun slot => (slot.hash, slot.data))
          (if index + 1 < ranges.length then [] else proof) ⟨key.toArray⟩ := by
  refine Classical.or_iff_not_imp_right.mpr fun intact => ?_
  obtain ⟨entries, hentries, htrie⟩ := storageRoot_eq_ok_iff.mp hroot
  cases hdata.symm.trans hentries
  have same : ∀ key ∈ keys, answer.CoversSlot roots start ranges index key →
      state.getStorage address key = (wordAt? range key).getD 0 := fun key listed covered => by
    have value := (find_key_or_collides (verifyStorageRanges_sound hverify
      (covered.elim (·.1) (·.2.1)) hranges hrange hrootIndex htrie (storageEntries_nodup hdata) _
      (covered.imp (·.2) fun ⟨_, _, after, before⟩ => ⟨after, before.imp_right fun last => by
        simpa [hrange, Option.all_map, Function.comp_def] using last⟩))).resolve_right
      fun found => intact ⟨key, listed, covered, found⟩
    have held : wordAt? range key =
        ((data.find? fun entry => entry.1 = ⟨key.toArray⟩).map Prod.snd).bind
          fun value => (Codec.decode value : Except RlpError U256).toOption := by
      rw [value, Option.bind_map]
      rfl
    have found := find_storageEntries hdata key
    rw [← getD_storage, held]
    split at found
    · rename_i same
      obtain ⟨word, stored, -, encoded⟩ := found
      rw [same, stored]
      simp [Codec.decode_encode encoded, Except.toOption]
    · -- The trie has no word there, so the word is 0.
      rename_i same
      rw [same, found]
      rfl
  refine ⟨fun other found held => ?_, fun other key word held => ?_, ⟨nofun, ?_⟩⟩
  · cases (noAccounts other).symm.trans held
  · by_cases covered : other = address ∧ key ∈ keys ∧ answer.CoversSlot roots start ranges index key
    · obtain ⟨rfl, listed, covered⟩ := covered
      rw [same key listed covered, ← reads key listed covered, held]
      rfl
    · cases (outside other key covered).symm.trans held
  · rintro other key ⟨rfl, listed, covered⟩
    rw [same key listed covered, ← reads key listed covered]
    rfl

end EthLib.Execution.Network
