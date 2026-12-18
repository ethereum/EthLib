module

public import EthLib.Execution.Proofs.Network.Snap
public import EthLib.Execution.Proofs.Network.SnapRange
public import EthLib.Execution.Proofs.Trie.RangeComplete

/-!
# Proofs: honest snap ranges pass the checks

As for the range check of a trie, honest answers pass unless the node search returns a collision.

An honest answer lists the keys by increasing hash, the order of a secured trie.

So the keys of each trie have distinct hashes.

The requests are [GetAccountRange (0x00)][get-account] and [GetStorageRanges (0x02)][get-storage].

The answers are in [AccountRange (0x01)][account] and [StorageRanges (0x03)][storage].

The slim form of an account is in [Data format][format].

[get-account]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/snap.md#getaccountrange-0x00
[account]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/snap.md#accountrange-0x01
[get-storage]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/snap.md#getstorageranges-0x02
[storage]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/snap.md#storageranges-0x03
[format]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/snap.md#data-format
-/

@[expose] public section

namespace EthLib.Execution.Network

open EthLib.Base
open EthLib.Cryptography.Hash (IsCollision)
open EthLib.Execution.Trie
open EthLib.Cryptography.Hash.Keccak
open EthLib.Serialization.Rlp

/-- An account, its key, and its successful full encoding.

Encoding success is explicit because an account nonce is an unbounded natural number. -/
structure AccountRangeWitness where
  /-- The address whose hash is the account's path. -/
  key : ByteArray
  /-- The account held at the address. -/
  account : State.Account
  /-- The root of the account's storage trie. -/
  storageRoot : Hash32
  /-- The full encoding held in the state trie. -/
  full : ByteArray
  /-- The stored bytes encode the same account in full form. -/
  encode_full : State.encodeAccount account storageRoot = .ok full

/-- The key and full encoding of an account in the secured trie. -/
def AccountRangeWitness.trieEntry (a : AccountRangeWitness) : ByteArray × ByteArray :=
  (a.key, a.full)

/-- The hashed key and full encoding used by the range check. -/
def AccountRangeWitness.hashedEntry (a : AccountRangeWitness) : Hash32 × ByteArray :=
  (keccak256 a.key, a.full)

/-- The hashed key and slim form sent in an AccountRange answer. -/
def AccountRangeWitness.rangeEntry (a : AccountRangeWitness) : RangeEntry Item :=
  { hash := keccak256 a.key, data := slimAccount a.account a.storageRoot }

/-- The account check accepts a range whose conversion and trie check succeed. -/
private theorem verifyAccountRange_of_checks {root' start : Hash32}
    -- Take the sent accounts, their full entries, the proof and the flag of more keys.
    {accounts : List (RangeEntry Item)} {entries : List (Hash32 × ByteArray)}
    {proof : List ByteArray} {more : Bool}
    -- The answer holds an account or a proof node, so it is not the empty reply.
    (hstate : accounts ≠ [] ∨ proof ≠ [])
    -- Every slim account converts to its full form, which gives the entries in order.
    (hconvert : accounts.mapM (fun entry => do
      let some value := fullAccount entry.data
        | Except.error (SnapRangeError.slimAccount entry.hash)
      Except.ok (entry.hash, value)) = .ok entries)
    -- The range check of the trie accepts the entries and returns the flag `more`.
    (hcheck : verifyRange keccak256 root' start entries proof = .ok more) :
    -- The account check accepts the answer, with the outcome that `more` gives.
    verifyAccountRange root' start accounts proof = .ok (.ofMore more) := by
  have hempty : (accounts.isEmpty && proof.isEmpty) = false := by
    rcases hstate with h | h <;> simp [h]
  simp only [verifyAccountRange, hempty, Bool.false_eq_true, ↓reduceIte]
  erw [hconvert]
  simp [hcheck, Except.mapError, bind, Except.bind]
  rfl

/-- The account conversion gives the full encodings, in order. -/
private theorem mapM_accountRangeWitness (data : List AccountRangeWitness) :
    (data.map AccountRangeWitness.rangeEntry).mapM (fun entry => do
      let some value := fullAccount entry.data
        | Except.error (SnapRangeError.slimAccount entry.hash)
      Except.ok (entry.hash, value)) = .ok (data.map AccountRangeWitness.hashedEntry) := by
  rw [List.mapM_map]
  apply mapM_eq_ok_map
  intro a _
  simp [AccountRangeWitness.rangeEntry, AccountRangeWitness.hashedEntry,
    fullAccount_slimAccount a.encode_full]

/-- The honest nonempty AccountRange from a secured trie passes, or a node collision is found. -/
theorem verifyAccountRange_complete {data sent : List AccountRangeWitness} {root' : Hash32}
    -- Take the starting hash, the number of accounts sent, and the last account sent.
    (start : Hash32) (count : Nat) {last : AccountRangeWitness}
    -- Take the proof of the start, the proof of the last account, and the sent proof.
    {first second proof : List ByteArray}
    -- The secured trie of the accounts has the root `root'`.
    (hroot : root keccak256 { secured := true, data := data.map AccountRangeWitness.trieEntry } =
        .ok root')
    -- The accounts are listed by strictly increasing hash of their address.
    (hsorted : strictlyIncreasing (data.map fun a =>
      bytesToNibbleList ⟨(keccak256 a.key).toArray⟩) = true)
    -- The sent accounts are the first `count` accounts whose hash is at or after the start.
    (hsent : sent = (data.filter fun a => bytesToNibbleList ⟨start.toArray⟩ ≤
      bytesToNibbleList ⟨(keccak256 a.key).toArray⟩).take count)
    -- The answer sends at least one account, and `last` is the last one.
    (hlast : sent.getLast? = some last)
    -- The proof of the start is `first`, in the plain trie of hashed keys with the same root.
    (hfirst : getProof keccak256
      { secured := false, data := data.map fun a => (⟨(keccak256 a.key).toArray⟩, a.full) }
      ⟨start.toArray⟩ = .ok first)
    -- The proof of the last account, in the same plain trie, is `second`.
    (hsecond : getProof keccak256
      { secured := false, data := data.map fun a => (⟨(keccak256 a.key).toArray⟩, a.full) }
      ⟨(keccak256 last.key).toArray⟩ = .ok second)
    -- The sent proof contains every node of both proofs.
    (hproof : ∀ x ∈ first ++ second, x ∈ proof) :
    -- The slim forms pass after conversion, with more keys exactly when an account follows `last`.
    verifyAccountRange root' start (sent.map AccountRangeWitness.rangeEntry) proof =
        .ok (.ofMore (data.any fun a => bytesToNibbleList ⟨(keccak256 last.key).toArray⟩ <
          bytesToNibbleList ⟨(keccak256 a.key).toArray⟩)) ∨
      -- Otherwise the node search, run on the honest proofs and the sent proof, returns a pair.
      ∃ pair, findCrossCollision keccak256 (first ++ second) proof = some pair ∧
        -- The two nodes of the pair differ and have the same hash.
        IsCollision keccak256 pair := by
  rw [root_secured_eq_plain keccak256] at hroot
  have hroot' : root keccak256
      ⟨false, (data.map AccountRangeWitness.hashedEntry).map fun e => (⟨e.1.toArray⟩, e.2)⟩ =
      .ok root' := by
    simpa [List.map_map, Function.comp_def, AccountRangeWitness.trieEntry,
      AccountRangeWitness.hashedEntry] using hroot
  have hentries : ((data.map AccountRangeWitness.hashedEntry).filter fun entry =>
      bytesToNibbleList ⟨start.toArray⟩ ≤ bytesToNibbleList ⟨entry.1.toArray⟩).take count =
      sent.map AccountRangeWitness.hashedEntry := by
    simp [hsent, List.filter_map, List.map_take, Function.comp_def,
      AccountRangeWitness.hashedEntry]
    rfl
  have h := verifyRange_complete keccak256 start count
    (data := data.map AccountRangeWitness.hashedEntry)
    (last := last.hashedEntry) hroot'
    (by simpa [List.map_map, Function.comp_def, AccountRangeWitness.hashedEntry] using hsorted)
    (by rw [hentries, List.getLast?_map, hlast]; rfl)
    (by simpa [List.map_map, Function.comp_def, AccountRangeWitness.hashedEntry] using hfirst)
    (by simpa [List.map_map, Function.comp_def, AccountRangeWitness.hashedEntry] using hsecond)
    hproof
  rcases h with hcheck | hcollision
  · refine .inl (verifyAccountRange_of_checks (.inl ?_) (mapM_accountRangeWitness sent) ?_)
    · intro hempty
      have := congrArg List.isEmpty hempty
      have hne : sent ≠ [] := by intro h; simp [h] at hlast
      simp [hne] at this
    · rw [hentries] at hcheck
      simp only [List.any_map, AccountRangeWitness.hashedEntry] at hcheck
      exact hcheck
  · exact .inr hcollision

/-- An empty honest AccountRange passes, or the node search returns a collision. -/
theorem verifyAccountRange_complete_nil {data : List AccountRangeWitness} {root' : Hash32}
    -- Take the starting hash, the proof of the start, and the sent proof.
    (start : Hash32) {first proof : List ByteArray}
    -- The secured trie of the accounts has the root `root'`.
    (hroot : root keccak256 { secured := true, data := data.map AccountRangeWitness.trieEntry } =
        .ok root')
    -- The accounts are listed by strictly increasing hash of their address.
    (hsorted : strictlyIncreasing (data.map fun a =>
      bytesToNibbleList ⟨(keccak256 a.key).toArray⟩) = true)
    -- The trie holds no account at or after the start: every hash is less than the start.
    (hnone : ∀ a ∈ data,
      bytesToNibbleList ⟨(keccak256 a.key).toArray⟩ < bytesToNibbleList ⟨start.toArray⟩)
    -- The proof of the start is `first`, in the plain trie of hashed keys with the same root.
    (hfirst : getProof keccak256
      { secured := false, data := data.map fun a => (⟨(keccak256 a.key).toArray⟩, a.full) }
      ⟨start.toArray⟩ = .ok first)
    -- The sent proof contains the proof of the start, possibly with other nodes.
    (hproof : ∀ x ∈ first, x ∈ proof) :
    -- The check accepts no account with that proof, and the range reaches the end of the trie.
    verifyAccountRange root' start [] proof = .ok .toEnd ∨
      -- Otherwise the node search, run on the honest proofs and the sent proof, returns a pair.
      ∃ pair, findCrossCollision keccak256 first proof = some pair ∧
        -- The two nodes of the pair differ and have the same hash.
        IsCollision keccak256 pair := by
  rw [root_secured_eq_plain keccak256] at hroot
  have hroot' : root keccak256
      ⟨false, (data.map AccountRangeWitness.hashedEntry).map fun e => (⟨e.1.toArray⟩, e.2)⟩ =
      .ok root' := by
    simpa [List.map_map, Function.comp_def, AccountRangeWitness.trieEntry,
      AccountRangeWitness.hashedEntry] using hroot
  have h := verifyRange_complete_nil keccak256 start
    (data := data.map AccountRangeWitness.hashedEntry) hroot'
    (by simpa [List.map_map, Function.comp_def, AccountRangeWitness.hashedEntry] using hsorted)
    (by
      intro entry hentry
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hentry
      exact hnone a ha)
    (by simpa [List.map_map, Function.comp_def, AccountRangeWitness.hashedEntry] using hfirst)
    hproof
  rcases h with hcheck | hcollision
  · have hne : proof ≠ [] := by
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (getProof_ne_nil hfirst)
      exact List.ne_nil_of_mem (hproof x hx)
    exact .inl (verifyAccountRange_of_checks (.inr hne) rfl hcheck)
  · exact .inr hcollision

/-- An honest whole state trie passes without a proof. -/
theorem verifyAccountRange_whole {data : List AccountRangeWitness} {root' : Hash32}
    -- Take the starting hash.
    (start : Hash32)
    -- The secured trie of the accounts has the root `root'`.
    (hroot : root keccak256 { secured := true, data := data.map AccountRangeWitness.trieEntry } =
        .ok root')
    -- The accounts are listed by strictly increasing hash of their address.
    (hsorted : strictlyIncreasing (data.map fun a =>
      bytesToNibbleList ⟨(keccak256 a.key).toArray⟩) = true)
    -- Every account is at or after the start.
    (hstart : ∀ a ∈ data,
      bytesToNibbleList ⟨start.toArray⟩ ≤ bytesToNibbleList ⟨(keccak256 a.key).toArray⟩) :
    -- The slim forms pass: an empty trie is the no-state reply, any other reaches the trie's end.
    verifyAccountRange root' start (data.map AccountRangeWitness.rangeEntry) [] =
      .ok (if data.isEmpty then .noState else .toEnd) := by
  by_cases hnil : data = []
  · subst hnil
    rfl
  have hne : data.map AccountRangeWitness.rangeEntry ≠ [] := by simpa using hnil
  simp only [List.isEmpty_eq_false_iff.mpr hnil, Bool.false_eq_true, ↓reduceIte]
  rw [root_secured_eq_plain keccak256] at hroot
  change verifyAccountRange root' start (data.map AccountRangeWitness.rangeEntry) [] =
    .ok (.ofMore false)
  apply verifyAccountRange_of_checks (.inl hne) (mapM_accountRangeWitness data)
  apply verifyRange_whole keccak256 start
  · simpa [List.map_map, Function.comp_def, AccountRangeWitness.trieEntry,
      AccountRangeWitness.hashedEntry] using hroot
  · simpa [List.map_map, Function.comp_def, AccountRangeWitness.hashedEntry] using hsorted
  · intro entry hentry
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hentry
    exact hstart a ha

/-! ## Storage ranges -/

/-- The slots of a storage trie with hashed keys, as a StorageRanges answer sends them. -/
def storageRangeEntries (data : List (ByteArray × ByteArray)) : List (RangeEntry ByteArray) :=
  data.map fun entry => { hash := keccak256 entry.1, data := entry.2 }

/-- The whole secured storage trie passes the range check without a proof. -/
private theorem verifyRange_storage_whole {data : List (ByteArray × ByteArray)}
    -- Take the root of the storage trie and the start of the range.
    {root' start : Hash32}
    -- The secured trie of the slots has the root `root'`.
    (hroot : root keccak256 { secured := true, data } = .ok root')
    -- The slots are listed by strictly increasing hash of their key.
    (hsorted : strictlyIncreasing (data.map fun entry =>
      bytesToNibbleList ⟨(keccak256 entry.1).toArray⟩) = true)
    -- Every slot is at or after the start.
    (hstart : ∀ entry ∈ data,
      bytesToNibbleList ⟨start.toArray⟩ ≤ bytesToNibbleList ⟨(keccak256 entry.1).toArray⟩) :
    -- The range check accepts all the hashed slots with no proof, and reports no key after them.
    verifyRange keccak256 root' start
      ((storageRangeEntries data).map fun entry => (entry.hash, entry.data)) [] = .ok false := by
  simp only [storageRangeEntries, List.map_map, Function.comp_def]
  apply verifyRange_whole keccak256 start
  · simpa [root_secured_eq_plain keccak256, storageRangeEntries, List.map_map,
      Function.comp_def] using hroot
  · simpa [storageRangeEntries, List.map_map, Function.comp_def] using hsorted
  · intro entry hentry
    obtain ⟨original, horiginal, rfl⟩ := List.mem_map.mp hentry
    exact hstart original horiginal

/-- The storage check passes when each earlier range is whole and the last range passes. -/
private theorem verifyStorageRanges_of_checks {roots : List Hash32} {start first : Hash32}
    -- Take the sent ranges and the sent proof.
    {slots : List (List (RangeEntry ByteArray))} {proof : List ByteArray}
    -- Take the root and the slots of the last range, and the flag of more keys.
    {lastRoot : Hash32} {lastRange : List (RangeEntry ByteArray)} {more : Bool}
    -- The answer holds at least one range.
    (hslots : slots ≠ [])
    -- The answer holds at most one range for each requested account.
    (hlength : slots.length ≤ roots.length)
    -- Each range starts at the requested start for one account, and at the zero hash for several.
    (hfirst : first = if roots.length = 1 then start else Vector.replicate 32 0)
    -- The last answered range has the root `lastRoot` and the slots `lastRange`.
    (hlast : (roots.zip slots).getLast? = some (lastRoot, lastRange))
    -- Each earlier range passes the range check with no proof and no key after it.
    (hwhole : ∀ pair ∈ (roots.zip slots).dropLast,
      verifyRange keccak256 pair.1 first
        (pair.2.map fun entry => (entry.hash, entry.data)) [] = .ok false)
    -- The last range passes the range check with the sent proof and returns the flag `more`.
    (hcheck : verifyRange keccak256 lastRoot first
      (lastRange.map fun entry => (entry.hash, entry.data)) proof = .ok more) :
    -- The storage check accepts the answer, with the outcome that `more` gives.
    verifyStorageRanges roots start slots proof = .ok (.ofMore more) := by
  have hloop : forIn (roots.zip slots).dropLast PUnit.unit
      (fun (pair : Hash32 × List (RangeEntry ByteArray)) (_ : PUnit) => (do
        discard ((verifyRange keccak256 pair.1 first
          (pair.2.map fun entry => (entry.hash, entry.data)) []).mapError SnapRangeError.range)
        pure (.yield PUnit.unit) : Except SnapRangeError (ForInStep PUnit))) = .ok PUnit.unit := by
    have hnd : ∀ pair : Hash32 × List (RangeEntry ByteArray),
        (do
          discard ((verifyRange keccak256 pair.1 first
            (pair.2.map fun entry => (entry.hash, entry.data)) []).mapError SnapRangeError.range)
          pure (.yield PUnit.unit) : Except SnapRangeError (ForInStep PUnit)) ≠
            Except.ok (ForInStep.done PUnit.unit) := by
      intro pair h
      obtain ⟨_, -, h⟩ := bind_ok_iff.mp h
      cases h
    apply (forIn_unit_ok_iff hnd).mpr
    intro pair hpair
    simp [hwhole pair hpair, Except.mapError, discard, Functor.mapConst, Except.map,
      bind, Except.bind]
    rfl
  simp only [verifyStorageRanges, List.isEmpty_eq_false_iff.mpr hslots, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, Nat.not_lt.mpr hlength]
  rw [← hfirst]
  rw [hloop]
  simp [hlast, hcheck, Except.mapError, bind, Except.bind]
  rfl

/-- Whole secured tries before a checked last range pass the storage check. -/
private theorem verifyStorageRanges_of_secured_last
    -- These are the whole tries that the answer sends before its last range, which may be partial.
    (whole : List (Hash32 × List (ByteArray × ByteArray)))
    -- Take the last trie's root, the requested start, the range start, and the accounts after it.
    (root' start first : Hash32) (remaining : List Hash32)
    -- Take the slots of the last range, the sent proof and the flag of more keys.
    (lastRange : List (RangeEntry ByteArray)) (proof : List ByteArray) (more : Bool)
    -- The last range starts at the requested start for one account, at the zero hash for several.
    (hfirst : first = if (whole.map Prod.fst ++ root' :: remaining).length = 1 then start
      else Vector.replicate 32 0)
    -- Each whole trie has its root and lists its slots by strictly increasing hash of the key.
    (hwhole : ∀ entry ∈ whole, root keccak256 { secured := true, data := entry.2 } = .ok entry.1 ∧
      strictlyIncreasing (entry.2.map fun slot =>
        bytesToNibbleList ⟨(keccak256 slot.1).toArray⟩) = true)
    -- The last range passes the range check with the sent proof and returns the flag `more`.
    (hcheck : verifyRange keccak256 root' first
      (lastRange.map fun entry => (entry.hash, entry.data)) proof = .ok more) :
    -- The storage check accepts the whole tries then the last range, with the outcome of `more`.
    verifyStorageRanges (whole.map Prod.fst ++ root' :: remaining) start
        (whole.map (fun entry => storageRangeEntries entry.2) ++ [lastRange]) proof =
      .ok (.ofMore more) := by
  -- Unanswered accounts follow the last range and do not enter the checked prefix.
  have hzip : (whole.map Prod.fst ++ root' :: remaining).zip
      (whole.map (fun entry => storageRangeEntries entry.2) ++ [lastRange]) =
      whole.map (fun entry => (entry.1, storageRangeEntries entry.2)) ++
        [(root', lastRange)] := by
    rw [List.zip_append (by simp)]
    simp [List.zip_map']
  refine verifyStorageRanges_of_checks
    (lastRoot := root') (lastRange := lastRange) (by simp) (by simp) hfirst
    (by rw [hzip]; simp) ?_ hcheck
  · intro pair hpair
    rw [hzip, List.dropLast_concat] at hpair
    obtain ⟨entry, hentry, rfl⟩ := List.mem_map.mp hpair
    obtain ⟨hroot, hsorted⟩ := hwhole entry hentry
    apply verifyRange_storage_whole hroot hsorted
    intro slot hslot
    have hmany : (whole.map Prod.fst ++ root' :: remaining).length ≠ 1 := by
      have : 0 < whole.length := List.length_pos_of_mem hentry
      simp only [List.length_append, List.length_map, List.length_cons]
      omega
    rw [hfirst, ite_eq_right hmany]
    exact zeroHash_path_le _

/-- Honest StorageRanges pass for one account or several, or a node collision is found. -/
theorem verifyStorageRanges_complete
    -- These are the whole tries that the answer sends before its last range, which may be partial.
    (whole : List (Hash32 × List (ByteArray × ByteArray)))
    -- Take the last trie's root, the requested start, the range start, and the accounts after it.
    (root' start first : Hash32) (remaining : List Hash32)
    -- Take the slots of the last trie, the slots sent from it, and their number.
    {data sent : List (ByteArray × ByteArray)} (count : Nat)
    -- Take the last slot sent, the two proofs of the last range, and the sent proof.
    {last : ByteArray × ByteArray} {left right proof : List ByteArray}
    -- The last range starts at the requested start for one account, at the zero hash for several.
    (hfirst : first = if (whole.map Prod.fst ++ root' :: remaining).length = 1 then start
      else Vector.replicate 32 0)
    -- Each whole trie has its root and lists its slots by strictly increasing hash of the key.
    (hwhole : ∀ entry ∈ whole, root keccak256 { secured := true, data := entry.2 } = .ok entry.1 ∧
      strictlyIncreasing (entry.2.map fun slot =>
        bytesToNibbleList ⟨(keccak256 slot.1).toArray⟩) = true)
    -- The secured trie of the last slots has the root `root'`.
    (hroot : root keccak256 { secured := true, data } = .ok root')
    -- The last slots are listed by strictly increasing hash of their key.
    (hsorted : strictlyIncreasing (data.map fun slot =>
      bytesToNibbleList ⟨(keccak256 slot.1).toArray⟩) = true)
    -- The last range sends the first `count` slots of its trie from its start, by increasing hash.
    (hsent : sent = (data.filter fun slot => bytesToNibbleList ⟨first.toArray⟩ ≤
      bytesToNibbleList ⟨(keccak256 slot.1).toArray⟩).take count)
    -- The last range sends at least one slot, and `last` is the last one.
    (hlast : sent.getLast? = some last)
    -- The proof of the range start is `left`, in the plain trie of hashed keys.
    (hleft : getProof keccak256
      { secured := false, data := data.map fun slot => (⟨(keccak256 slot.1).toArray⟩, slot.2) }
      ⟨first.toArray⟩ = .ok left)
    -- The proof of the last slot sent, in the same plain trie, is `right`.
    (hright : getProof keccak256
      { secured := false, data := data.map fun slot => (⟨(keccak256 slot.1).toArray⟩, slot.2) }
      ⟨(keccak256 last.1).toArray⟩ = .ok right)
    -- The proof contains the proofs of the start of the last range and of its last slot.
    (hproof : ∀ x ∈ left ++ right, x ∈ proof) :
    -- The check accepts, with more keys exactly when the last trie holds a slot after `last`.
    verifyStorageRanges (whole.map Prod.fst ++ root' :: remaining) start
        (whole.map (fun entry => storageRangeEntries entry.2) ++ [storageRangeEntries sent])
        proof = .ok (.ofMore (data.any fun slot =>
          bytesToNibbleList ⟨(keccak256 last.1).toArray⟩ <
            bytesToNibbleList ⟨(keccak256 slot.1).toArray⟩)) ∨
      -- Otherwise the node search, run on the honest proofs and the sent proof, returns a pair.
      ∃ pair, findCrossCollision keccak256 (left ++ right) proof = some pair ∧
        -- The two nodes of the pair differ and have the same hash.
        IsCollision keccak256 pair := by
  have hentries : ((data.map fun slot => (keccak256 slot.1, slot.2)).filter fun entry =>
      bytesToNibbleList ⟨first.toArray⟩ ≤ bytesToNibbleList ⟨entry.1.toArray⟩).take count =
      sent.map fun slot => (keccak256 slot.1, slot.2) := by
    simp [hsent, List.filter_map, List.map_take, Function.comp_def]
  have h := verifyRange_complete keccak256 first count
    (data := data.map fun slot => (keccak256 slot.1, slot.2))
    (last := (keccak256 last.1, last.2))
    (by simpa [root_secured_eq_plain keccak256, List.map_map, Function.comp_def] using hroot)
    (by simpa [List.map_map, Function.comp_def] using hsorted)
    (by erw [hentries, List.getLast?_map, hlast]; rfl)
    (by simpa [List.map_map, Function.comp_def] using hleft)
    (by simpa [List.map_map, Function.comp_def] using hright) hproof
  rcases h with hcheck | hcollision
  · refine .inl (verifyStorageRanges_of_secured_last whole root' start first remaining
      (storageRangeEntries sent) proof _ hfirst hwhole ?_)
    erw [hentries] at hcheck
    simp only [List.any_map] at hcheck
    simp only [storageRangeEntries, List.map_map]
    exact hcheck
  · exact .inr hcollision

/-- An honest empty last storage range passes, or the node search returns a collision. -/
theorem verifyStorageRanges_complete_nil
    -- These are the whole tries that the answer sends before its last range, which may be partial.
    (whole : List (Hash32 × List (ByteArray × ByteArray)))
    -- Take the last trie's root, the requested start, the range start, and the accounts after it.
    (root' start first : Hash32) (remaining : List Hash32)
    -- Take the slots of the last trie, the proof of the range start, and the sent proof.
    {data : List (ByteArray × ByteArray)} {left proof : List ByteArray}
    -- The last range starts at the requested start for one account, at the zero hash for several.
    (hfirst : first = if (whole.map Prod.fst ++ root' :: remaining).length = 1 then start
      else Vector.replicate 32 0)
    -- Each whole trie has its root and lists its slots by strictly increasing hash of the key.
    (hwhole : ∀ entry ∈ whole, root keccak256 { secured := true, data := entry.2 } = .ok entry.1 ∧
      strictlyIncreasing (entry.2.map fun slot =>
        bytesToNibbleList ⟨(keccak256 slot.1).toArray⟩) = true)
    -- The secured trie of the last slots has the root `root'`.
    (hroot : root keccak256 { secured := true, data } = .ok root')
    -- The last slots are listed by strictly increasing hash of their key.
    (hsorted : strictlyIncreasing (data.map fun slot =>
      bytesToNibbleList ⟨(keccak256 slot.1).toArray⟩) = true)
    -- The last trie has no slot at or after the range start: every hash is less than it.
    (hnone : ∀ slot ∈ data,
      bytesToNibbleList ⟨(keccak256 slot.1).toArray⟩ < bytesToNibbleList ⟨first.toArray⟩)
    -- The proof of the range start is `left`, in the plain trie of hashed keys.
    (hleft : getProof keccak256
      { secured := false, data := data.map fun slot => (⟨(keccak256 slot.1).toArray⟩, slot.2) }
      ⟨first.toArray⟩ = .ok left)
    -- The sent proof contains the proof of the range start.
    (hproof : ∀ x ∈ left, x ∈ proof) :
    -- The check accepts the whole tries then an empty last range, which reaches the end.
    verifyStorageRanges (whole.map Prod.fst ++ root' :: remaining) start
        (whole.map (fun entry => storageRangeEntries entry.2) ++ [[]]) proof = .ok .toEnd ∨
      -- Otherwise the node search, run on the honest proofs and the sent proof, returns a pair.
      ∃ pair, findCrossCollision keccak256 left proof = some pair ∧
        -- The two nodes of the pair differ and have the same hash.
        IsCollision keccak256 pair := by
  have h := verifyRange_complete_nil keccak256 first
    (data := data.map fun slot => (keccak256 slot.1, slot.2))
    (by simpa [root_secured_eq_plain keccak256, List.map_map, Function.comp_def] using hroot)
    (by simpa [List.map_map, Function.comp_def] using hsorted)
    (by
      intro slot hslot
      obtain ⟨original, horiginal, rfl⟩ := List.mem_map.mp hslot
      exact hnone original horiginal)
    (by simpa [List.map_map, Function.comp_def] using hleft) hproof
  rcases h with hcheck | hcollision
  · exact .inl (verifyStorageRanges_of_secured_last whole root' start first remaining [] proof
      false hfirst hwhole hcheck)
  · exact .inr hcollision

/-- An honest storage answer containing only whole tries passes without a proof. -/
theorem verifyStorageRanges_whole
    -- These are the whole tries that the answer sends before the last trie.
    (whole : List (Hash32 × List (ByteArray × ByteArray)))
    -- Take the last trie's root, the requested start, the range start, and the accounts after it.
    (root' start first : Hash32) (remaining : List Hash32)
    -- Take the slots of the last trie.
    {data : List (ByteArray × ByteArray)}
    -- The last range starts at the requested start for one account, at the zero hash for several.
    (hfirst : first = if (whole.map Prod.fst ++ root' :: remaining).length = 1 then start
      else Vector.replicate 32 0)
    -- Each whole trie has its root and lists its slots by strictly increasing hash of the key.
    (hwhole : ∀ entry ∈ whole, root keccak256 { secured := true, data := entry.2 } = .ok entry.1 ∧
      strictlyIncreasing (entry.2.map fun slot =>
        bytesToNibbleList ⟨(keccak256 slot.1).toArray⟩) = true)
    -- The secured trie of the last slots has the root `root'`.
    (hroot : root keccak256 { secured := true, data } = .ok root')
    -- The last slots are listed by strictly increasing hash of their key.
    (hsorted : strictlyIncreasing (data.map fun slot =>
      bytesToNibbleList ⟨(keccak256 slot.1).toArray⟩) = true)
    -- Every slot of the last trie is at or after the range start.
    (hstart : ∀ slot ∈ data,
      bytesToNibbleList ⟨first.toArray⟩ ≤ bytesToNibbleList ⟨(keccak256 slot.1).toArray⟩) :
    -- The whole tries and the whole last trie pass with no proof, and reach the end.
    verifyStorageRanges (whole.map Prod.fst ++ root' :: remaining) start
        (whole.map (fun entry => storageRangeEntries entry.2) ++ [storageRangeEntries data]) [] =
      .ok .toEnd :=
  verifyStorageRanges_of_secured_last whole root' start first remaining (storageRangeEntries data)
    [] false hfirst hwhole (verifyRange_storage_whole hroot hsorted hstart)

end EthLib.Execution.Network
