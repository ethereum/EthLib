module

public import EthLib.Execution.Network.SnapFlatRange
public import EthLib.Execution.Proofs.Network.SnapRangePart
import Mathlib.Data.List.Induction
import EthLib.Execution.Proofs.Network.SnapFlatState
import EthLib.Execution.Proofs.State.Account
import EthLib.Execution.Proofs.State.Root
import EthLib.Serialization.Proofs.Rlp.Codec

/-!
# Agreement and coverage of flat parts at one pivot

Each checked part agrees with its pivot, and replies that cover a state rebuild its root.

The range checks use the plain tries of [Yellow Paper §4.1][yp] with the hashes as keys.

See [snap, GetAccountRange to StorageRanges][snap].

[yp]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex#L257-L299
[snap]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/snap.md#L133-L279
-/

@[expose] public section

namespace EthLib.Execution.Network.SnapRanges

open EthLib.Base
open EthLib.Cryptography.Hash (IsCollision)
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Execution.State
open EthLib.Execution.Trie
open EthLib.Serialization.Rlp

private abbrev Accounts := Std.ExtTreeMap Hash32 (Account × Hash32)
private abbrev Slots := Std.ExtTreeMap Hash32 U256

/-- A successful read takes the value at the first occurrence of the hash. -/
private theorem decodeByHash_lookup {α β : Type} {decode : α → Except RlpError β}
    {entries : List (Hash32 × α)} {table : Std.ExtTreeMap Hash32 β}
    (read : decodeByHash decode entries = .ok table) (key : Hash32) :
    table[key]? = ((entries.find? fun e => e.1 = key).bind fun e => (decode e.2).toOption) ∧
    ∀ e ∈ entries, ∃ value, decode e.2 = .ok value := by
  unfold decodeByHash at read
  induction entries generalizing table with
  | nil =>
    cases read
    simp
  | cons pair rest ih =>
    rw [List.foldrM_cons] at read
    obtain ⟨tail, htail, step⟩ := bind_ok_iff.mp read
    obtain ⟨value, decoded, equal⟩ := bind_ok_iff.mp step
    cases equal
    obtain ⟨lookup, all⟩ := ih htail
    constructor
    · simp only [Std.ExtTreeMap.getElem?_insert, Std.compare_eq_iff_eq, lookup]
      by_cases same : pair.1 = key <;> simp [same, decoded, Except.toOption]
    · exact List.forall_mem_cons.mpr ⟨⟨value, decoded⟩, all⟩

/-- The checks and the reads that produced the part. -/
private theorem received {r : SnapRanges} {pivot : Hash32} {a s : RangeAnswer} {part : FlatState}
    -- The receiver accepted both replies.
    (got : r.receive pivot = .ok (a, s, part)) :
    -- The account check ran at the pivot.
    verifyAccountRange pivot r.accountOrigin r.accounts r.accountProof = .ok a ∧
    -- The accounts supplied the roots of the storage check.
    ∃ (accounts : Accounts) (roots : List Hash32),
      decodeByHash ofSlimAccount (r.accounts.map fun e => (e.hash, e.data)) = .ok accounts ∧
      r.storageAccounts.mapM (fun hash => accounts[hash]?.map Prod.snd) = some roots ∧
      verifyStorageRanges roots r.slotOrigin r.slots r.slotProof = .ok s ∧
      -- The part holds the decoded entries.
      decodeByHash (fun slots => decodeByHash Codec.decode (slotEntries slots))
        (r.storageAccounts.zip r.slotRanges) = .ok part.storage ∧
      part.accounts = accounts.map (fun _ pair => pair.1) ∧ part.code = ∅ := by
  unfold receive at got
  obtain ⟨_, checked, rest⟩ := bind_ok_iff.mp got
  obtain ⟨accounts, read, rest⟩ := bind_ok_iff.mp rest
  split at rest
  · rename_i roots matched
    obtain ⟨_, verified, rest⟩ := bind_ok_iff.mp rest
    obtain ⟨storage, slots, result⟩ := bind_ok_iff.mp rest
    cases result
    exact ⟨mapError_ok_iff.mp checked, accounts, roots, mapError_ok_iff.mp read, matched,
      mapError_ok_iff.mp verified, mapError_ok_iff.mp slots, rfl, rfl⟩
  · cases rest

/-! ## The interval of a checked range -/

/-- Every supplied hash lies between the starting hash and the last entry. -/
private theorem covers_of_mem {root' start key : Hash32} {entries : List (Hash32 × ByteArray)}
    {proof : List ByteArray} {more : Bool}
    (checked : verifyRange keccak256 root' start entries proof = .ok more)
    (member : key ∈ entries.map Prod.fst) :
    (RangeAnswer.ofMore more).Covers start (entries.getLast?.map Prod.fst) key := by
  unfold verifyRange at checked
  -- The preliminary checks enforce strict order and a lower bound on every path.
  simp only [Bind.bind, Except.bind] at checked
  generalize hobj : List.map (fun x : Hash32 × ByteArray =>
    (bytesToNibbleList ⟨x.1.toArray⟩, x.2)) entries = obj at checked
  have sorted : isChain (· < ·) (obj.map Prod.fst) = true := by
    apply Classical.byContradiction
    intro h
    obtain ⟨_, hbreak⟩ := Option.ne_none_iff_exists'.mp (mt findChainBreak?_eq_none_iff.mp h)
    simp [hbreak, throw, throwThe, MonadExcept.throw, MonadExceptOf.throw] at checked
  have lower : ¬(obj.any fun x => x.1 < bytesToNibbleList ⟨start.toArray⟩) = true := by
    intro h
    simp [findChainBreak?_eq_none_iff.mpr sorted, h, throw, throwThe, MonadExcept.throw,
      MonadExceptOf.throw] at checked
  subst obj
  have order := (isChain_decide_iff_pairwise (R := fun x y : List Nibble => x < y)
    (fun _ _ _ => List.lt_trans)).mp sorted
  simp only [List.map_map, Function.comp_def, List.pairwise_map] at order
  simp only [List.any_map, List.any_eq_true, Function.comp_apply, decide_eq_true_eq,
    not_exists, not_and, List.not_lt] at lower
  obtain ⟨entry, mem, rfl⟩ := List.mem_map.mp member
  refine ⟨by cases more <;> decide, lower entry mem, .inr ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mem
  have last : entries.length - 1 < entries.length := by omega
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem last]
  simp only [Option.map_some, Option.all_some, decide_eq_true_eq]
  by_cases same : i = entries.length - 1
  · subst i
    exact List.le_refl _
  · exact List.le_of_lt (List.pairwise_iff_getElem.mp order i _ hi last (by omega))

/-- A covered hash has the same bytes in the range and the trie, or the search finds a collision. -/
private theorem bytes_of_check {data : List (ByteArray × ByteArray)} {digest start key : Hash32}
    {entries : List (Hash32 × ByteArray)} {proof : List ByteArray} {more : Bool}
    -- The plain trie has the given root.
    (built : root keccak256 { secured := false, data } = .ok digest)
    -- The trie has distinct keys.
    (distinct : (data.map Prod.fst).Nodup)
    -- The range passed the check against that root.
    (checked : verifyRange keccak256 digest start entries proof = .ok more)
    -- The check covers the hash or the range supplies it.
    (inside : (RangeAnswer.ofMore more).Covers start (entries.getLast?.map Prod.fst) key ∨
      key ∈ entries.map Prod.fst) :
    -- The value agrees, including absence in both.
    (data.find? fun e => e.1 = ⟨key.toArray⟩).map Prod.snd =
      (entries.find? fun e => e.1 = key).map Prod.snd ∨
    -- Otherwise the search returns a collision at this key.
    RangeCollides data digest start entries proof key := by
  obtain ⟨_, lower, upper⟩ := inside.elim id (covers_of_mem checked)
  have bound : more = false ∨ entries.getLast?.all fun last =>
      bytesToNibbleList ⟨key.toArray⟩ ≤ bytesToNibbleList ⟨last.1.toArray⟩ := by
    rcases upper with done | last
    · cases more
      · exact .inl rfl
      · cases done
    · exact .inr (by simpa [Option.all_map, Function.comp_def] using last)
  refine (verifyRange_sound keccak256 built distinct checked key lower bound).imp_left fun h => ?_
  rw [← h, valueAt_plain keccak256 data ⟨key.toArray⟩]
  congr 1
  apply find?_congr
  intro e _
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]

/-! ## Accounts and the roots of their storage -/

/-- The trie has one full encoding per account, and no entry at an absent account. -/
private theorem flat_entries {flat : FlatState} {data : List (ByteArray × ByteArray)}
    -- The entries encode the accounts of the flat state.
    (made : flat.trieEntries = .ok data) (hash : Hash32) :
    -- No key repeats.
    (data.map Prod.fst).Nodup ∧
    -- Decoding the value at the hash gives the account and the root computed from its slots.
    (match (data.find? fun e => e.1 = ⟨hash.toArray⟩).map Prod.snd with
    | some bytes => ∃ account digest, flat.accounts[hash]? = some account ∧
        FlatState.storageRoot (flat.storage.getD hash ∅) = .ok digest ∧
        decodeAccount bytes = .ok (account, digest)
    | none => flat.accounts[hash]? = none) := by
  unfold FlatState.trieEntries at made
  constructor
  · rw [map_of_mapM_ok (q := fun e => (⟨e.1.toArray⟩ : ByteArray)) ?_ made]
    · exact nodup_bytes_keys _
    · intro entry result ok
      obtain ⟨_, _, next⟩ := bind_ok_iff.mp ok
      obtain ⟨_, _, equal⟩ := bind_ok_iff.mp next
      cases equal
      rfl
  cases found : data.find? fun e => e.1 = ⟨hash.toArray⟩ with
  | some entry =>
    obtain ⟨⟨key, account⟩, member, ok⟩ := mapM_ok_mem made entry (List.mem_of_find?_eq_some found)
    obtain ⟨digest, stored, next⟩ := bind_ok_iff.mp ok
    obtain ⟨bytes, encoded, equal⟩ := bind_ok_iff.mp next
    cases equal
    have same : key = hash := by
      apply bytes_injective
      simpa using List.find?_some found
    subst key
    exact ⟨account, digest, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp member,
      stored, decodeAccount_encodeAccount (mapError_ok_iff.mp encoded)⟩
  | none =>
    cases held : flat.accounts[hash]? with
    | none => rfl
    | some account =>
      obtain ⟨entry, member, ok⟩ := exists_mem_of_mapM_ok made
        (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr held)
      obtain ⟨_, _, next⟩ := bind_ok_iff.mp ok
      obtain ⟨_, _, equal⟩ := bind_ok_iff.mp next
      cases equal
      exact absurd (List.find?_eq_none.mp found _ member) (by simp)

/-- The account in an accepted slim body is the one encoded in the trie. -/
private theorem decode_full {item : Item} {bytes : ByteArray}
    (full : fullAccount item = some bytes) :
    ofSlimAccount item = decodeAccount bytes := by
  unfold fullAccount at full
  split at full
  · rename_i account digest parsed
    split at full
    · cases full
    · cases encoded : encodeAccount account digest with
      | error => rw [encoded] at full; cases full
      | ok value =>
        rw [encoded] at full
        cases full
        exact parsed.trans (decodeAccount_encodeAccount encoded).symm
  · cases full

/-- A collision at the account hash in the plain state trie. -/
def AccountCollision (r : SnapRanges) (flat : FlatState) (pivot hash : Hash32) : Prop :=
  ∃ data, flat.trieEntries = .ok data ∧ RangeCollides data pivot r.accountOrigin
    (r.accounts.filterMap fun e => (fullAccount e.data).map fun value => (e.hash, value))
    r.accountProof hash

/-- Every supplied or covered account agrees with the pivot, including its storage root. -/
private theorem account_at {r : SnapRanges} {flat : FlatState} {pivot hash : Hash32}
    {a : RangeAnswer} {accounts : Accounts}
    -- The reference state has the trusted root.
    (built : flat.stateRoot = .ok pivot)
    -- The reply passed its account check.
    (checked : verifyAccountRange pivot r.accountOrigin r.accounts r.accountProof = .ok a)
    -- The receiver decoded the accounts with their storage roots.
    (read : decodeByHash ofSlimAccount (r.accounts.map fun e => (e.hash, e.data)) = .ok accounts)
    -- The hash is covered or has a supplied account.
    (inside : a.Covers r.accountOrigin (r.accounts.getLast?.map (·.hash)) hash ∨
      accounts[hash]? ≠ none) :
    -- The account and its storage root agree, or both accounts are absent.
    (match accounts[hash]? with
    | some (account, digest) => flat.accounts[hash]? = some account ∧
        FlatState.storageRoot (flat.storage.getD hash ∅) = .ok digest
    | none => flat.accounts[hash]? = none) ∨
    -- A disagreement supplies the collision at this hash.
    r.AccountCollision flat pivot hash := by
  have lookup := (decodeByHash_lookup read hash).1
  rw [List.find?_map, Option.bind_map] at lookup
  change accounts[hash]? = ((r.accounts.find? fun e => e.hash = hash).bind
    fun e => (ofSlimAccount e.data).toOption) at lookup
  have mem : a.Covers r.accountOrigin (r.accounts.getLast?.map (·.hash)) hash ∨
      hash ∈ r.accounts.map RangeEntry.hash := by
    refine inside.imp_right fun present => ?_
    rw [lookup] at present
    cases found : r.accounts.find? fun e => e.hash = hash with
    | none => exact absurd (by rw [found]; rfl) present
    | some e => exact List.mem_map.mpr ⟨e, List.mem_of_find?_eq_some found,
        by simpa using List.find?_some found⟩
  have state : a ≠ .noState := by
    rintro rfl
    rw [(verifyAccountRange_eq_ok_noState_iff.mp checked).1] at mem
    exact mem.elim (fun h => h.1 rfl) (by simp)
  obtain ⟨entries, more, ok, rfl, keys, full, shape, find⟩ :=
    verifyRange_of_verifyAccountRange checked state
  unfold FlatState.stateRoot at built
  obtain ⟨data, made, trie⟩ := bind_ok_iff.mp built
  obtain ⟨distinct, value⟩ := flat_entries made hash
  have last := congrArg List.getLast? keys
  rw [List.getLast?_map, List.getLast?_map] at last
  rcases bytes_of_check trie distinct ok (key := hash) (by rw [last, keys]; exact mem) with
    equal | collision
  · -- Read the same full account on both sides.
    left
    rw [equal, find] at value
    rw [lookup]
    cases found : r.accounts.find? fun e => e.hash = hash with
    | none => rw [found] at value; exact value
    | some e =>
      obtain ⟨bytes, encoded⟩ := full e (List.mem_of_find?_eq_some found)
      rw [found, Option.bind_some, encoded] at value
      obtain ⟨account, digest, here, stored, decoded⟩ := value
      rw [Option.bind_some, decode_full encoded, decoded]
      exact ⟨here, stored⟩
  · exact .inr ⟨data, made, shape ▸ collision⟩

/-- A supplied or covered account agrees with the pivot, barring a collision. -/
theorem accounts_of_receive {r : SnapRanges} {flat part : FlatState} {pivot : Hash32}
    {a s : RangeAnswer}
    -- The reference state has the trusted root.
    (built : flat.stateRoot = .ok pivot)
    -- Both replies passed and gave this part.
    (got : r.receive pivot = .ok (a, s, part)) (hash : Hash32)
    -- The check covers this hash or the part holds an account there.
    (inside : a.Covers r.accountOrigin (r.accounts.getLast?.map (·.hash)) hash ∨
      part.accounts[hash]? ≠ none) :
    -- Both maps agree, even on absence, or the search returns a collision.
    part.accounts[hash]? = flat.accounts[hash]? ∨ r.AccountCollision flat pivot hash := by
  obtain ⟨checked, accounts, _, read, -, -, -, holds, -⟩ := received got
  rw [holds, Std.ExtTreeMap.getElem?_map] at inside ⊢
  have same := account_at built checked read (hash := hash)
    (inside.imp_right fun present absent => present (by rw [absent]; rfl))
  refine same.imp_left fun h => ?_
  cases found : accounts[hash]? with
  | none => rw [found] at h; exact h.symm
  | some pair => rw [found] at h; exact h.1.symm

/-! ## Slots -/

/-- The position of the first returned range for an account, or the length of the paired list. -/
def rangeIndex (r : SnapRanges) (hash : Hash32) : Nat :=
  (r.storageAccounts.zip r.slotRanges).findIdx fun e => e.1 = hash

/-- The covered slot hashes of an account, in its first range.

An earlier range covers all hashes, and the last covers only its checked interval. -/
def CoversSlot (r : SnapRanges) (answer : RangeAnswer) (hash slotHash : Hash32) : Prop :=
  -- The account has a range in the reply.
  (r.storageAccounts.zip r.slotRanges)[r.rangeIndex hash]?.map Prod.fst = some hash ∧
    answer.CoversSlotHash r.storageAccounts r.slotOrigin r.slotRanges (r.rangeIndex hash) slotHash

/-- A collision in the storage trie at the first returned range for this account. -/
def SlotCollision (r : SnapRanges) (flat : FlatState) (hash slotHash : Hash32) : Prop :=
  ∃ range digest data,
    (r.storageAccounts.zip r.slotRanges)[r.rangeIndex hash]? = some (hash, range) ∧
    FlatState.storageRoot (flat.storage.getD hash ∅) = .ok digest ∧
    storageEntries (flat.storage.getD hash ∅) = .ok data ∧
    RangeCollides data digest
      (if r.storageAccounts.length = 1 then r.slotOrigin else Vector.replicate 32 0)
      (slotEntries range)
      (if r.rangeIndex hash + 1 < r.slotRanges.length then [] else r.slotProof) slotHash

/-- A covered or supplied slot holds exactly the nonzero word, or the search finds a collision. -/
private theorem slot_at {slots words : Slots} {digest start key : Hash32}
    {entries : List (Hash32 × ByteArray)} {proof : List ByteArray} {more : Bool}
    -- The reference slots give the storage root.
    (stored : FlatState.storageRoot slots = .ok digest)
    -- The range passed its check against this root.
    (checked : verifyRange keccak256 digest start entries proof = .ok more)
    -- The receiver decoded the words of this range.
    (read : decodeByHash Codec.decode entries = .ok words)
    -- The check covers the key or the part holds a word.
    (inside : (RangeAnswer.ofMore more).Covers start (entries.getLast?.map Prod.fst) key ∨
      words[key]? ≠ none) :
    -- The part holds exactly the nonzero words here, unless the search finds a collision.
    words[key]? = (if slots.getD key 0 = 0 then none else some (slots.getD key 0)) ∨
    ∃ data, storageEntries slots = .ok data ∧
      RangeCollides data digest start entries proof key := by
  unfold FlatState.storageRoot at stored
  obtain ⟨data, made, trie⟩ := bind_ok_iff.mp stored
  rw [mapError_ok_iff] at made
  have lookup := (decodeByHash_lookup read key).1
  have mem : words[key]? ≠ none → key ∈ entries.map Prod.fst := by
    rw [lookup]
    intro present
    cases found : entries.find? fun e => e.1 = key with
    | none => exact absurd (by rw [found]; rfl) present
    | some e => exact List.mem_map.mpr ⟨e, List.mem_of_find?_eq_some found,
        by simpa using List.find?_some found⟩
  rcases bytes_of_check trie (storageEntries_nodup made) checked (inside.imp_right mem) with
    equal | collision
  · left
    have value := find_storageEntries made key
    rw [equal] at value
    rw [lookup]
    cases found : entries.find? fun e => e.1 = key with
    | none =>
      rw [found, Option.map_none] at value
      change slots.getD key 0 = 0 at value
      rw [value, ite_eq_left rfl]
      rfl
    | some e =>
      rw [found, Option.map_some] at value
      obtain ⟨word, held, nonzero, encoded⟩ := value
      rw [held, ite_eq_right nonzero, Option.bind_some, Codec.decode_encode encoded]
      rfl
  · exact .inr ⟨data, made, collision⟩

/-- A supplied or covered slot has an account and agrees with the pivot, or a hash collides. -/
theorem account_and_storage_of_receive {r : SnapRanges} {flat part : FlatState}
    {pivot : Hash32} {a s : RangeAnswer}
    -- The reference state has the trusted root.
    (built : flat.stateRoot = .ok pivot)
    -- Both replies passed and gave this part.
    (got : r.receive pivot = .ok (a, s, part)) (hash slotHash : Hash32)
    -- The check covers this slot hash or the part holds a word there.
    (inside : r.CoversSlot s hash slotHash ∨ (part.storage.getD hash ∅)[slotHash]? ≠ none) :
    -- The account exists in the reference state.
    (hash ∈ flat.accounts ∧
      -- The part holds the word exactly when it is nonzero.
      (part.storage.getD hash ∅)[slotHash]? =
        (let word := (flat.storage.getD hash ∅).getD slotHash 0
         if word = 0 then none else some word)) ∨
    -- A collision can occur in the check of the account or of its slots.
    r.AccountCollision flat pivot hash ∨ r.SlotCollision flat hash slotHash := by
  obtain ⟨checked, accounts, roots, read, matched, verified, slots, -, -⟩ := received got
  obtain ⟨lookup, all⟩ := decodeByHash_lookup slots hash
  -- Select the first range for this hash in request order.
  cases found : (r.storageAccounts.zip r.slotRanges).find? (fun e => e.1 = hash) with
  | none =>
    rw [found, Option.bind_none] at lookup
    rw [List.find?_eq_getElem?_findIdx] at found
    rcases inside with ⟨atIndex, -⟩ | present
    · simp [rangeIndex, found] at atIndex
    · exact absurd (by simp [Std.ExtTreeMap.getD_eq_getD_getElem?, lookup]) present
  | some pair =>
    obtain ⟨other, range⟩ := pair
    have same : other = hash := by simpa using List.find?_some found
    subst other
    obtain ⟨words, decoded⟩ := all _ (List.mem_of_find?_eq_some found)
    rw [found, Option.bind_some, decoded] at lookup
    have held : part.storage.getD hash ∅ = words := by
      rw [Std.ExtTreeMap.getD_eq_getD_getElem?, lookup]
      rfl
    rw [held] at inside ⊢
    rw [List.find?_eq_getElem?_findIdx] at found
    change (r.storageAccounts.zip r.slotRanges)[r.rangeIndex hash]? = some (hash, range) at found
    obtain ⟨target, selected⟩ := List.getElem?_zip_eq_some.mp found
    -- The root at this position came from this account in the checked reply.
    have atRoot := mapM_some_getElem? matched (r.rangeIndex hash)
    rw [target, Option.bind_some] at atRoot
    have existsRoot := (List.getElem?_eq_some_iff.mp target).1
    have valid : r.rangeIndex hash < roots.length := by rwa [mapM_some_length matched]
    rw [List.getElem?_eq_getElem valid] at atRoot
    cases account : accounts[hash]? with
    | none => rw [account] at atRoot; cases atRoot
    | some pair =>
      obtain ⟨acc, digest⟩ := pair
      have rootAt : roots[r.rangeIndex hash]? = some digest := by
        rw [List.getElem?_eq_getElem valid, atRoot, account]
        rfl
      rcases account_at built checked read (hash := hash) (.inr (by rw [account]; simp)) with
        agree | collision
      · rw [account] at agree
        have state : s ≠ .noState := by
          rintro rfl
          obtain ⟨empty, noProof⟩ := verifyStorageRanges_eq_ok_noState_iff.mp verified
          simp [storageAccounts, empty, noProof] at target
        obtain ⟨more, ok, last⟩ := verifyRange_of_verifyStorageRanges verified state
          (show r.slotRanges = _ from rfl) selected rootAt
        rw [mapM_some_length matched] at ok last
        -- The last range takes its bounds from the answer, all others start at zero.
        have bounds : (RangeAnswer.ofMore more).Covers
            (if r.storageAccounts.length = 1 then r.slotOrigin else Vector.replicate 32 0)
            ((slotEntries range).getLast?.map Prod.fst) slotHash ∨ words[slotHash]? ≠ none := by
          refine inside.imp_left ?_
          rintro ⟨-, covered⟩
          split at last
          · rw [ite_eq_right last.1, last.2]
            exact ⟨by decide, zeroHash_path_le _, .inl rfl⟩
          · rename_i whole
            obtain ⟨-, covers⟩ := covered.resolve_left fun earlier => whole earlier.2
            rw [last]
            simpa [selected, slotEntries, Option.map_map, Function.comp_def] using covers
        refine (slot_at agree.2 ok decoded bounds).imp (fun h => ⟨?_, h⟩) ?_
        · exact Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_mem agree.1)
        rintro ⟨data, made, collision⟩
        exact .inr ⟨range, digest, data, found, agree.2, made, collision⟩
      · exact .inr (.inl collision)

/-- A supplied or covered slot agrees with the pivot, barring a collision. -/
theorem storage_of_receive {r : SnapRanges} {flat part : FlatState} {pivot : Hash32}
    {a s : RangeAnswer}
    -- The reference state has the trusted root.
    (built : flat.stateRoot = .ok pivot)
    -- Both replies passed and gave this part.
    (got : r.receive pivot = .ok (a, s, part)) (hash slotHash : Hash32)
    -- The check covers this slot hash or the part holds a word there.
    (inside : r.CoversSlot s hash slotHash ∨ (part.storage.getD hash ∅)[slotHash]? ≠ none) :
    -- The part holds the word exactly when it is nonzero.
    (part.storage.getD hash ∅)[slotHash]? =
      (let word := (flat.storage.getD hash ∅).getD slotHash 0
       if word = 0 then none else some word) ∨
    -- A collision can occur in the check of the account or of its slots.
    r.AccountCollision flat pivot hash ∨ r.SlotCollision flat hash slotHash := by
  exact (account_and_storage_of_receive built got hash slotHash inside).imp_left And.right

/-! ## Download at a fixed pivot

See [EIP-8189, Synchronization Algorithm][sync], steps 3 without bytecodes and 7, at one pivot.

[sync]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8189.md#synchronization-algorithm
-/

/-- A decoded pair of replies and the result of checking it at the given pivot. -/
structure Received (pivot : Hash32) where
  /-- The decoded AccountRange and StorageRanges replies. -/
  ranges : SnapRanges
  /-- The answer of the account check. -/
  accountAnswer : RangeAnswer
  /-- The answer of the slot check. -/
  slotAnswer : RangeAnswer
  /-- The flat part that the replies give. -/
  part : FlatState
  /-- Both replies passed their checks at the pivot. -/
  checked : ranges.receive pivot = .ok (accountAnswer, slotAnswer, part)

variable {pivot : Hash32}

/-- The checked intervals cover every account of the state and every nonzero slot of each.

Full coverage of the hashes implies it, and an account with empty storage needs no request. -/
structure Complete (replies : List (Received pivot)) (flat : FlatState) : Prop where
  /-- Some reply covers the hash of each account. -/
  accounts : ∀ hash ∈ flat.accounts, ∃ r ∈ replies,
    r.accountAnswer.Covers r.ranges.accountOrigin (r.ranges.accounts.getLast?.map (·.hash)) hash
  /-- Some reply covers the slot hash of each nonzero word of an account. -/
  slots : ∀ hash ∈ flat.accounts, ∀ slotHash,
    (flat.storage.getD hash ∅).getD slotHash 0 ≠ 0 →
      ∃ r ∈ replies, r.ranges.CoversSlot r.slotAnswer hash slotHash

/-- A range search for one of the replies returns a collision in either trie. -/
def DownloadCollision (replies : List (Received pivot)) (flat : FlatState) : Prop :=
  ∃ r ∈ replies, ∃ hash, r.ranges.AccountCollision flat pivot hash ∨
    ∃ slotHash, r.ranges.SlotCollision flat hash slotHash

/-- The slots that the root commits: the nonzero words of a present account, none otherwise. -/
def _root_.EthLib.Execution.Network.FlatState.committedSlots (flat : FlatState) (hash : Hash32) :
    Std.ExtTreeMap Hash32 U256 :=
  if hash ∈ flat.accounts then (flat.storage.getD hash ∅).filter fun _ v => v != 0 else ∅

variable {flat : FlatState} {replies : List (Received pivot)}

/-- If all writes agree, one covering reply suffices for a lookup that starts with no entry. -/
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
      obtain ⟨found, h⟩ := Option.ne_none_iff_exists'.mp absent
      simp [h]

/-- Complete downloads from empty maps agree on accounts, slots and root, or a hash collides. -/
theorem stateRoot_of_complete
    -- The reference flat state has the trusted root.
    (built : flat.stateRoot = .ok pivot)
    -- The replies together cover the accounts and nonzero slots of that state.
    (complete : Complete replies flat)
    -- The node may already hold code.
    (code : Std.ExtTreeMap Hash32 ByteArray) :
    -- The node writes the parts in the order received.
    let held := (replies.map Received.part).foldl FlatState.writePart
      { accounts := ∅, storage := ∅, code }
    -- The account map equals that of the reference state.
    (held.accounts = flat.accounts ∧
      -- Each account has exactly its nonzero slots and absent accounts have none.
      (∀ hash, held.storage.getD hash ∅ = flat.committedSlots hash) ∧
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
      r.accountAnswer.Covers r.ranges.accountOrigin (r.ranges.accounts.getLast?.map (·.hash)) hash)
      (by simp) (fun _ _ _ => Std.ExtTreeMap.getElem?_union) ?_ ?_
    · intro r member inside
      exact (accounts_of_receive built r.checked hash inside).resolve_right fun bad =>
        collision ⟨r, member, hash, .inl bad⟩
    -- An absent account needs no covering reply.
    · by_cases present : hash ∈ flat.accounts
      · exact .inr (complete.accounts hash present)
      · exact .inl (Std.ExtTreeMap.getElem?_eq_none present)
  have slots (hash : Hash32) : held.storage.getD hash ∅ = flat.committedSlots hash := by
    refine Std.ExtTreeMap.ext_getElem? fun key => ?_
    refine lookup_foldl (fun part => (part.storage.getD hash ∅)[key]?) _
      (fun r => r.ranges.CoversSlot r.slotAnswer hash key) (by simp) ?_ ?_ ?_
    · intro before part supplied
      simp only [FlatState.slot_writePart]
      rcases supplied with absent | same
      · rw [absent]; rfl
      -- A supplied word of the pivot is nonzero, so the write cannot erase it.
      rw [same]
      cases found : (flat.committedSlots hash)[key]? with
      | none => rfl
      | some word =>
        have nonzero : word ≠ 0 := by
          rintro rfl
          unfold FlatState.committedSlots at found
          split at found <;> simp at found
        exact ite_eq_right nonzero
    · intro r member inside
      rcases account_and_storage_of_receive built r.checked hash key inside with
        ⟨present, same⟩ | bad | bad
      · rw [same, FlatState.committedSlots, ite_eq_left present, Std.ExtTreeMap.getElem?_filter',
          Std.ExtTreeMap.getD_eq_getD_getElem?]
        cases (flat.storage.getD hash ∅)[key]? with
        | none => rfl
        | some word => by_cases h : word = 0 <;> simp [Option.filter_some, h]
      · exact (collision ⟨r, member, hash, .inl bad⟩).elim
      · exact (collision ⟨r, member, hash, .inr ⟨key, bad⟩⟩).elim
    -- An absent account or a zero word needs no covering reply.
    · by_cases present : hash ∈ flat.accounts
      · by_cases nonzero : (flat.storage.getD hash ∅).getD key 0 ≠ 0
        · exact .inr (complete.slots hash present key nonzero)
        · refine .inl ?_
          rw [FlatState.committedSlots, ite_eq_left present]
          generalize flat.storage.getD hash ∅ = words at nonzero
          rw [Classical.not_not, Std.ExtTreeMap.getD_eq_getD_getElem?] at nonzero
          rw [Std.ExtTreeMap.getElem?_filter']
          cases h : words[key]? with
          | none => rfl
          | some word => simp_all
      · exact .inl (by simp [FlatState.committedSlots, present])
  refine ⟨accounts, slots, (FlatState.stateRoot_congr accounts ?_).trans built⟩
  intro hash present key
  rw [slots, FlatState.committedSlots, ite_eq_left present]
  generalize flat.storage.getD hash ∅ = words
  rw [Std.ExtTreeMap.getD_eq_getD_getElem?, Std.ExtTreeMap.getD_eq_getD_getElem?,
    Std.ExtTreeMap.getElem?_filter']
  cases words[key]? with
  | none => rfl
  | some word =>
    by_cases zero : word = 0
    · simp [Option.filter_some, zero]
    · simp only [Option.filter_some, bne_iff_ne, ne_eq, zero, not_false_eq_true, ite_true,
        Option.getD_some]

end EthLib.Execution.Network.SnapRanges
