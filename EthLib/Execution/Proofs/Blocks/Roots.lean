module

public import EthLib.Execution.Blocks.Roots
public import EthLib.Execution.Proofs.Blocks.Receipt
public import EthLib.Execution.Proofs.Blocks.TypedRoots
public import EthLib.Execution.Proofs.Blocks.WithdrawalCodec
public import EthLib.Execution.Proofs.Trie.Binding
public import EthLib.Execution.Proofs.Trie.Root
public import EthLib.Execution.Proofs.Trie.Total
public import EthLib.Serialization.Proofs.Rlp.Codec

/-!
# Proofs: the roots of a block body

An empty list has the root of the empty trie.

So a block with no transactions, receipts or withdrawals has that root for each list.

Two lists with one root are equal, or a search over their indices finds a Keccak-256 collision.

A proof that passes against the root of a list gives the item at its index, or a collision.
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Cryptography.Hash (IsCollision)
open EthLib.Execution.Transactions
open EthLib.Execution.Trie
open EthLib.Serialization.Rlp
open EthLib.Cryptography.Hash.Keccak (keccak256)

/-- The root of the empty list is the root of the empty trie, the Keccak-256 hash of `0x80`. -/
theorem indexedRoot_nil : indexedRoot [] = .ok (keccak256 ⟨#[0x80]⟩) :=
  root_empty keccak256 false

/-- A block with no transaction has the root of the empty trie. -/
theorem transactionsRoot_nil : transactionsRoot [] = .ok (keccak256 ⟨#[0x80]⟩) :=
  indexedRoot_nil

/-- A block with no receipt has the root of the empty trie. -/
theorem receiptsRoot_nil {fork : Fork} :
    receiptsRoot (fork := fork) [] = .ok (keccak256 ⟨#[0x80]⟩) :=
  indexedRoot_nil

/-- A block with no withdrawal has the root of the empty trie. -/
theorem withdrawalsRoot_nil : withdrawalsRoot [] = .ok (keccak256 ⟨#[0x80]⟩) :=
  withdrawalsRoot_eq_ok_iff.mpr ⟨[], rfl, indexedRoot_nil⟩

/-! ## The keys of a list -/

/-- The entries of a list are as many as its items. -/
theorem length_of_indexedEntries {values : List ByteArray}
    {entries : List (ByteArray × ByteArray)} (h : indexedEntries values = .ok entries) :
    entries.length = values.length := by
  rw [mapM_ok_length h, List.length_zip, List.length_range, Nat.min_self]

/-- Entry `i` of a list is the pair of the RLP encoding of `i` and item `i`. -/
theorem getElem_of_indexedEntries {values : List ByteArray}
    -- The entries that the list gives, one per item.
    {entries : List (ByteArray × ByteArray)} (h : indexedEntries values = .ok entries)
    -- An index of the entries.
    (i : Fin entries.length) :
    -- Left: the key of entry `i` is the RLP encoding of `i`.
    Codec.encode i.val = .ok entries[i].1 ∧
      -- Right: its value is item `i`, which exists since both lists have one length.
      entries[i].2 = values[i.val]'(length_of_indexedEntries h ▸ i.isLt) := by
  have hi : i.val < ((List.range values.length).zip values).length := by
    rw [List.length_zip, List.length_range, Nat.min_self, ← length_of_indexedEntries h]
    exact i.isLt
  have hentry := mapM_ok_getElem h i.val hi
  simp only [List.getElem_zip, List.getElem_range] at hentry
  -- The entry is the pair of the index's encoding and the item, once the encoding succeeds.
  cases hkey : Codec.encode i.val with
  | error e => simp [hkey, bind, Except.bind] at hentry
  | ok key =>
    simp only [hkey, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hentry
    simp [← hentry]

/-- The keys of a list's entries are distinct, since RLP decodes each index back from its key. -/
theorem indexedEntries_nodup {values : List ByteArray}
    -- The entries that the list gives, one per item.
    {entries : List (ByteArray × ByteArray)} (h : indexedEntries values = .ok entries) :
    -- No key appears twice.
    (entries.map Prod.fst).Nodup := by
  refine List.pairwise_iff_getElem.mpr fun i j hi hj hij heq => Nat.ne_of_lt hij ?_
  simp only [List.length_map] at hi hj
  simp only [List.getElem_map] at heq
  have hi' := (getElem_of_indexedEntries h ⟨i, hi⟩).1
  have hj' := (getElem_of_indexedEntries h ⟨j, hj⟩).1
  simp only [Fin.getElem_fin] at hi' hj'
  rw [heq] at hi'
  -- Both indices decode from the one key.
  exact Codec.encode_injective hi' hj'

/-- The root of a list, with a plain hash. -/
theorem indexedRootM_eq (hash : ByteArray → Hash32) (values : List ByteArray) :
    (indexedRootM (m := Id) hash values).run =
      (indexedEntries values).mapError .rlp >>= fun entries => root hash ⟨false, entries⟩ := by
  simp only [indexedRootM, ExceptT.run, exceptT_id_bind, exceptT_id_monadLift, except_bind_eq]
  rfl

/-- A list has a root with a plain hash exactly when its entries have it, as a plain trie. -/
theorem indexedRootM_eq_ok_iff (hash : ByteArray → Hash32) {values : List ByteArray}
    {root' : Hash32} :
    (indexedRootM (m := Id) hash values).run = .ok root' ↔
      ∃ entries, indexedEntries values = .ok entries ∧ root hash ⟨false, entries⟩ = .ok root' := by
  rw [indexedRootM_eq]
  cases hentries : indexedEntries values <;>
    simp [Except.mapError, bind, Except.bind]

/-- A list has a root exactly when its entries have that root, as a plain trie. -/
theorem indexedRoot_eq_ok_iff {values : List ByteArray} {root' : Hash32} :
    indexedRoot values = .ok root' ↔
      ∃ entries, indexedEntries values = .ok entries ∧
        root keccak256 ⟨false, entries⟩ = .ok root' :=
  indexedRootM_eq_ok_iff keccak256

/-- Binding of a list's root: two lists with one root give every key one value, or a collision. -/
private theorem indexedRoot_binding_key (hash : ByteArray → Hash32)
    -- Two lists of values, their entries, and a root.
    {values₁ values₂ : List ByteArray}
    {entries₁ entries₂ : List (ByteArray × ByteArray)} {root' : Hash32}
    -- The first list gives its entries, keyed by index.
    (hentries₁ : indexedEntries values₁ = .ok entries₁)
    -- The second list gives its entries, keyed by index.
    (hentries₂ : indexedEntries values₂ = .ok entries₂)
    -- The entries of the first list, as a plain trie, have the root.
    (hroot₁ : root hash ⟨false, entries₁⟩ = .ok root')
    -- The entries of the second list, as a plain trie, have the same root.
    (hroot₂ : root hash ⟨false, entries₂⟩ = .ok root')
    -- A key.
    (key : ByteArray) :
    -- Case 1: the two tries give the key one value.
    valueAt hash ⟨false, entries₁⟩ key = valueAt hash ⟨false, entries₂⟩ key ∨
      -- Case 2: the search finds a pair in the proofs of that key.
      ∃ pair,
        findCollision hash ⟨false, entries₁⟩ ⟨false, entries₂⟩ key = some pair ∧
          -- The pair is a collision of the hash.
          IsCollision hash pair := by
  have hkeys₁ := indexedEntries_nodup hentries₁
  have hkeys₂ := indexedEntries_nodup hentries₂
  rcases root_binding hash (trie₁ := ⟨false, entries₁⟩) (trie₂ := ⟨false, entries₂⟩) rfl
      hroot₁ hroot₂ hkeys₁ hkeys₂ key with hvalue | hfound | ⟨_, hpath, _⟩ | ⟨_, hpath, _⟩
  · exact .inl hvalue
  · exact .inr hfound
  -- A plain trie has no two keys with one path, so the path searches return nothing.
  · simp [findPathCollision] at hpath
  · simp [findPathCollision] at hpath

/-! ## Two lists with one root -/

/-- In the trie of a list, the key `RLP(i)` holds item `i`, and nothing past the end. -/
theorem valueAt_of_indexedEntries (hash : ByteArray → Hash32) {values : List ByteArray}
    -- The entries that the list gives, one per item.
    {entries : List (ByteArray × ByteArray)} (h : indexedEntries values = .ok entries)
    -- Any index `i`, possibly past the end, and its key `RLP(i)`.
    {i : Nat} {key : ByteArray} (hkey : Codec.encode i = .ok key) :
    -- The value of the key in the trie, with unhashed keys, is item `i`, or none past the end.
    valueAt hash ⟨false, entries⟩ key = values[i]? := by
  rw [valueAt_plain hash entries key]
  -- Each entry with the key is the entry at the index, since its own index has the same key.
  have hunique : ∀ entry ∈ entries, entry.1 = key →
      ∃ hi : i < entries.length, entry = entries[i] := by
    intro entry hmem heq
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem
    have hj' := (getElem_of_indexedEntries h ⟨j, hj⟩).1
    simp only [Fin.getElem_fin] at hj'
    rw [heq] at hj'
    cases Codec.encode_injective hj' hkey
    exact ⟨hj, rfl⟩
  by_cases hi : i < entries.length
  · have hentry := getElem_of_indexedEntries h ⟨i, hi⟩
    simp only [Fin.getElem_fin] at hentry
    have hkey' : entries[i].1 = key := (Except.ok.inj (hkey.symm.trans hentry.1)).symm
    -- The search finds an entry with the key, and that entry is the one at the index.
    cases hfind : entries.find? (fun entry => entry.1 == key) with
    | none =>
      have := List.find?_eq_none.mp hfind entries[i] (List.getElem_mem hi)
      simp [beq_iff_eq.mpr hkey'] at this
    | some entry =>
      have hmem := List.mem_of_find?_eq_some hfind
      have hsame := beq_iff_eq.mp (List.find?_some
        (p := fun entry : ByteArray × ByteArray => entry.1 == key) hfind)
      obtain ⟨_, rfl⟩ := hunique entry hmem hsame
      rw [List.getElem?_eq_getElem (length_of_indexedEntries h ▸ hi)]
      simp [hentry.2]
  · -- No entry has the key, and the list ends before the index.
    rw [List.getElem?_eq_none (by rw [← length_of_indexedEntries h]; omega)]
    rw [List.find?_eq_none.mpr]
    · rfl
    · intro entry hmem hsame
      exact hi (hunique entry hmem (beq_iff_eq.mp hsame)).1

/-- The collision in the proofs of the first index, below the longer length, of two lists. -/
def findIndexedCollision (hash : ByteArray → Hash32) (values₁ values₂ : List ByteArray) :
    Option (ByteArray × ByteArray) :=
  match indexedEntries values₁, indexedEntries values₂ with
  | .ok entries₁, .ok entries₂ =>
    (List.range (max values₁.length values₂.length)).findSome? fun i =>
      match Codec.encode i with
      | .ok key => findCollision hash ⟨false, entries₁⟩ ⟨false, entries₂⟩ key
      | .error _ => none
  | _, _ => none

/-- Every pair that the search returns is a collision. -/
theorem findIndexedCollision_valid (hash : ByteArray → Hash32) {values₁ values₂ : List ByteArray}
    {pair : ByteArray × ByteArray} (h : findIndexedCollision hash values₁ values₂ = some pair) :
    IsCollision hash pair := by
  unfold findIndexedCollision at h
  split at h
  · obtain ⟨-, i, -, -, hfound, -⟩ := List.findSome?_eq_some_iff.mp h
    split at hfound
    · exact findCollision_valid hash hfound
    · cases hfound
  · cases h

/-- A list compared with itself has no collision. -/
theorem findIndexedCollision_self (hash : ByteArray → Hash32) (values : List ByteArray) :
    findIndexedCollision hash values values = none := by
  unfold findIndexedCollision
  split
  · rename_i entries₁ entries₂ h₁ h₂
    rw [h₁] at h₂
    cases h₂
    refine List.findSome?_eq_none_iff.mpr fun i _ => ?_
    split
    · exact findCollision_self hash _ _
    · rfl
  · rfl

/-- Binding of a list's root with a plain hash: two lists with one root are equal.

Otherwise the search over their indices finds a collision of the hash in the proofs of one index.
-/
theorem indexedRootM_binding (hash : ByteArray → Hash32) {values₁ values₂ : List ByteArray}
    {root' : Hash32} (hroot₁ : (indexedRootM (m := Id) hash values₁).run = .ok root')
    (hroot₂ : (indexedRootM (m := Id) hash values₂).run = .ok root') :
    values₁ = values₂ ∨
      ∃ pair, findIndexedCollision hash values₁ values₂ = some pair ∧ IsCollision hash pair := by
  cases hsearch : findIndexedCollision hash values₁ values₂ with
  | some pair => exact .inr ⟨pair, rfl, findIndexedCollision_valid hash hsearch⟩
  | none =>
  refine .inl (List.ext_getElem? fun i => ?_)
  obtain ⟨entries₁, hentries₁, htrie₁⟩ := (indexedRootM_eq_ok_iff hash).mp hroot₁
  obtain ⟨entries₂, hentries₂, htrie₂⟩ := (indexedRootM_eq_ok_iff hash).mp hroot₂
  by_cases hi : i < max values₁.length values₂.length
  · -- The index has a key, since one of the lists encodes it.
    obtain ⟨key, hkey⟩ : ∃ key, Codec.encode i = .ok key := by
      by_cases hi₁ : i < values₁.length
      · exact ⟨_, (getElem_of_indexedEntries hentries₁
          ⟨i, (length_of_indexedEntries hentries₁).symm ▸ hi₁⟩).1⟩
      · exact ⟨_, (getElem_of_indexedEntries hentries₂
          ⟨i, (length_of_indexedEntries hentries₂).symm ▸ (by omega)⟩).1⟩
    rw [← valueAt_of_indexedEntries hash hentries₁ hkey,
      ← valueAt_of_indexedEntries hash hentries₂ hkey]
    rcases indexedRoot_binding_key hash hentries₁ hentries₂ htrie₁ htrie₂ key with hvalue |
      ⟨pair, hfound, -⟩
    · exact hvalue
    · -- The search over the indices reaches this one and returns its collision.
      unfold findIndexedCollision at hsearch
      rw [hentries₁, hentries₂] at hsearch
      have := List.findSome?_eq_none_iff.mp hsearch i (List.mem_range.mpr hi)
      simp [hkey, hfound] at this
  · -- Both lists end before the index.
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- Binding of a list's root: two lists with one root are equal.

Otherwise the search over their indices finds a Keccak-256 collision in the proofs of one index. -/
theorem indexedRoot_binding {values₁ values₂ : List ByteArray} {root' : Hash32}
    (hroot₁ : indexedRoot values₁ = .ok root') (hroot₂ : indexedRoot values₂ = .ok root') :
    values₁ = values₂ ∨
      ∃ pair, findIndexedCollision keccak256 values₁ values₂ = some pair ∧
        IsCollision keccak256 pair :=
  indexedRootM_binding keccak256 hroot₁ hroot₂

/-! ## A proof of one index -/

/-- A proof of key `RLP(i)` that passes against the root of a list gives item `i`, or collides. -/
theorem verifyProof_indexedRoot {values : List ByteArray} {root' : Hash32}
    -- The list has the root `root'`.
    (rooted : indexedRoot values = .ok root')
    -- Any index `i`, possibly past the end, and its key `RLP(i)`.
    {i : Nat} {key : ByteArray} (named : Codec.encode i = .ok key)
    -- A proof of the key and the value that it gives.
    {proof : List ByteArray} {answer : Option ByteArray}
    -- The proof passes against the root, with unhashed keys.
    (passes : verifyProof keccak256 root' false key proof = .ok answer) :
    -- Either the proof gives item `i`, or none past the end.
    answer = values[i]? ∨
      -- Or the entries of the list give a plain trie, with its own proof `honest` of the key.
      ∃ entries honest pair, indexedEntries values = .ok entries ∧
        getProof keccak256 { secured := false, data := entries } key = .ok honest ∧
        -- The search finds a pair between the proof, as read, and that honest proof.
        findProofCollision keccak256 (readNodes keccak256 root' proof) honest = some pair ∧
        -- That pair is a collision of Keccak-256.
        IsCollision keccak256 pair := by
  obtain ⟨entries, keyed, trie⟩ := indexedRoot_eq_ok_iff.mp rooted
  obtain ⟨honest, own⟩ := getProof_ok keccak256 trie key
  rcases verifyProof_sound keccak256 (trie := { secured := false, data := entries })
      trie own (indexedEntries_nodup keyed) passes with
    ⟨-, right⟩ | ⟨pair, found, collides⟩ | ⟨pair, found, -⟩
  · exact .inl (right.trans (valueAt_of_indexedEntries keccak256 keyed named))
  · exact .inr ⟨entries, honest, pair, keyed, own, found, collides⟩
  -- A plain trie has no two keys with one path, so the path search returns nothing.
  · simp [findPathCollision] at found

/-! ## The roots of typed lists -/

/-- Binding of the transactions root: two lists of transactions with one root are equal.

Otherwise the search over their bytes finds a Keccak-256 collision in the proofs of one index. -/
theorem transactionsRoot_binding {transactions₁ transactions₂ : List Transaction}
    -- A root.
    {root' : Hash32}
    -- The first list of transactions has the root.
    (hroot₁ : transactionsRoot transactions₁ = .ok root')
    -- The second list of transactions has the same root.
    (hroot₂ : transactionsRoot transactions₂ = .ok root') :
    -- Case 1: the two lists are equal.
    transactions₁ = transactions₂ ∨
      -- Case 2: the first list encodes to the bytes `values₁`.
      ∃ values₁ values₂ pair, transactions₁.mapM encodeTransaction = .ok values₁ ∧
        -- The second list encodes to the bytes `values₂`.
        transactions₂.mapM encodeTransaction = .ok values₂ ∧
        -- The search over those bytes finds a pair in the proofs of one index.
        findIndexedCollision keccak256 values₁ values₂ = some pair ∧
          -- The pair is a Keccak-256 collision.
          IsCollision keccak256 pair := by
  obtain ⟨values₁, hvalues₁, hindexed₁⟩ := transactionsRoot_eq_ok_iff.mp hroot₁
  obtain ⟨values₂, hvalues₂, hindexed₂⟩ := transactionsRoot_eq_ok_iff.mp hroot₂
  rcases indexedRoot_binding hindexed₁ hindexed₂ with rfl | ⟨pair, hfound, hvalid⟩
  · -- Two transactions with the same bytes are equal.
    exact .inl (mapM_ok_injective (fun _ _ _ _ _ hx hy => encodeTransaction_injective hx hy)
      hvalues₁ hvalues₂)
  · exact .inr ⟨values₁, values₂, pair, hvalues₁, hvalues₂, hfound, hvalid⟩

/-- Binding of the withdrawals root with a plain hash: two lists with one root are equal.

Otherwise the search over their bytes finds a collision of the hash in the proofs of one index. -/
theorem withdrawalsRootM_binding (hash : ByteArray → Hash32)
    -- Two lists of withdrawals, and a root.
    {withdrawals₁ withdrawals₂ : List Withdrawal} {root' : Hash32}
    -- The first list has the root under the hash.
    (hroot₁ : (withdrawalsRootM (m := Id) hash withdrawals₁).run = .ok root')
    -- The second list has the same root under the hash.
    (hroot₂ : (withdrawalsRootM (m := Id) hash withdrawals₂).run = .ok root') :
    -- Case 1: the two lists are equal.
    withdrawals₁ = withdrawals₂ ∨
      -- Case 2: the first list encodes to the bytes `values₁`.
      ∃ values₁ values₂ pair, withdrawals₁.mapM Codec.encode = .ok values₁ ∧
        -- The second list encodes to the bytes `values₂`.
        withdrawals₂.mapM Codec.encode = .ok values₂ ∧
        -- The search over those bytes finds a pair in the proofs of one index.
        findIndexedCollision hash values₁ values₂ = some pair ∧
        -- The pair is a collision of the hash.
        IsCollision hash pair := by
  obtain ⟨values₁, hvalues₁, hindexed₁⟩ := (withdrawalsRootM_eq_ok_iff hash).mp hroot₁
  obtain ⟨values₂, hvalues₂, hindexed₂⟩ := (withdrawalsRootM_eq_ok_iff hash).mp hroot₂
  rcases indexedRootM_binding hash hindexed₁ hindexed₂ with rfl | ⟨pair, hfound, hvalid⟩
  · -- Two withdrawals with the same bytes are equal.
    exact .inl (mapM_ok_injective (fun _ _ _ _ _ hx hy => Codec.encode_injective hx hy)
      hvalues₁ hvalues₂)
  · exact .inr ⟨values₁, values₂, pair, hvalues₁, hvalues₂, hfound, hvalid⟩

/-- Binding of the withdrawals root: two lists of withdrawals with one root are equal.

Otherwise the search over their bytes finds a Keccak-256 collision in the proofs of one index. -/
theorem withdrawalsRoot_binding {withdrawals₁ withdrawals₂ : List Withdrawal} {root' : Hash32}
    -- The first list of withdrawals has the root.
    (hroot₁ : withdrawalsRoot withdrawals₁ = .ok root')
    -- The second list of withdrawals has the same root.
    (hroot₂ : withdrawalsRoot withdrawals₂ = .ok root') :
    -- Case 1: the two lists are equal.
    withdrawals₁ = withdrawals₂ ∨
      -- Case 2: the first list encodes to the bytes `values₁`.
      ∃ values₁ values₂ pair, withdrawals₁.mapM Codec.encode = .ok values₁ ∧
        -- The second list encodes to the bytes `values₂`.
        withdrawals₂.mapM Codec.encode = .ok values₂ ∧
        -- The search over those bytes finds a pair in the proofs of one index.
        findIndexedCollision keccak256 values₁ values₂ = some pair ∧
          -- The pair is a Keccak-256 collision.
          IsCollision keccak256 pair :=
  withdrawalsRootM_binding keccak256 hroot₁ hroot₂

/-- Binding of the receipts root: two lists of receipts with one root are equal.

Otherwise the search over their bytes finds a Keccak-256 collision in the proofs of one index. -/
theorem receiptsRoot_binding {fork : Fork} {receipts₁ receipts₂ : List (TxType × Receipt fork)}
    -- A root.
    {root' : Hash32}
    -- The first list of receipts has the root.
    (hroot₁ : receiptsRoot receipts₁ = .ok root')
    -- The second list of receipts has the same root.
    (hroot₂ : receiptsRoot receipts₂ = .ok root') :
    -- Case 1: the two lists are equal.
    receipts₁ = receipts₂ ∨
      -- Case 2: there are bytes for each list, and a pair.
      ∃ values₁ values₂ pair,
        -- The first list encodes, each receipt with its type, to the bytes `values₁`.
        receipts₁.mapM (fun (type, r) => encodeReceipt (fork := fork) type r) = .ok values₁ ∧
        -- The second list encodes, each receipt with its type, to the bytes `values₂`.
        receipts₂.mapM (fun (type, r) => encodeReceipt (fork := fork) type r) = .ok values₂ ∧
        -- The search over those bytes finds the pair in the proofs of one index.
        findIndexedCollision keccak256 values₁ values₂ = some pair ∧
          -- The pair is a Keccak-256 collision.
          IsCollision keccak256 pair := by
  obtain ⟨values₁, hvalues₁, hindexed₁⟩ := receiptsRoot_eq_ok_iff.mp hroot₁
  obtain ⟨values₂, hvalues₂, hindexed₂⟩ := receiptsRoot_eq_ok_iff.mp hroot₂
  rcases indexedRoot_binding hindexed₁ hindexed₂ with rfl | ⟨pair, hfound, hvalid⟩
  · -- Two receipts with the same bytes have the same type and are equal.
    refine .inl (mapM_ok_injective (fun ⟨tx, rx⟩ hx ⟨ty, ry⟩ hy bytes hxb hyb => ?_) hvalues₁
      hvalues₂)
    obtain ⟨rfl, rfl⟩ := encodeReceipt_injective hxb hyb
    rfl
  · exact .inr ⟨values₁, values₂, pair, hvalues₁, hvalues₂, hfound, hvalid⟩

/-! ## Lists that have a root -/

/-- A list of fewer than `2^32` items of under `2^32` bytes has a root exactly when none is empty.
-/
theorem indexedRoot_exists_ok_iff {values : List ByteArray} (few : values.length < 2 ^ 32)
    (small : ∀ value ∈ values, value.size < 2 ^ 32) :
    (∃ digest, indexedRoot values = .ok digest) ↔ ∀ value ∈ values, value.size ≠ 0 := by
  obtain ⟨entries, hentries⟩ : ∃ entries, indexedEntries values = .ok entries := by
    unfold indexedEntries
    apply mapM_exists_ok
    rintro ⟨index, value⟩ hmem
    have hi := List.mem_range.1 (List.of_mem_zip hmem).1
    obtain ⟨e, he, -⟩ := encode_scalar_exists_ok index (by omega)
    exact ⟨(e, value), by
      simp only [Codec.encode, Codec.toItem] at he ⊢
      simp [he, bind, Except.bind, pure, Except.pure]⟩
  have hlen := length_of_indexedEntries hentries
  have hsnd : entries.map Prod.snd = values := by
    apply List.ext_getElem (by simp [hlen])
    intro i h1 h2
    simp only [List.getElem_map]
    exact (getElem_of_indexedEntries hentries ⟨i, by simpa using h1⟩).2
  have hsmall : ∀ entry ∈ entries, entry.1.size < 2 ^ 32 ∧ entry.2.size < 2 ^ 32 := by
    intro entry hmem
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
    obtain ⟨hk, hv⟩ := getElem_of_indexedEntries hentries ⟨i, hi⟩
    simp only [Fin.getElem_fin] at hk hv
    obtain ⟨e, he, hle⟩ := encode_scalar_exists_ok i (by omega)
    have hk' : encode (.scalar i) = .ok entries[i].1 := hk
    rw [he] at hk'
    cases hk'
    exact ⟨by omega, hv ▸ small _ (List.getElem_mem _)⟩
  have key : (∃ digest, indexedRoot values = .ok digest) ↔
      ∃ digest, root keccak256 ⟨false, entries⟩ = .ok digest := by
    constructor
    · rintro ⟨digest, h⟩
      obtain ⟨es, hes, hr⟩ := indexedRoot_eq_ok_iff.1 h
      rw [hentries] at hes
      cases hes
      exact ⟨digest, hr⟩
    · rintro ⟨digest, h⟩
      exact ⟨digest, indexedRoot_eq_ok_iff.2 ⟨entries, hentries, h⟩⟩
  rw [key, root_exists_ok_iff keccak256 _ hsmall, ← hsnd]
  simp only [List.mem_map]
  exact ⟨fun h _ ⟨entry, hmem, heq⟩ => heq ▸ h entry hmem,
    fun h entry hmem => h _ ⟨entry, hmem, rfl⟩⟩

/-- A withdrawal encodes to at most 141 bytes. -/
private theorem encode_withdrawal_le (w : Withdrawal) :
    ∃ e, Codec.encode w = .ok e ∧ e.size ≤ 33 * 4 + 9 := by
  show ∃ e, encode (.list [Codec.toItem w.index, Codec.toItem w.validatorIndex,
    Codec.toItem w.address, Codec.toItem w.amount]) = .ok e ∧ _
  refine encode_list_exists_ok_of_size_le 33 _ ?_ (by simp)
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact encode_scalar_exists_ok _ (by have := w.index.toNat_lt; omega)
  · exact encode_scalar_exists_ok _ (by have := w.validatorIndex.toNat_lt; omega)
  · have hs : (⟨w.address.toArray⟩ : ByteArray).size = 20 := by
      show w.address.toArray.size = 20
      rw [Vector.size_toArray]
    obtain ⟨e, he, -, hle⟩ := encode_bytes_exists_ok ⟨w.address.toArray⟩ (by omega)
    exact ⟨e, he, by have := hle (by omega); omega⟩
  · exact encode_scalar_exists_ok _ (by have := w.amount.toNat_lt; omega)

/-- Fewer than `2^32` withdrawals have a root. -/
theorem withdrawalsRoot_exists_ok {withdrawals : List Withdrawal}
    (few : withdrawals.length < 2 ^ 32) : ∃ digest, withdrawalsRoot withdrawals = .ok digest := by
  obtain ⟨values, hvalues, hsmall⟩ := mapM_exists_ok_forall
    (holds := fun e : ByteArray => 1 ≤ e.size ∧ e.size < 2 ^ 32) withdrawals fun w _ => by
      obtain ⟨e, he, hle⟩ := encode_withdrawal_le w
      exact ⟨e, he, one_le_encode_size _ _ he, by omega⟩
  have hlen := mapM_ok_length hvalues
  obtain ⟨digest, hdigest⟩ := (indexedRoot_exists_ok_iff (by omega)
    fun value hmem => (hsmall value hmem).2).2 fun value hmem => by
      have := (hsmall value hmem).1
      omega
  exact ⟨digest, withdrawalsRoot_eq_ok_iff.2 ⟨values, hvalues, hdigest⟩⟩

end EthLib.Execution.Blocks
