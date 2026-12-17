module

public import EthLib.Base.Except
public import EthLib.Execution.Blocks.Header
public import EthLib.Execution.Proofs.Trie.Binding
public import EthLib.Serialization.Proofs.Rlp.Codec

/-!
# Proofs: the header of a block

At every fork, the RLP codec of a header is lawful.

Two headers at one fork with one hash are equal, or a search returns a Keccak-256 collision.
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Cryptography.Hash (IsCollision)
open EthLib.Serialization.Rlp
open EthLib.Cryptography.Hash.Keccak (keccak256)

variable {fork : Fork}

namespace Header

/-- The items of a header: the 15 fields of Frontier, then the fields added since. -/
theorem toItem_eq (h : Header fork) :
    -- The item is a list: the item of each of the 15 fields of Frontier, in order.
    Codec.toItem h = .list ([Codec.toItem h.parentHash, Codec.toItem h.ommersHash,
      Codec.toItem h.coinbase, Codec.toItem h.stateRoot, Codec.toItem h.transactionsRoot,
      Codec.toItem h.receiptRoot, Codec.toItem h.bloom, Codec.toItem h.difficulty,
      Codec.toItem h.number, Codec.toItem h.gasLimit, Codec.toItem h.gasUsed,
      Codec.toItem h.timestamp, Codec.toItem h.extraData, Codec.toItem h.prevRandao,
      Codec.toItem h.nonce] ++
      -- The item of each later field follows, from the fork that adds the field.
      Item.ofSince h.baseFeePerGas ++ Item.ofSince h.withdrawalsRoot
      ++ Item.ofSince h.blobGasUsed ++ Item.ofSince h.excessBlobGas
      ++ Item.ofSince h.parentBeaconBlockRoot ++ Item.ofSince h.requestsHash
      ++ Item.ofSince h.blockAccessListHash ++ Item.ofSince h.slotNumber) := rfl

/-- A header at one fork holds a value in exactly the fields of that fork.

So its RLP list has one item for each field of its fork. -/
theorem toItem_fields (h : Header fork) :
    ∃ items, Codec.toItem h = .list items ∧ items.length = fieldCount fork := by
  refine ⟨_, toItem_eq h, ?_⟩
  simp only [List.length_append, List.length_cons, List.length_nil, Item.length_ofSince,
    fieldCount]
  omega

end Header

-- At every fork, the RLP codec of a header is lawful.
--
-- So a header decodes from exactly one byte string, its encoding.
--
-- The decoder accepts no other byte string as that header.
instance : LawfulCodec (Header fork) where
  ofItem_toItem h := by
    show Header.ofItem (Header.toItem h) = _
    unfold Header.ofItem Header.toItem
    dsimp only
    -- The count of items matches, and each field reads back from its own items.
    rw [Item.fields_list ?count]
    · rw [← List.append_nil (Item.ofSince h.slotNumber)]
      simp only [List.append_assoc, List.cons_append, List.nil_append, Item.readField_cons,
        Item.readSince_append, bind, Except.bind]
      rfl
    · simp only [List.length_append, List.length_cons, List.length_nil, Item.length_ofSince,
        Header.fieldCount]
      omega
  toItem_of_ofItem {item h} hDecode := by
    change Header.ofItem item = .ok h at hDecode
    unfold Header.ofItem at hDecode
    dsimp only at hDecode
    peel_decode_fields hDecode 15 with hItem hDecode
    -- From its fork on, each field takes one item from the front of the rest, and none before.
    iterate 7
      obtain ⟨⟨_, _⟩, hRead, hDecode⟩ := bind_ok_iff.mp hDecode
      have := Item.eq_of_readSince hRead
    obtain ⟨⟨_, rest⟩, hRead, hDecode⟩ := bind_ok_iff.mp hDecode
    have := Item.eq_of_readSince hRead
    obtain rfl := Except.ok.inj hDecode
    obtain ⟨rfl, hLen⟩ := hItem
    subst_vars
    -- The fields fill the whole count, so no item is left after the last one.
    simp only [List.length_append, List.length_cons, Item.length_ofSince, Header.fieldCount]
      at hLen
    obtain rfl : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [Header.toItem_eq]

namespace Header

/-- A decoded header hashes to the Keccak-256 hash of the bytes that it decodes from. -/
theorem hash_of_decode {b : ByteArray} {h : Header fork}
    -- The bytes `b` decode to the header `h`.
    (hDecode : Codec.decode b = .ok h) :
    -- The hash of `h` is `KEC(b)`, with no need to encode `h` again.
    h.hash = .ok (keccak256 b) := by
  -- The header encodes back to `b`, so its hash is `KEC(b)`.
  simp only [hash, Codec.encode_decode hDecode, bind, Except.bind, pure, Except.pure]
  -- The digest has the 32 bytes of a hash, by the definition of its length.
  rfl

/-- The decoder at a fork rejects a list whose count of items is not the count of that fork. -/
theorem ofItem_wrongFieldCount {items : List Item} (hLen : items.length ≠ fieldCount fork) :
    (Codec.ofItem (.list items) : Except RlpError (Header fork)) =
      .error (.wrongFieldCount (fieldCount fork) items.length) := by
  simp [Codec.ofItem, ofItem, Item.fields, Item.toItems, hLen, bind, Except.bind]

/-- A header hashes to a digest exactly when its encoding hashes to that digest. -/
theorem hash_eq_ok_iff {h : Header fork} {digest : Hash32} :
    -- Left: the hash of the header is `digest`.
    h.hash = .ok digest ↔
      -- Right: the header encodes to some bytes, and their Keccak-256 hash is `digest`.
      ∃ bytes, Codec.encode h = .ok bytes ∧ keccak256 bytes = digest := by
  -- The hash is `KEC(RLP(L_H(H)))`: it fails exactly when the encoding fails.
  unfold hash
  cases Codec.encode h with
  -- A failed encoding gives no hash and no bytes, so both sides are false.
  | error e => simp [bind, Except.bind]
  | ok bytes =>
    constructor
    -- The hash of the header is the hash of its bytes.
    · intro hh
      exact ⟨bytes, rfl, Except.ok.inj hh⟩
    -- The encoding is a function, so the bytes on the right are these bytes.
    · rintro ⟨_, hb, rfl⟩
      cases hb
      rfl

/-- A byte vector of fewer than `2^32` bytes encodes to at most `2^32 + 9` bytes. -/
private theorem encode_vector_le {n : Nat} (v : Vector UInt8 n) (hn : n < 2 ^ 32) :
    ∃ e, encode (Codec.toItem v) = .ok e ∧ e.size ≤ 2 ^ 32 + 9 := by
  have hs : (⟨v.toArray⟩ : ByteArray).size = n := by
    show v.toArray.size = n
    rw [Vector.size_toArray]
  obtain ⟨e, he, hle, -⟩ := encode_bytes_exists_ok ⟨v.toArray⟩ (by omega)
  exact ⟨e, he, by omega⟩

/-- A 64-bit number encodes to at most `2^32 + 9` bytes. -/
private theorem encode_uint64_le (x : UInt64) :
    ∃ e, encode (Codec.toItem x) = .ok e ∧ e.size ≤ 2 ^ 32 + 9 := by
  obtain ⟨e, he, hle⟩ := encode_scalar_exists_ok x.toNat (by have := x.toNat_lt; omega)
  exact ⟨e, he, by omega⟩

/-- A field that appears at a fork has at most one item. -/
private theorem length_ofSince_le {f : Fork} {α : Type} [Codec α] (x : Since f fork α) :
    (Item.ofSince x).length ≤ 1 := by
  unfold Item.ofSince
  split <;> simp

/-- Every item of a field that appears at a fork is the item of its value. -/
private theorem forall_mem_ofSince {f : Fork} {α : Type} [Codec α] (x : Since f fork α)
    (p : Item → Prop) (hp : ∀ h, p (Codec.toItem (x h))) : ∀ i ∈ Item.ofSince x, p i := by
  unfold Item.ofSince
  split <;> simp_all

/-- A header has a hash when its numbers are below `2^256` and its extra data below `2^32` bytes. -/
theorem hash_exists_ok
    -- The header: its fixed-size fields, 64-bit fields and time are bounded by their types.
    (h : Header fork)
    -- `H_d`, `H_i`, `H_l` and `H_g` are below `2^256`, so each encodes in at most 33 bytes.
    (numbers : ∀ n ∈ [h.difficulty, h.number, h.gasLimit, h.gasUsed], n < 2 ^ 256)
    -- From London, `H_f` is below `2^256` too.
    (baseFee : ∀ london, h.baseFeePerGas london < 2 ^ 256)
    -- `H_x` has under `2^32` bytes, so with the bounds above the list stays below `2^64` bytes.
    (extra : h.extraData.size < 2 ^ 32) :
    -- The encoding then succeeds, so the header has a hash.
    ∃ digest, h.hash = .ok digest := by
  -- Once `RLP(L_H(H))` exists, its Keccak-256 hash is the digest.
  suffices hl : ∃ e, encode (Codec.toItem h) = .ok e from
    hl.elim fun e he => ⟨keccak256 e, hash_eq_ok_iff.2 ⟨e, he, rfl⟩⟩
  rw [toItem_eq]
  -- Each field encodes to at most `2^32 + 9` bytes, and up to 23 such fields fit in one RLP list.
  refine (encode_list_exists_ok_of_size_le (2 ^ 32 + 9) _ ?_ ?_).imp fun _ h => h.1
  -- One goal per field, in the order of `L_H(H)`.
  · simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil]
    have hd := numbers h.difficulty (by simp)
    have hn := numbers h.number (by simp)
    have hg := numbers h.gasLimit (by simp)
    have hu := numbers h.gasUsed (by simp)
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      fun _ f => f.elim⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    -- `H_p`, `H_o`, `H_c`, `H_r`, `H_t`, `H_e` and `H_b`: a fixed count of bytes.
    · exact encode_vector_le _ (by decide)
    · exact encode_vector_le _ (by decide)
    · exact encode_vector_le _ (by decide)
    · exact encode_vector_le _ (by decide)
    · exact encode_vector_le _ (by decide)
    · exact encode_vector_le _ (by decide)
    · exact encode_vector_le _ (by decide)
    -- `H_d`, `H_i`, `H_l` and `H_g`: scalars below `2^256`, by hypothesis, so 33 bytes at most.
    · obtain ⟨e, he, hle⟩ := encode_scalar_exists_ok _ hd
      exact ⟨e, he, by omega⟩
    · obtain ⟨e, he, hle⟩ := encode_scalar_exists_ok _ hn
      exact ⟨e, he, by omega⟩
    · obtain ⟨e, he, hle⟩ := encode_scalar_exists_ok _ hg
      exact ⟨e, he, by omega⟩
    · obtain ⟨e, he, hle⟩ := encode_scalar_exists_ok _ hu
      exact ⟨e, he, by omega⟩
    -- `H_s`: a 256-bit number by its type.
    · obtain ⟨e, he, hle⟩ := encode_scalar_exists_ok _ h.timestamp.isLt
      exact ⟨e, he, by omega⟩
    -- `H_x`: fewer than `2^32` bytes, by hypothesis, plus at most 9 bytes of prefix.
    · obtain ⟨e, he, hle, -⟩ := encode_bytes_exists_ok h.extraData (by omega)
      exact ⟨e, he, by omega⟩
    -- `H_a` and `H_n`: a fixed count of bytes.
    · exact encode_vector_le _ (by decide)
    · exact encode_vector_le _ (by decide)
    -- `H_f`, from London: a scalar below `2^256`, by hypothesis.
    · exact forall_mem_ofSince _ _ fun l =>
        (encode_scalar_exists_ok _ (baseFee l)).imp fun _ h => ⟨h.1, by have := h.2; omega⟩
    -- `H_w`, from Shapella: a hash.
    · exact forall_mem_ofSince _ _ fun _ => encode_vector_le _ (by decide)
    -- The blob gas used and the excess blob gas, from Dencun: 64-bit numbers.
    · exact forall_mem_ofSince _ _ fun _ => encode_uint64_le _
    · exact forall_mem_ofSince _ _ fun _ => encode_uint64_le _
    -- The parent beacon block root, the requests hash and the block access list hash: hashes.
    · exact forall_mem_ofSince _ _ fun _ => encode_vector_le _ (by decide)
    · exact forall_mem_ofSince _ _ fun _ => encode_vector_le _ (by decide)
    · exact forall_mem_ofSince _ _ fun _ => encode_vector_le _ (by decide)
    -- The slot, from Glamsterdam: a 64-bit number.
    · exact forall_mem_ofSince _ _ fun _ => encode_uint64_le _
  -- 15 fields and at most 8 later ones, so the payload stays below `2^64` bytes.
  · have := length_ofSince_le h.baseFeePerGas
    have := length_ofSince_le h.withdrawalsRoot
    have := length_ofSince_le h.blobGasUsed
    have := length_ofSince_le h.excessBlobGas
    have := length_ofSince_le h.parentBeaconBlockRoot
    have := length_ofSince_le h.requestsHash
    have := length_ofSince_le h.blockAccessListHash
    have := length_ofSince_le h.slotNumber
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

/-- The encodings of two headers, when the encodings differ and share one Keccak-256 hash. -/
def findCollision (h₁ h₂ : Header fork) : Option (ByteArray × ByteArray) :=
  match Codec.encode h₁, Codec.encode h₂ with
  | .ok b₁, .ok b₂ => if b₁ ≠ b₂ ∧ keccak256 b₁ = keccak256 b₂ then some (b₁, b₂) else none
  | _, _ => none

/-- Every pair that the search returns holds the two encodings, in order, and is a collision. -/
theorem findCollision_valid {h₁ h₂ : Header fork} {pair : ByteArray × ByteArray}
    (hFound : findCollision h₁ h₂ = some pair) :
    Codec.encode h₁ = .ok pair.1 ∧ Codec.encode h₂ = .ok pair.2 ∧ IsCollision keccak256 pair := by
  unfold findCollision at hFound
  split at hFound
  · rename_i b₁ b₂ hb₁ hb₂
    split at hFound
    · rename_i hcol
      cases hFound
      exact ⟨hb₁, hb₂, hcol⟩
    · cases hFound
  · cases hFound

/-- A header compared with itself has no collision. -/
theorem findCollision_self (h : Header fork) : findCollision h h = none := by
  unfold findCollision
  split
  · rename_i b₁ b₂ hb₁ hb₂
    rw [hb₁] at hb₂
    cases hb₂
    simp
  · rfl

/-- Two headers at one fork with one hash are equal, or the search returns colliding encodings. -/
theorem hash_binding {h₁ h₂ : Header fork} {digest : Hash32}
    -- The first header hashes to the digest.
    (hh₁ : h₁.hash = .ok digest)
    -- The second header hashes to the same digest.
    (hh₂ : h₂.hash = .ok digest) :
    -- Keccak-256 has collisions: the theorem names one, by the search, instead of ruling it out.
    --
    -- It gives no bound on the cost of finding one.
    --
    -- Case 1: the headers are equal.
    h₁ = h₂ ∨
      -- Case 2: the search returns a pair, and the first header encodes to its first part.
      ∃ pair, findCollision h₁ h₂ = some pair ∧ Codec.encode h₁ = .ok pair.1 ∧
        -- The second header encodes to its second part.
        Codec.encode h₂ = .ok pair.2 ∧
        -- The two parts collide under Keccak-256.
        IsCollision keccak256 pair := by
  -- Each header has an encoding, `b₁` and `b₂`, whose hash is the digest.
  obtain ⟨b₁, hb₁, hk₁⟩ := hash_eq_ok_iff.mp hh₁
  obtain ⟨b₂, hb₂, hk₂⟩ := hash_eq_ok_iff.mp hh₂
  by_cases hne : b₁ = b₂
  -- One encoding: RLP decodes it to one header, so the headers are equal.
  · subst hne
    exact .inl (Codec.encode_injective hb₁ hb₂)
  -- Two encodings with one hash: a collision, which the search finds.
  · have hk : keccak256 b₁ = keccak256 b₂ := hk₁.trans hk₂.symm
    refine .inr ⟨(b₁, b₂), ?_, hb₁, hb₂, hne, hk⟩
    simp [findCollision, hb₁, hb₂, hne, hk]

/-- The number read from the item of a header is the number of the header. -/
theorem numberOfItem_toItem {f : Fork} (h : Header f) :
    numberOfItem (Codec.toItem h) = .ok h.number := by
  simp [numberOfItem, toItem_eq, NUMBER_FIELD, Item.toItems, Item.field,
    LawfulCodec.ofItem_toItem, Except.mapError, bind, Except.bind]

/-- A list of at most 8 items holds no number: the error gives its length and Frontier's 15. -/
theorem numberOfItem_short {items : List Item}
    -- The list stops before `H_i`, the ninth field.
    (hLen : items.length ≤ NUMBER_FIELD) :
    -- Every header has at least the 15 fields of Frontier, so the error reports that count.
    numberOfItem (.list items) = .error (.wrongFieldCount (fieldCount .frontier) items.length) := by
  -- No item sits at the index of `H_i`.
  simp [numberOfItem, Item.toItems, List.getElem?_eq_none hLen, bind, Except.bind]

/-- A header reads back with the fork of its number, when that is its own fork. -/
theorem ofItemAtNumber_toItem (forkOf : Nat → Fork) (ommer : (f : Fork) × Header f)
    (hFork : ommer.1 = forkOf ommer.2.number) :
    ofItemAtNumber forkOf (Codec.toItem ommer.2) = .ok ommer := by
  obtain ⟨f, h⟩ := ommer
  simp only [ofItemAtNumber, numberOfItem_toItem, bind, Except.bind, pure, Except.pure]
  generalize forkOf h.number = g at hFork ⊢
  subst hFork
  simp [LawfulCodec.ofItem_toItem]

/-- A header read with the fork of its number has that fork, and its item is the item read. -/
theorem ofItemAtNumber_eq_ok {forkOf : Nat → Fork} {item : Item}
    {ommer : (f : Fork) × Header f} (hDecode : ofItemAtNumber forkOf item = .ok ommer) :
    Codec.toItem ommer.2 = item ∧ ommer.1 = forkOf ommer.2.number := by
  unfold ofItemAtNumber at hDecode
  obtain ⟨number, hNumber, hDecode⟩ := bind_ok_iff.mp hDecode
  obtain ⟨h, hHeader, hDecode⟩ := bind_ok_iff.mp hDecode
  obtain rfl := (Except.ok.inj hDecode).symm
  have hItem := LawfulCodec.toItem_of_ofItem hHeader
  refine ⟨hItem, ?_⟩
  -- The number read from the item is the number of the header that the item holds.
  rw [← hItem, numberOfItem_toItem] at hNumber
  exact congrArg forkOf (Except.ok.inj hNumber).symm

end Header

end EthLib.Execution.Blocks
