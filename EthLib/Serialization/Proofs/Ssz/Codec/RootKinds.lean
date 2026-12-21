module

public import EthLib.Serialization.Proofs.Ssz.Codec.RootUnfold
public import EthLib.Serialization.Proofs.Ssz.Codec.Fits
public import EthLib.Serialization.Proofs.Ssz.Packing

/-!
# Proofs: the root of each kind of type, in closed form

Each kind of type has one rule for its root, stated here as one equation.

Its hypotheses are size checks, range checks on values, and whether the elements are basic.

`H(r || w)` is SHA-256 of a root `r` followed by a 32-byte word `w`.

The word `len` is the count of elements, bytes or bits, in 32 little-endian bytes.

[EIP-7916][eip7916], [EIP-7495][eip7495] and [EIP-8016][eip8016] give the rules of the newer kinds.

[eip7916]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7916.md#merkleization
[eip7495]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7495.md#merkleization
[eip8016]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8016.md#merkleization
-/

@[expose] public section

namespace EthLib.Serialization.Ssz

/-- A successful result is the pure one, so the monad laws apply to it. -/
private theorem ok_eq_pure {α : Type} (a : α) : (Except.ok a : Except Err α) = pure a :=
  rfl

/-- A tree of capacity one is a tree of depth zero, so its root is its one leaf. -/
private theorem merkleizeBoundedUnchecked_one (root : Bytes) :
    merkleizeBoundedUnchecked #[root] (some 1) = pure root := by
  simp only [merkleizeBoundedUnchecked_eq, Array.size_singleton, Nat.lt_irrefl, ↓reduceIte,
    show depthFor 1 = 0 from depthFor_pow 0]
  rfl

/-- A container of `n` fields, with a value for each: the root of the tree over their `n` roots. -/
theorem hashTreeRoot_container (names : List String) (fields : List Desc) (values : List Value)
    (paired : fields.length = values.length) :
    hashTreeRoot (.container names fields) (.seq values) = (do
      let roots ← (fields.zip values).mapM fun field => hashTreeRoot field.1 field.2
      merkleizeBoundedUnchecked roots.toArray (some fields.length)) := by
  rw [hashTreeRoot_unfold]
  simp [ok_eq_pure, merkleLayout, paired, MerkleLayout.nesting, leafChunks, List.mapM_map,
    Function.comp_def, slotRoot, finishLayout]

/--
A vector of `n` basic elements of `L` bytes each: the root of their packed bytes.

The tree holds `ceil(n L / 32)` chunks: the encodings, back to back, cut into 32-byte chunks.
-/
theorem hashTreeRoot_vector_basic (element : Desc) (basic : element.isBasic = true)
    (length : Nat) (values : List Value) (sized : values.length = length) :
    hashTreeRoot (.vector element length) (.seq values) = (do
      let parts ← serializeEach element values
      merkleizeBoundedUnchecked (packElements parts)
        (some (chunksForBytes (length * element.itemLength)))) := by
  subst sized
  rw [hashTreeRoot_unfold]
  simp [ok_eq_pure, merkleLayout, sequenceLayout, basic, MerkleLayout.packing, Option.map_some,
    leafChunks, finishLayout]

/-- A vector of `n` composite elements: the root of the tree over the `n` roots of its elements. -/
theorem hashTreeRoot_vector_composite (element : Desc) (composite : element.isBasic = false)
    (length : Nat) (values : List Value) (sized : values.length = length) :
    hashTreeRoot (.vector element length) (.seq values) = (do
      let roots ← values.mapM (hashTreeRoot element)
      merkleizeBoundedUnchecked roots.toArray (some length)) := by
  subst sized
  rw [hashTreeRoot_unfold]
  simp [ok_eq_pure, merkleLayout, sequenceLayout, composite, MerkleLayout.nesting, leafChunks,
    Function.comp_def, slotRoot, finishLayout]

/-- A list of basic elements, within its limit `N`: `H(r || len)`. -/
theorem hashTreeRoot_list_basic
    -- `element` is the element type of the list.
    (element : Desc)
    -- The element type is basic.
    (basic : element.isBasic = true)
    -- The limit `N` of the list is `limit`, and `values` are its values.
    (limit : Nat) (values : List Value)
    -- The list holds at most `N` values.
    (bounded : values.length ≤ limit) :
    -- The root of the list comes from these steps.
    hashTreeRoot (.list element limit) (.seq values) = (do
      -- The count of values becomes the word `len`.
      let word ← lengthWord values.length
      -- Each value is encoded against the element type.
      let parts ← serializeEach element values
      -- With `L` bytes per element, `r` roots their packed bytes in `ceil(N L / 32)` chunks.
      let root ← merkleizeBoundedUnchecked (packElements parts)
        (some (chunksForBytes (limit * element.itemLength)))
      -- The result is `H(r || len)`.
      return mixIn root word) := by
  have within : ¬values.length > limit := Nat.not_lt.mpr bounded
  rw [hashTreeRoot_unfold]
  simp [ok_eq_pure, merkleLayout, sequenceLayout, basic, within, MerkleLayout.packing,
    Option.map_some, leafChunks, finishLayout]

/--
A list of composite elements, within its limit `N`: `H(r || len)`.

The root `r` is that of the roots of its elements, in a tree of `N` leaves.
-/
theorem hashTreeRoot_list_composite (element : Desc) (composite : element.isBasic = false)
    (limit : Nat) (values : List Value) (bounded : values.length ≤ limit) :
    hashTreeRoot (.list element limit) (.seq values) = (do
      let word ← lengthWord values.length
      let roots ← values.mapM (hashTreeRoot element)
      let root ← merkleizeBoundedUnchecked roots.toArray (some limit)
      return mixIn root word) := by
  have within : ¬values.length > limit := Nat.not_lt.mpr bounded
  rw [hashTreeRoot_unfold]
  simp [ok_eq_pure, merkleLayout, sequenceLayout, composite, within, MerkleLayout.nesting,
    leafChunks, Function.comp_def, slotRoot, finishLayout]

/--
A progressive list of basic elements, within any bound it declares: `H(r || len)`.

The root `r` is the progressive root of their packed bytes.
-/
theorem hashTreeRoot_progressiveList_basic (element : Desc) (basic : element.isBasic = true)
    (bound : Option Nat) (values : List Value) (within : withinBound bound values.length) :
    hashTreeRoot (.progressiveList element bound) (.seq values) = (do
      let word ← lengthWord values.length
      let parts ← serializeEach element values
      return mixIn (merkleizeProgressiveUnchecked (packElements parts).toList) word) := by
  rw [hashTreeRoot_unfold]
  simp [ok_eq_pure, merkleLayout, boundCheck_of_withinBound bound values.length within,
    sequenceLayout, basic, MerkleLayout.packing, Option.map_none, leafChunks, finishLayout]

/--
A progressive list of composite elements, within any bound it declares: `H(r || len)`.

The root `r` is the progressive root of the roots of its elements.
-/
theorem hashTreeRoot_progressiveList_composite (element : Desc)
    (composite : element.isBasic = false) (bound : Option Nat) (values : List Value)
    (within : withinBound bound values.length) :
    hashTreeRoot (.progressiveList element bound) (.seq values) = (do
      let word ← lengthWord values.length
      let roots ← values.mapM (hashTreeRoot element)
      return mixIn (merkleizeProgressiveUnchecked roots) word) := by
  rw [hashTreeRoot_unfold]
  simp [ok_eq_pure, merkleLayout, boundCheck_of_withinBound bound values.length within,
    sequenceLayout, composite, MerkleLayout.nesting, leafChunks, Function.comp_def, slotRoot,
    finishLayout]

/-- A byte vector of `n` bytes: the root of its packed bytes, in `ceil(n / 32)` chunks. -/
theorem hashTreeRoot_byteVector (length : Nat) (data : Bytes) (sized : data.size = length) :
    hashTreeRoot (.byteVector length) (.bytes data)
      = merkleizeBoundedUnchecked (packBytes data) (some (chunksForBytes length)) := by
  subst sized
  rw [hashTreeRoot_unfold]
  simp [ok_eq_pure, merkleLayout, MerkleLayout.packing, leafChunks, finishLayout, packBytes_size,
    chunksForBytes]

/--
A byte list within its limit `N`: `H(r || len)`.

The root `r` is that of its packed bytes, in a tree of `ceil(N / 32)` chunks.
-/
theorem hashTreeRoot_byteList (limit : Nat) (data : Bytes) (bounded : data.size ≤ limit) :
    hashTreeRoot (.byteList limit) (.bytes data) = (do
      let word ← lengthWord data.size
      let root ← merkleizeBoundedUnchecked (packBytes data) (some (chunksForBytes limit))
      return mixIn root word) := by
  have within : ¬data.size > limit := Nat.not_lt.mpr bounded
  rw [hashTreeRoot_unfold]
  simp [ok_eq_pure, merkleLayout, within, MerkleLayout.packing, leafChunks, finishLayout]

/--
A bitvector of `n` bits: the root of its packed bits, in `ceil(n / 256)` chunks.

Bit `i` is bit `i mod 8` of byte `floor(i / 8)`.
-/
theorem hashTreeRoot_bitVector (length : Nat) (data : Array Bool) (sized : data.size = length) :
    hashTreeRoot (.bitVector length) (.bits data)
      = merkleizeBoundedUnchecked (packedBits data) (some (chunksForBits length)) := by
  subst sized
  rw [hashTreeRoot_unfold]
  simp [ok_eq_pure, merkleLayout, MerkleLayout.packing, leafChunks, finishLayout]

/--
A bitlist within its limit `N`: `H(r || len)`.

The root `r` is that of its packed bits, in a tree of `ceil(N / 256)` chunks.

The packed bits leave out the closing bit of the encoding.
-/
theorem hashTreeRoot_bitList (limit : Nat) (data : Array Bool) (bounded : data.size ≤ limit) :
    hashTreeRoot (.bitList limit) (.bits data) = (do
      let word ← lengthWord data.size
      let root ← merkleizeBoundedUnchecked (packedBits data) (some (chunksForBits limit))
      return mixIn root word) := by
  have within : ¬data.size > limit := Nat.not_lt.mpr bounded
  rw [hashTreeRoot_unfold]
  simp [ok_eq_pure, merkleLayout, within, MerkleLayout.packing, leafChunks, finishLayout]

/--
A progressive bitlist within any bound it declares: `H(r || len)`.

The root `r` is the progressive root of its packed bits, without the closing bit.
-/
theorem hashTreeRoot_progressiveBitList (bound : Option Nat) (data : Array Bool)
    (within : withinBound bound data.size) :
    hashTreeRoot (.progressiveBitList bound) (.bits data) = (do
      let word ← lengthWord data.size
      return mixIn (merkleizeProgressiveUnchecked (packedBits data).toList) word) := by
  rw [hashTreeRoot_unfold]
  simp [ok_eq_pure, merkleLayout, boundCheck_of_withinBound bound data.size within,
    MerkleLayout.packing, leafChunks, finishLayout]

/--
A progressive container: `H(r || w)`, with `w` its layout, one bit per position.

The root `r` is the progressive root of one leaf per position.

A leaf is the root of the field at that position, or a zero chunk for a gap.
-/
theorem hashTreeRoot_progressiveContainer (active : List Bool) (names : List String)
    (fields : List Desc) (values : List Value) :
    hashTreeRoot (.progressiveContainer active names fields) (.seq values) = (do
      let slots ← layoutSlots active fields values
      let word ← activeFieldsWord active
      let roots ← slots.mapM slotRoot
      return mixIn (merkleizeProgressiveUnchecked roots) word) := by
  rw [hashTreeRoot_unfold]
  simp [ok_eq_pure, merkleLayout, MerkleLayout.nesting, leafChunks, finishLayout]

/--
A compatible union: `H(r || s)`, with `s` the selector as a 32-byte word.

The root `r` is that of the value as the option that the selector names.
-/
theorem hashTreeRoot_compatibleUnion (selectors : List Nat) (options : List Desc)
    (selector : Nat) (data : Value) :
    hashTreeRoot (.compatibleUnion selectors options) (.union selector data) = (do
      let option ← lookupOption selectors options selector
      let word ← selectorWord selector
      let root ← hashTreeRoot option data
      return mixIn root word) := by
  rw [hashTreeRoot_unfold]
  simp [ok_eq_pure, merkleLayout, MerkleLayout.nesting, leafChunks, slotRoot, finishLayout,
    merkleizeBoundedUnchecked_one]

/-- At most 32 bytes, in a tree of the chunks they fill: the root is those bytes padded to 32. -/
private theorem merkleizeBoundedUnchecked_short (data : Bytes)
    (short : data.size ≤ bytesPerChunk) :
    merkleizeBoundedUnchecked (packBytes data) (some (chunksForBytes data.size)) =
      .ok (data ++ ⟨Array.replicate (bytesPerChunk - data.size) 0⟩) := by
  rcases Nat.eq_zero_or_pos data.size with empty | filled
  · -- No bytes pack into no chunk, and an empty tree of capacity zero is the zero chunk.
    have pack : packBytes data = #[] :=
      Array.eq_empty_of_size_eq_zero (by simp [empty, Nat.ceilDiv])
    rw [pack, show chunksForBytes data.size = 0 by simp [chunksForBytes, empty, Nat.ceilDiv],
      merkleizeBoundedUnchecked_empty]
    have none : data = .empty := ByteArray.ext (Array.eq_empty_of_size_eq_zero empty)
    subst none
    simp only [show depthFor 0 = 0 by simp [depthFor]]
    rfl
  · -- Up to 32 bytes pack into one chunk, which is the root of a tree of one leaf.
    have one : chunksForBytes data.size = 1 := by
      simp only [chunksForBytes, bytesPerChunk, Nat.ceilDiv] at short ⊢
      omega
    have whole : data.extract 0 bytesPerChunk = data :=
      ByteArray.ext (by simp [Array.extract_eq_self_of_le, short])
    have pack : packBytes data = #[data ++ ⟨Array.replicate (bytesPerChunk - data.size) 0⟩] := by
      apply Array.ext
      · simp only [packBytes_size, Array.size_singleton, bytesPerChunk, Nat.ceilDiv] at short ⊢
        omega
      · intro position _ single
        obtain rfl : position = 0 := by simpa using single
        simp [packBytes, whole, Nat.min_eq_right short]
    rw [pack, one, merkleizeBoundedUnchecked_one]
    rfl

/-- A uint and the byte vector of its encoding have the same root, at any width. -/
theorem hashTreeRoot_uint_eq_byteVector
    -- `width` is the byte width of the uint, and `n` is its value.
    (width n : Nat)
    -- The value fits the width.
    (fits : n < 2 ^ (8 * width)) :
    -- The root of the uint is that of its `width` little-endian bytes, as a byte vector.
    hashTreeRoot (.uint width) (.uint n) =
      hashTreeRoot (.byteVector width) (.bytes (uintBytes width n)) := by
  have encoded : uintFits width n = true := (uintFits_iff width n).mpr fits
  -- [The specification][layout] packs both alike, into a tree of just the chunks they fill.
  --
  -- [layout]: https://github.com/ethereum/ssz-specs/blob/ce349963b90f029d510a28279b5042ed199c3bc6/src/ssz/layout.py#L193-L208
  rw [hashTreeRoot_unfold, hashTreeRoot_unfold]
  simp [ok_eq_pure, merkleLayout, fixedLeaf, serialize, encoded, uintBytes_size]

/-- A uint of at most 32 bytes: its little-endian bytes, then zeros to 32 bytes. -/
theorem hashTreeRoot_uint
    -- `width` is the byte width of the uint, and `n` is its value.
    (width n : Nat)
    -- The uint fits in one chunk.
    (short : width ≤ bytesPerChunk)
    -- The value fits the width.
    (fits : n < 2 ^ (8 * width)) :
    -- The root is the encoding, right-padded with zero bytes to one chunk.
    hashTreeRoot (.uint width) (.uint n) =
      .ok (uintBytes width n ++ ⟨Array.replicate (bytesPerChunk - width) 0⟩) := by
  have sized := uintBytes_size width n
  have root := merkleizeBoundedUnchecked_short (uintBytes width n) (by rw [sized]; exact short)
  rw [sized] at root
  rw [hashTreeRoot_uint_eq_byteVector width n fits, hashTreeRoot_byteVector width _ sized, root]

/-- A boolean: the byte `0x01` for true or `0x00` for false, then 31 zero bytes. -/
theorem hashTreeRoot_bool (b : Bool) :
    hashTreeRoot .bool (.bool b) =
      .ok (⟨#[if b then 1 else 0]⟩ ++ ⟨Array.replicate (bytesPerChunk - 1) 0⟩) := by
  have root := merkleizeBoundedUnchecked_short ⟨#[if b then 1 else 0]⟩ (by simp [bytesPerChunk])
  rw [hashTreeRoot_unfold]
  simpa [ok_eq_pure, merkleLayout, fixedLeaf, serialize, MerkleLayout.packing, leafChunks,
    finishLayout, chunksForBytes] using root

end EthLib.Serialization.Ssz
