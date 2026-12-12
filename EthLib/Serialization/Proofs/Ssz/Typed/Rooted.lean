module

public import EthLib.Serialization.Ssz.Typed.Rooted
public import EthLib.Serialization.Proofs.Ssz.Typed.Collections
public import EthLib.Serialization.Proofs.Ssz.Typed.Root
public import EthLib.Serialization.Proofs.Ssz.Codec.RootUnfold
public import EthLib.Serialization.Proofs.Ssz.Codec.RootDomain
public import EthLib.Serialization.Proofs.Ssz.Merkle.Tree
public import EthLib.Serialization.Proofs.Ssz.Codec.BindingPacking

/-!
# Proofs: rooted vectors are lawful

Each level of a rooted vector holds the generic Merkle nodes of one height over the leaves.

So the top level holds the root of the whole tree, which is the root of the vector.
-/

@[expose] public section

namespace EthLib.Serialization.Ssz

open SszType RootedVector

/-- A zero subtree is the zero subtree one level down, hashed with itself. -/
theorem zeroSubtree_succ (height : Nat) :
    zeroSubtree (height + 1) = combine (zeroSubtree height) (zeroSubtree height) := by
  rw [zeroSubtree_eq, zeroSubtree_eq]
  rfl

/-- The generic Merkle node over padded nodes, at a position, is the subtree under it. -/
theorem node_padded_eq_subtreeAt (chunks : Array Bytes) (height index : Nat) :
    (Cryptography.Merkle.node (m := Id) (fun _ => combine) (padded zeroChunk chunks)
        ⟨height, index⟩).run
      = subtreeAt chunks height (index * 2 ^ height) := by
  rw [Cryptography.Merkle.node_const_shift, subtreeAt_eq_subtreeRoot]
  rfl

/--
Entry `index` of the level at a height is the generic Merkle node at that height and index.

The leaves are the nodes padded with zero, and an entry past the level reads as the zero subtree.
-/
def LevelOf (chunks : Array Bytes) (height : Nat) (level : Array Bytes) : Prop :=
  ∀ index, level[index]?.getD (zeroSubtree height)
    = (Cryptography.Merkle.node (m := Id) (fun _ => combine) (padded zeroChunk chunks)
        ⟨height, index⟩).run

/-- Entry `index` of the level at a height is the subtree of that height at its first leaf. -/
theorem LevelOf.getD_eq {chunks level : Array Bytes} {height : Nat}
    (holds : LevelOf chunks height level) (index : Nat) :
    level[index]?.getD (zeroSubtree height) = subtreeAt chunks height (index * 2 ^ height) := by
  rw [holds, node_padded_eq_subtreeAt]

/-- The leaves are the level of height zero. -/
theorem levelOf_leaves (chunks : Array Bytes) : LevelOf chunks 0 chunks := by
  intro index
  rw [zeroSubtree_eq]
  rfl

/-- An entry of a paired-up level, or the zero subtree past it, is the parent of two entries. -/
theorem getD_pairUp (height : Nat) (level : Array Bytes) (index : Nat) :
    (pairUp height level)[index]?.getD (zeroSubtree (height + 1))
      = parentAt height level index := by
  rw [getElem?_pairUp]
  split
  · rfl
  · -- Past the level, both children are past it too, so both are zero subtrees.
    rw [parentAt_eq, Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]
    exact zeroSubtree_succ height

/-- Pairing up the level at a height gives the level one higher. -/
theorem LevelOf.pairUp {chunks level : Array Bytes} {height : Nat}
    (holds : LevelOf chunks height level) : LevelOf chunks (height + 1) (pairUp height level) := by
  intro index
  rw [getD_pairUp, parentAt_eq, holds, holds]
  rfl

/-- Each level built over one that holds the generic nodes holds those of its own height. -/
theorem LevelOf.buildLevels {chunks level : Array Bytes} {height : Nat}
    (holds : LevelOf chunks height level) (above k : Nat) {upper : Array Bytes}
    (kept : (buildLevels height level above)[k]? = some upper) :
    LevelOf chunks (height + k) upper := by
  induction above generalizing height level k with
  | zero =>
    cases k with
    | zero => simp_all [Ssz.buildLevels]
    | succ k => simp [Ssz.buildLevels] at kept
  | succ above ih =>
    cases k with
    | zero => simp_all [Ssz.buildLevels]
    | succ k =>
      rw [show height + (k + 1) = height + 1 + k by omega]
      exact ih holds.pairUp k (by simpa [Ssz.buildLevels] using kept)

/-- The top node of the levels over a level at a height is the generic root over the leaves. -/
theorem topOfLevels_buildLevels {chunks : Array Bytes} :
    ∀ (above height : Nat) {level : Array Bytes}, LevelOf chunks height level →
      topOfLevels (height + above) (buildLevels height level above)
        = subtreeRoot combine (height + above) (padded zeroChunk chunks)
  | 0, height, level, holds => by
    simpa [topOfLevels, buildLevels, subtreeRoot, Cryptography.Merkle.root] using holds 0
  | above + 1, height, level, holds => by
    have := topOfLevels_buildLevels above (height + 1) holds.pairUp
    rw [show height + (above + 1) = height + 1 + above by omega, ← this]
    -- The levels above the first are never empty, so the top is theirs.
    obtain ⟨first, rest, nonempty⟩ :
        ∃ first rest, buildLevels (height + 1) (Ssz.pairUp height level) above = first :: rest := by
      cases above <;> exact ⟨_, _, rfl⟩
    simp only [topOfLevels, buildLevels, nonempty, List.getLast?_cons_cons]

/-- The top node of a tree from its levels is the bounded root of its leaves. -/
theorem topOfLevels_eq (chunks : Array Bytes) (depth : Nat) :
    topOfLevels depth (buildLevels 0 chunks depth) = subtreeAt chunks depth 0 := by
  rw [subtreeAt_zero_eq]
  simpa using topOfLevels_buildLevels depth 0 (levelOf_leaves chunks)

namespace RootedVector

variable {α : Type} [SszType α] {length : Nat}

/-- Each element after a shift is the one `count` places later, or else a fresh one. -/
theorem getElem_shiftElements (v : RootedVector α length) {count : Nat} (fresh : Vector α count)
    (le : count ≤ length) (index : Nat) (inside : index < length) :
    (v.shiftElements fresh le)[index] =
      if kept : index + count < length then v.elements[index + count]
      else fresh[index + count - length]'(by omega) := by
  have size : (v.elements.toArray.extract count length).size = length - count := by simp
  simp only [shiftElements, Vector.getElem_mk, Array.getElem_append, size]
  split <;> split
  · simp [Array.getElem_extract, Nat.add_comm count index]
  · omega
  · omega
  · simp only [Vector.getElem_toArray]
    congr 1
    omega

/-- Each kept level of a rooted vector holds the generic Merkle nodes of its height. -/
theorem levelOf_levels (v : RootedVector α length) {k : Nat} {upper : Array Bytes}
    (kept : v.levels.get[k]? = some upper) :
    LevelOf (sequenceLeaves v.elements.toArray) k upper := by
  rw [v.built] at kept
  simpa using (levelOf_leaves _).buildLevels _ k kept

/-- The elements of the vector built from a vector are that vector. -/
@[simp] theorem elements_ofVector (elements : Vector α length) :
    (ofVector elements).elements = elements := rfl

/-- The elements after a write are the elements with that one replaced. -/
@[simp] theorem elements_set (v : RootedVector α length) (index : Nat) (a : α)
    (inside : index < length) : (v.set index a inside).elements = v.elements.set index a inside :=
  rfl

/-- An optional read of the vector is the optional read of its elements. -/
@[simp] theorem getElem?_eq (v : RootedVector α length) (index : Nat) :
    v[index]? = v.elements[index]? := by
  by_cases inside : index < length
  · rw [Vector.getElem?_eq_getElem inside]
    exact dite_eq_left inside
  · rw [Vector.getElem?_eq_none (Nat.le_of_not_lt inside)]
    exact dite_eq_right inside

/-- Reading the element just written gives it back. -/
@[simp] theorem getElem_set_self (v : RootedVector α length) (index : Nat) (a : α)
    (inside : index < length) : (v.set index a inside)[index] = a := by
  show (v.elements.set index a inside)[index] = a
  simp

/-- Reading another element after a write gives what was there. -/
theorem getElem_set_ne (v : RootedVector α length) {index other : Nat} (a : α)
    (inside : index < length) (within : other < length) (differ : index ≠ other) :
    (v.set index a inside)[other] = v[other] := by
  show (v.elements.set index a inside)[other] = v.elements[other]
  simp [differ]

end RootedVector

section Projection

variable {α : Type} [SszType α] [LawfulSszProjection α]

/-- An element whose counts fit has a root, which is its leaf. -/
theorem root_eq_leafRoot {a : α} (sized : Sized a) : root a = .ok (leafRoot a) := by
  obtain ⟨node, rooted, -⟩ := Ssz.hashTreeRoot_total (desc α) (toValue a)
    LawfulSszProjection.wellFormed (LawfulSszProjection.fits a) sized
  rw [← LawfulSszProjection.root_eq] at rooted
  simp [leafRoot, rooted]

/-- Rooting the elements one by one gives their leaves, when every value is sized. -/
theorem mapM_hashTreeRoot_toValue [AlwaysSized α] (items : List α) :
    items.mapM (fun a => Ssz.hashTreeRoot (desc α) (toValue a)) = .ok (items.map leafRoot) := by
  have same : (fun a : α => Ssz.hashTreeRoot (desc α) (toValue a)) = fun a => .ok (leafRoot a) := by
    funext a
    rw [← LawfulSszProjection.root_eq, root_eq_leafRoot (AlwaysSized.sized a)]
  rw [same]
  induction items with
  | nil => rfl
  | cons a items ih => simp [List.mapM_cons, ih, bind, Except.bind, pure, Except.pure]

/-- A vector of composite elements has the bounded root of the roots of its elements. -/
theorem hashTreeRoot_vector_leafRoots [AlwaysSized α] {length : Nat}
    (composite : (desc α).isBasic = false)
    (elements : Vector α length) :
    Ssz.hashTreeRoot (.vector (desc α) length) (.seq (elements.toList.map toValue))
      = .ok (subtreeAt (leafRoots elements.toArray) (depthFor length) 0) := by
  have rooted := mapM_hashTreeRoot_toValue elements.toList
  rw [hashTreeRoot_unfold]
  simp [merkleLayout, sequenceLayout, composite, MerkleLayout.nesting, leafChunks,
    slotRoot, List.mapM_map, Function.comp_def, rooted, finishLayout, merkleizeBoundedUnchecked_eq,
    bind, Except.bind, pure, Except.pure]
  congr 1
  apply Array.ext
  · simp [leafRoots]
  · intro index _ _
    simp [leafRoots]

/-- Taking whole parts out of parts of one width takes the same bytes out of their run. -/
theorem extract_concatParts_run {width : Nat} :
    ∀ (parts : List Bytes), (∀ part ∈ parts, part.size = width) → ∀ skip take : Nat,
      (concatParts parts).extract (skip * width) ((skip + take) * width)
        = concatParts ((parts.drop skip).take take)
  | [], _, skip, take => by simp [concatParts]
  | part :: rest, widths, skip, take => by
    have sized : part.size = width := widths part (by simp)
    have restWidths : ∀ other ∈ rest, other.size = width := fun other member =>
      widths other (by simp [member])
    simp only [concatParts, ByteArray.extract_append, sized]
    cases skip with
    | succ skip =>
      -- The first part lies wholly before the run, so the run starts in the rest.
      rw [ByteArray.extract_eq_empty_iff.mpr (by rw [Nat.succ_mul]; omega), ByteArray.empty_append,
        show (skip + 1) * width - width = skip * width by rw [Nat.succ_mul]; omega,
        show (skip + 1 + take) * width - width = (skip + take) * width by
          rw [show skip + 1 + take = (skip + take) + 1 by omega, Nat.succ_mul]; omega,
        extract_concatParts_run rest restWidths skip take]
      simp
    | zero =>
      cases take with
      | zero => simp [concatParts]
      | succ take =>
        -- The run starts with the first part, whole, then takes the rest from the next one.
        have ih := extract_concatParts_run rest restWidths 0 take
        simp only [Nat.zero_mul, Nat.zero_add, Nat.zero_sub, List.drop_zero] at ih ⊢
        rw [show (take + 1) * width - width = take * width by rw [Nat.succ_mul]; omega, ih,
          ← Nat.max_eq_left
            (show part.size ≤ (take + 1) * width by rw [sized, Nat.succ_mul]; omega),
          ByteArray.extract_zero_max_size]
        simp [concatParts]

section Packed

/-- A basic element encodes to the bytes of its leaf, of the width of its type. -/
theorem serialize_elementBytes (basic : (desc α).isBasic = true) (a : α) :
    Ssz.serialize (desc α) (toValue a) = .ok (elementBytes a)
      ∧ (elementBytes a).size = (desc α).itemLength := by
  have fits := LawfulSszProjection.fits a
  unfold elementBytes
  generalize desc α = shape at fits basic ⊢
  generalize toValue a = value at fits ⊢
  cases fits <;> simp [Desc.isBasic] at basic
  case bool b => simp [Ssz.serialize, Desc.itemLength]
  case uint width n bound => simp [Ssz.serialize, bound, Desc.itemLength, uintBytes_size]

/-- Encoding basic elements one by one gives the bytes of their leaves. -/
theorem serializeEach_elementBytes (basic : (desc α).isBasic = true) :
    ∀ items : List α,
      serializeEach (desc α) (items.map toValue) = .ok (items.map elementBytes)
  | [] => by simp [serializeEach_nil]
  | a :: items => by
    simp [serializeEach_cons, (serialize_elementBytes basic a).1,
      serializeEach_elementBytes basic items, bind, Except.bind, pure, Except.pure]

/-- A basic type of a well-formed shape fills a node with a whole number of elements. -/
theorem itemLength_mul_perChunk (basic : (desc α).isBasic = true) :
    (desc α).itemLength * perChunk α = bytesPerChunk := by
  have sound := LawfulSszProjection.wellFormed (α := α)
  unfold perChunk
  generalize desc α = shape at sound basic ⊢
  cases shape <;> simp [Desc.isBasic] at basic
  · simp [Desc.itemLength, bytesPerChunk]
  · rename_i width
    simp only [Desc.wellFormed] at sound
    split at sound
    · rename_i listed
      have member : width ∈ [1, 2, 4, 8, 16, 32] := List.contains_iff_mem.mp listed
      simp only [Desc.itemLength, bytesPerChunk]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · cases sound

/-- Basic elements pack into the leaves that a rooted sequence keeps for them. -/
theorem packElements_elementBytes (basic : (desc α).isBasic = true) (elements : Array α) :
    packElements (elements.toList.map elementBytes) = packedChunks elements := by
  have filled := itemLength_mul_perChunk (α := α) basic
  have widths : ∀ part ∈ elements.toList.map elementBytes, part.size = (desc α).itemLength := by
    intro part member
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp member
    exact (serialize_elementBytes basic a).2
  have size := concatParts_size _ _ widths
  simp only [List.length_map, Array.length_toList] at size
  generalize hw : (desc α).itemLength = width at filled widths size
  have positive := perChunk_pos α
  generalize hk : perChunk α = per at filled positive
  rw [bytesPerChunk] at filled
  have wide : 0 < width := Nat.pos_of_ne_zero (by rintro rfl; simp at filled)
  rw [packElements, fold_parts_eq_concat, ByteArray.empty_append]
  apply Array.ext
  · -- The bytes fill whole nodes of `per` elements each, the last one perhaps in part.
    simp only [packBytes_size, size, packedChunks, Array.size_ofFn, hk, bytesPerChunk]
    rw [← filled, ← Nat.div_div_eq_div_mul]
    congr 1
    have expand : elements.size * width + width * per - 1
        = width * (elements.size + per - 1) + (width - 1) := by
      rw [Nat.mul_sub, Nat.mul_add, Nat.mul_one, Nat.mul_comm elements.size width]
      have : width ≤ width * per := Nat.le_mul_of_pos_right width positive
      omega
    rw [expand, Nat.mul_add_div wide, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  · intro chunk _ _
    simp only [packBytes, packedChunks, packedChunk, Array.getElem_ofFn, hk, bytesPerChunk]
    -- Leaf `chunk` holds the bytes of elements `chunk * per` to `chunk * per + per`.
    have run : (concatParts (elements.toList.map elementBytes)).extract (chunk * 32)
          (chunk * 32 + 32)
        = (elements.extract (chunk * per) (chunk * per + per)).foldl
            (fun bytes a => bytes ++ elementBytes a) .empty := by
      rw [show chunk * 32 + 32 = (chunk * per + per) * width by
          rw [← filled, Nat.add_mul]; ac_rfl,
        show chunk * 32 = (chunk * per) * width by rw [← filled]; ac_rfl,
        extract_concatParts_run _ widths, ← Array.foldl_toList, Array.toList_extract,
        List.extract_eq_take_drop, ← List.foldl_map, fold_parts_eq_concat, ByteArray.empty_append,
        List.map_take, List.map_drop]
      congr 2
      omega
    rw [run]

/-- A vector of basic elements has the bounded root of its packed leaves. -/
theorem hashTreeRoot_vector_packed {length : Nat} (basic : (desc α).isBasic = true)
    (elements : Vector α length) :
    Ssz.hashTreeRoot (.vector (desc α) length) (.seq (elements.toList.map toValue))
      = .ok (subtreeAt (packedChunks elements.toArray)
          (depthFor (chunksForBytes (length * (desc α).itemLength))) 0) := by
  rw [hashTreeRoot_unfold]
  have packed : packElements (elements.toList.map elementBytes) = packedChunks elements.toArray :=
    packElements_elementBytes basic elements.toArray
  have fit : ¬chunksForBytes (length * (desc α).itemLength) < (packedChunks elements.toArray).size
      := by
    rw [← packed, packElements, fold_parts_eq_concat, ByteArray.empty_append, packBytes_size,
      concatParts_size _ _ (fun part member => by
        obtain ⟨a, -, rfl⟩ := List.mem_map.mp member
        exact (serialize_elementBytes basic a).2)]
    simp [chunksForBytes]
  simp [merkleLayout, sequenceLayout, basic, MerkleLayout.packing, leafChunks,
    serializeEach_elementBytes basic, finishLayout, merkleizeBoundedUnchecked_eq,
    bind, Except.bind, pure, Except.pure, packed, fit]

end Packed

namespace RootedVector

variable {length : Nat}

/-- The root of a rooted vector is the root of its elements as a vector. -/
theorem root_eq [CountsBounded α] (v : RootedVector α length) :
    root v = Ssz.hashTreeRoot (desc (RootedVector α length)) (toValue v) := by
  simp only [root, desc, toValue]
  rw [v.built, topOfLevels_eq, sequenceLeaves, leafCapacity]
  by_cases basic : (desc α).isBasic
  · rw [ite_eq_left basic, ite_eq_left basic, hashTreeRoot_vector_packed basic]
  · rw [ite_eq_right basic, ite_eq_right basic,
      hashTreeRoot_vector_leafRoots (by simpa using basic)]

end RootedVector

end Projection

variable {α : Type} [SszType α] [LawfulSszType α]

/--
A rooted vector is lawful when its elements are lawful and bound their counts.

Its length must also be positive.
-/
instance [CountsBounded α] {length : Nat} [NeZero length] :
    LawfulSszType (RootedVector α length) where
  wellFormed := LawfulSszType.wellFormed (α := Vector α length)
  fits v := LawfulSszType.fits (α := Vector α length) v.elements
  ofValue_toValue v := by
    change ofVector <$> (ofValue (toValue v.elements) : Except Err (Vector α length)) = .ok v
    rw [LawfulSszType.ofValue_toValue]
    exact congrArg Except.ok (ext rfl)
  toValue_of_ofValue {value v} made := by
    change ofVector <$> (ofValue value : Except Err (Vector α length)) = .ok v at made
    cases read : (ofValue value : Except Err (Vector α length)) with
    | error fault => simp [read, Functor.map, Except.map] at made
    | ok w =>
      simp only [read, Functor.map, Except.map, Except.ok.injEq] at made
      subst made
      exact LawfulSszType.toValue_of_ofValue (α := Vector α length) read
  ofValue_ne_error {value fault} fits made := by
    change ofVector <$> (ofValue value : Except Err (Vector α length)) = .error fault at made
    cases read : (ofValue value : Except Err (Vector α length)) with
    | error fault => exact LawfulSszType.ofValue_ne_error (α := (Vector α length)) fits read
    | ok w => simp [read, Functor.map, Except.map] at made
  root_eq := RootedVector.root_eq
  encode_eq v := LawfulSszType.encode_eq (α := Vector α length) v.elements

end EthLib.Serialization.Ssz
