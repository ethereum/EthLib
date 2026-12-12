module

public import EthLib.Serialization.Ssz.Typed.RootedList
public import EthLib.Serialization.Proofs.Ssz.Typed.ForkKind
public import EthLib.Serialization.Proofs.Ssz.Typed.Rooted

/-!
# Proofs: rooted fork-chosen lists are lawful

Before the switch, the top of the levels, raised to the depth of the limit, is the bounded root.

From the switch on, the tops of the spine trees fold to the progressive root.

With the length mixed in, either is the root of the list.

A rooted list has the SSZ type and the values of the fork-chosen list with its elements.
-/

@[expose] public section

namespace EthLib.Serialization.Ssz

open Base SszType RootedForkList

namespace RootedForkList

variable {switch fork : Fork} {α : Type} {codec : SszType α} {limit : Nat}
  {progressive : Option Nat}

/-- The elements of the list built from an array are that array. -/
@[simp] theorem data_ofData (data : Array α)
    (bound : withinBound (forkLimit switch fork limit progressive) data.size) :
    (ofData (switch := switch) (codec := codec) data bound).data = data := rfl

/-- The elements of the list built from a fork-chosen list are its elements. -/
@[simp] theorem data_ofForkList (l : ForkList switch fork α limit progressive) :
    (ofForkList (codec := codec) l).data = l.data := rfl

/-- The fork-chosen list of a list built from one is that list. -/
@[simp] theorem toForkList_ofForkList (l : ForkList switch fork α limit progressive) :
    (ofForkList (codec := codec) l).toForkList = l := by
  simp [toForkList]

/-- The elements after a write are the elements with that one replaced. -/
@[simp] theorem data_set (l : RootedForkList switch fork α limit progressive) (index : Nat) (a : α)
    (inside : index < l.data.size) : (l.set index a inside).data = l.data.set index a inside :=
  rfl

/-- The elements after an append are the elements with one more at the end. -/
@[simp] theorem data_push (l : RootedForkList switch fork α limit progressive) (a : α)
    (room : withinBound (forkLimit switch fork limit progressive) (l.data.size + 1)) :
    (l.push a room).data = l.data.push a :=
  rfl

end RootedForkList

section Leaves

variable {α : Type} [SszType α] [LawfulSszProjection α]

/-- A list of composite elements within its limit has the root of the roots of its elements. -/
theorem hashTreeRoot_list_leafRoots [AlwaysSized α] {limit : Nat}
    (composite : (desc α).isBasic = false) (data : Array α) (bound : data.size ≤ limit) :
    Ssz.hashTreeRoot (.list (desc α) limit) (.seq (data.toList.map toValue))
      = (do
          let word ← lengthWord data.size
          return mixIn (subtreeAt (leafRoots data) (depthFor limit) 0) word) := by
  have rooted := mapM_hashTreeRoot_toValue data.toList
  have within : ¬limit < data.size := by omega
  have leaves : (data.toList.map leafRoot).toArray = leafRoots data := by
    apply Array.ext_getElem?
    intro index
    simp [getElem?_leafRoots]
  have size : (leafRoots data).size = data.size := by simp [leafRoots]
  rw [hashTreeRoot_unfold]
  cases word : lengthWord data.size <;>
    simp [merkleLayout, sequenceLayout, composite, MerkleLayout.nesting, leafChunks,
      slotRoot, List.mapM_map, Function.comp_def, rooted, finishLayout,
      merkleizeBoundedUnchecked_eq, bind, Except.bind, pure, Except.pure, within, leaves, size,
      word]

/-- The packed leaves of basic elements within a limit fit in the leaves of that limit. -/
theorem size_packedChunks_le {limit : Nat} (basic : (desc α).isBasic = true) (data : Array α)
    (bound : data.size ≤ limit) :
    (packedChunks data).size ≤ chunksForBytes (limit * (desc α).itemLength) := by
  rw [← packElements_elementBytes basic data, packElements, fold_parts_eq_concat,
    ByteArray.empty_append, packBytes_size, concatParts_size _ _ (fun part member => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp member
      exact (serialize_elementBytes basic a).2)]
  simp only [List.length_map, Array.length_toList, chunksForBytes]
  exact Nat.div_le_div_right (Nat.sub_le_sub_right
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ bound) _) _)

/-- The leaves of a sequence within a limit fit in the leaves of that limit. -/
theorem size_sequenceLeaves_le {limit : Nat} (data : Array α) (bound : data.size ≤ limit) :
    (sequenceLeaves data).size ≤ leafCapacity α limit := by
  unfold sequenceLeaves leafCapacity
  split
  · next basic => exact size_packedChunks_le basic data bound
  · simpa [leafRoots] using bound

/-- A list of basic elements within its limit has the root of its packed leaves. -/
theorem hashTreeRoot_list_packed {limit : Nat} (basic : (desc α).isBasic = true)
    (data : Array α) (bound : data.size ≤ limit) :
    Ssz.hashTreeRoot (.list (desc α) limit) (.seq (data.toList.map toValue))
      = (do
          let word ← lengthWord data.size
          return mixIn (subtreeAt (packedChunks data)
            (depthFor (chunksForBytes (limit * (desc α).itemLength))) 0) word) := by
  have within : ¬limit < data.size := by omega
  have packed := packElements_elementBytes basic data
  have fit : ¬chunksForBytes (limit * (desc α).itemLength) < (packedChunks data).size :=
    Nat.not_lt.mpr (size_packedChunks_le basic data bound)
  rw [hashTreeRoot_unfold]
  cases word : lengthWord data.size <;>
    simp [merkleLayout, sequenceLayout, basic, MerkleLayout.packing, leafChunks,
      serializeEach_elementBytes basic, finishLayout, merkleizeBoundedUnchecked_eq,
      bind, Except.bind, pure, Except.pure, packed, fit, within, word]

/-- The leaves of a progressive list are those of its elements, packed or rooted. -/
theorem hashTreeRoot_progressiveList_leaves [AlwaysSized α] (data : Array α) {bound : Option Nat}
    (within : withinBound bound data.size) :
    Ssz.hashTreeRoot (.progressiveList (desc α) bound) (.seq (data.toList.map toValue))
      = (do
          let word ← lengthWord data.size
          return mixIn (merkleizeProgressiveUnchecked (sequenceLeaves data).toList) word) := by
  rw [hashTreeRoot_unfold]
  have checked := boundCheck_of_withinBound bound data.size within
  cases word : lengthWord data.size
  · simp [merkleLayout, checked, word, bind, Except.bind]
  by_cases basic : (desc α).isBasic
  · have packed := packElements_elementBytes basic data
    simp [merkleLayout, sequenceLayout, basic, MerkleLayout.packing, leafChunks, checked,
      serializeEach_elementBytes basic, finishLayout, bind, Except.bind, pure, Except.pure, packed,
      sequenceLeaves, word]
  · have rooted := mapM_hashTreeRoot_toValue data.toList
    have leaves : (data.toList.map leafRoot).toArray = leafRoots data := by
      apply Array.ext_getElem?
      intro index
      simp [getElem?_leafRoots]
    simp [merkleLayout, sequenceLayout, basic, MerkleLayout.nesting, leafChunks, checked,
      slotRoot, List.mapM_map, Function.comp_def, rooted, finishLayout, bind, Except.bind, pure,
      Except.pure, leaves, sequenceLeaves, word]

/-- An empty spine is the zero node. -/
@[simp] theorem spineRoot_nil (level : Nat) : spineRoot level [] = zeroChunk :=
  rfl

/-- A spine hashes the top of its first tree against the spine of the trees after it. -/
theorem spineRoot_cons (level : Nat) (levels : List (Array Bytes))
    (rest : List (List (Array Bytes))) :
    spineRoot level (levels :: rest)
      = combine (topOfLevels (2 * level) levels) (spineRoot (level + 1) rest) := by
  simp [spineRoot, List.zipIdx_cons, spine_cons]

/-- The spine trees from a leaf on fold to the progressive root of the leaves from there on. -/
theorem spineRoot_spineLevels (leaves : Array Bytes) :
    ∀ (start level : Nat), spineRoot level (spineLevels leaves start level)
      = merkleizeProgressiveUnchecked (leaves.toList.drop start) level := by
  intro start level
  induction start, level using spineLevels_induct leaves with
  | case1 start level inside ih =>
    have nonempty : (leaves.toList.drop start).isEmpty = false := by simp; omega
    have slice : ((leaves.toList.drop start).take (4 ^ level)).toArray
        = leaves.extract start (start + 4 ^ level) := by
      apply Array.toList_inj.mp
      simp
    -- A tree of `4 ^ level` leaves has twice as many levels.
    have depth : depthFor (4 ^ level) = 2 * level := by
      rw [show 4 ^ level = 2 ^ (2 * level) by rw [Nat.pow_mul]]
      exact depthFor_pow _
    rw [spineLevels_unfold leaves, ite_eq_left inside, spineRoot_cons, ih,
      merkleizeProgressiveUnchecked_unfold (leaves.toList.drop start), nonempty]
    simp only [Bool.false_eq_true, ↓reduceIte, slice, depth, List.drop_drop, topOfLevels_eq]
  | case2 start level outside =>
    rw [spineLevels_unfold leaves, ite_eq_right outside, spineRoot_nil,
      merkleizeProgressiveUnchecked_unfold, List.drop_eq_nil_of_le (by simp; omega)]
    rfl

end Leaves

namespace RootedForkList

variable {switch fork : Fork} {α : Type} {codec : SszType α} [LawfulSszProjection α] {limit : Nat}
  {progressive : Option Nat}

/-- The root of a rooted list is the root of its elements as a fork-chosen list. -/
theorem root_eq [CountsBounded α] (l : RootedForkList switch fork α limit progressive) :
    root l = Ssz.hashTreeRoot (desc (RootedForkList switch fork α limit progressive)) (toValue l) :=
    by
  by_cases before : fork < switch
  · simp only [root, before, ite_true, desc, toValue, toForkList, not_switch_of_lt before,
      ite_false]
    have fits := size_sequenceLeaves_le l.data (le_of_forkLimit l.bound before)
    rw [size_sequenceLeaves] at fits
    rw [l.built, forkListLevels, ite_eq_left before, size_sequenceLeaves,
      raiseLevels_buildLevels_leaves, Nat.add_sub_cancel' (depthFor_le_depthFor fits),
      topOfLevels_eq, sequenceLeaves, leafCapacity]
    by_cases basic : (desc α).isBasic
    · rw [ite_eq_left basic, ite_eq_left basic,
        hashTreeRoot_list_packed basic _ (le_of_forkLimit l.bound before)]
    · rw [ite_eq_right basic, ite_eq_right basic,
        hashTreeRoot_list_leafRoots (by simpa using basic) _ (le_of_forkLimit l.bound before)]
  · simp only [root, before, ite_false, desc, toValue, toForkList]
    rw [ite_eq_left (show switch ≤ fork from Nat.le_of_not_lt before), l.spineBuilt,
      forkListSpine, ite_eq_right before, spineRoot_spineLevels, List.drop_zero,
      hashTreeRoot_progressiveList_leaves _ (by
        have within := l.bound
        rwa [forkLimit_of_switch (show switch ≤ fork from Nat.le_of_not_lt before)] at within)]

end RootedForkList

/-- A rooted list is a lawful projection when its elements are and bound their counts. -/
instance {switch fork : Fork} {α : Type} {codec : SszType α} [LawfulSszProjection α]
    {limit : Nat} {progressive : Option Nat} [CountsBounded α] :
    LawfulSszProjection (RootedForkList switch fork α limit progressive) where
  wellFormed := LawfulSszProjection.wellFormed (α := ForkList switch fork α limit progressive)
  fits l := LawfulSszProjection.fits (α := ForkList switch fork α limit progressive) l.toForkList
  toValue_of_ofValue {value l} made := by
    change ofForkList <$>
      (ofValue value : Except Err (ForkList switch fork α limit progressive)) = .ok l
      at made
    cases read : (ofValue value : Except Err (ForkList switch fork α limit progressive)) with
    | error fault => simp [read, Functor.map, Except.map] at made
    | ok m =>
      simp only [read, Functor.map, Except.map, Except.ok.injEq] at made
      subst made
      show toValue (ofForkList m).toForkList = value
      rw [toForkList_ofForkList]
      exact LawfulSszProjection.toValue_of_ofValue (α := ForkList switch fork α limit progressive)
        read
  ofValue_ne_error {value fault} fits made := by
    change ofForkList <$> (ofValue value : Except Err (ForkList switch fork α limit progressive)) =
      .error fault at made
    cases read : (ofValue value : Except Err (ForkList switch fork α limit progressive)) with
    | error fault =>
      exact LawfulSszProjection.ofValue_ne_error (α := ForkList switch fork α limit progressive)
        fits read
    | ok w => simp [read, Functor.map, Except.map] at made
  root_eq := RootedForkList.root_eq
  encode_eq l :=
    LawfulSszProjection.encode_eq (α := ForkList switch fork α limit progressive) l.toForkList

/-- A rooted list whose elements each read back from their values reads back. -/
theorem RootedForkList.ofValue_toValue_of {switch fork : Fork} {α : Type} {codec : SszType α}
    [CountsBounded α] {limit : Nat} {progressive : Option Nat}
    {l : RootedForkList switch fork α limit progressive}
    (back : ∀ a ∈ l.data, ofValue (toValue a) = .ok a) : ofValue (toValue l) = .ok l := by
  change ofForkList <$>
    (ofValue (toValue l.toForkList) : Except Err (ForkList switch fork α limit progressive)) =
      .ok l
  rw [ForkList.ofValue_toValue_of back]
  exact congrArg Except.ok (RootedForkList.ext (RootedForkList.data_ofForkList _))

/-- A rooted list is lawful when its elements are lawful and bound their counts. -/
instance {switch fork : Fork} {α : Type} {codec : SszType α} [LawfulSszType α] [CountsBounded α]
    {limit : Nat} {progressive : Option Nat} :
    LawfulSszType (RootedForkList switch fork α limit progressive) :=
  .ofProjection fun _ =>
    RootedForkList.ofValue_toValue_of fun a _ => LawfulSszType.ofValue_toValue a

end EthLib.Serialization.Ssz
