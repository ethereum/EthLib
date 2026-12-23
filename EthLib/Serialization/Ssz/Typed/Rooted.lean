module

public import EthLib.Serialization.Ssz.Typed.Collections

/-!
# Typed SSZ values: vectors that keep their Merkle tree

A rooted vector holds its elements together with every level of their Merkle tree.

In the comments, `H` is SHA-256 and `Z_h` is the root of an all-zero tree of height `h`.
-/

@[expose] public section

namespace EthLib.Serialization.Ssz

/-- A value held as computed, or as the code that computes it on its first read. -/
inductive DeferredForm (α : Type) where
  /-- A value already computed. -/
  | now (value : α)
  /-- A value that its first read computes and keeps. -/
  | later (value : Thunk α)

/-- The value of a form, computed if it is not yet. -/
def DeferredForm.get {α : Type} : DeferredForm α → α
  | .now value => value
  | .later value => value.get

/--
A value computed now or on its first read.

The two forms of one value are equal, so a deferred value is fixed by the value it gives.
-/
def Deferred (α : Type) : Type :=
  Quot fun first second : DeferredForm α => first.get = second.get

namespace Deferred

variable {α : Type}

/-- A value already computed. -/
def now (value : α) : Deferred α :=
  Quot.mk _ (.now value)

/-- A value that its first read computes and keeps. -/
def later (value : Unit → α) : Deferred α :=
  Quot.mk _ (.later (Thunk.mk value))

/-- The value, computed on the first read of a deferred one. -/
def get (d : Deferred α) : α :=
  Quot.lift DeferredForm.get (fun _ _ same => same) d

@[simp] theorem get_now (value : α) : (now value).get = value := rfl

@[simp] theorem get_later (value : Unit → α) : (later value).get = value () := rfl

/-- Two deferred values that give the same value are the same. -/
theorem ext {d e : Deferred α} (same : d.get = e.get) : d = e := by
  induction d using Quot.ind
  induction e using Quot.ind
  exact Quot.sound same

end Deferred

/--
The Merkle node one level above a level whose subtrees have a height, at an index.

The level stands in as the leaves, and an entry past it is the zero subtree of that height.
-/
def parentAt (height : Nat) (level : Array Bytes) (index : Nat) : Bytes :=
  -- The parent `i` is `H(E[2i] || E[2i + 1])`, `E` the level, an entry past it read as `Z_h`.
  --
  -- The parent is one node step of the generic Merkle tree, with the level as its leaves.
  (Cryptography.Merkle.node (m := Id) (fun _ => combine)
    (fun position => level[position]?.getD (zeroSubtree height)) { level := 1, index }).run

/-- The node above two entries hashes them, the left one first. -/
theorem parentAt_eq (height : Nat) (level : Array Bytes) (index : Nat) :
    parentAt height level index
      = combine (level[2 * index]?.getD (zeroSubtree height))
          (level[2 * index + 1]?.getD (zeroSubtree height)) :=
  rfl

/-- The level above a level whose subtrees have a height: each pair of entries hashed together. -/
def pairUp (height : Nat) (level : Array Bytes) : Array Bytes :=
  -- A level of `n` entries has `ceil(n / 2)` parents above it.
  --
  -- An odd last entry is paired with the zero subtree.
  Array.ofFn (n := level.size.ceilDiv 2) fun index => parentAt height level index

/--
The given level, whose subtrees have a height, then the given count of levels above it.

The first level is the one given, and each next one pairs up the entries of the one below.
-/
def buildLevels (height : Nat) (level : Array Bytes) : Nat → List (Array Bytes)
  -- No level above: the given level is the top.
  | 0 => [level]
  -- Each level above pairs up the one below, so `d` levels above the leaves reach depth `d`.
  | above + 1 => level :: buildLevels (height + 1) (pairUp height level) above

/-- The levels always start with the given level. -/
theorem head?_buildLevels (height : Nat) (level : Array Bytes) (above : Nat) :
    (buildLevels height level above).head? = some level := by
  cases above <;> rfl

/-- The levels are never empty. -/
theorem buildLevels_ne_nil (height : Nat) (level : Array Bytes) (above : Nat) :
    buildLevels height level above ≠ [] := by
  cases above <;> nofun

/--
A level with the entry at a position replaced by a node.

At the end of the level, the node is appended instead.
-/
def writeEntry (level : Array Bytes) (position : Nat) (node : Bytes) : Array Bytes :=
  if inside : position < level.size then level.set position node inside else level.push node

/--
The levels after one entry of the first level is written, replaced or appended.

Each level above changes in one entry, the parent of the entry written below it.
-/
def updateLevels (height position : Nat) (node : Bytes) : List (Array Bytes) → List (Array Bytes)
  | [] => []
  -- The entry at position `p` is written, then its parent at `floor(p / 2)` is rehashed above.
  | level :: rest =>
    let level := writeEntry level position node
    match rest with
    -- The top level has no parent to rehash.
    | [] => [level]
    | rest =>
      level :: updateLevels (height + 1) (position / 2) (parentAt height level (position / 2)) rest

/-- Writing at most one past the end changes the entry at the position and no other. -/
theorem getElem?_writeEntry {level : Array Bytes} {position : Nat} (within : position ≤ level.size)
    (node : Bytes) (index : Nat) :
    (writeEntry level position node)[index]?
      = if position = index then some node else level[index]? := by
  unfold writeEntry
  split
  · simp [Array.getElem?_set]
  · simp only [Array.getElem?_push]
    split <;> split <;> first | rfl | omega

/-- An entry of a paired-up level is the parent of two entries below, inside the level. -/
theorem getElem?_pairUp (height : Nat) (level : Array Bytes) (index : Nat) :
    (pairUp height level)[index]?
      = if index < level.size.ceilDiv 2 then some (parentAt height level index) else none := by
  simp only [pairUp, Array.getElem?_ofFn]
  split <;> rfl

/-- Pairing up a level after one entry is written writes the one entry above it. -/
theorem pairUp_writeEntry (height : Nat) (level : Array Bytes) {position : Nat}
    (within : position ≤ level.size) (node : Bytes) :
    pairUp height (writeEntry level position node)
      = writeEntry (pairUp height level) (position / 2)
          (parentAt height (writeEntry level position node) (position / 2)) := by
  have higher : position / 2 ≤ (pairUp height level).size := by
    simp only [pairUp, Array.size_ofFn, Nat.ceilDiv]
    omega
  have size : (writeEntry level position node).size = max level.size (position + 1) := by
    unfold writeEntry
    split <;> simp <;> omega
  apply Array.ext_getElem?
  intro index
  rw [getElem?_writeEntry higher, getElem?_pairUp, getElem?_pairUp, size]
  by_cases same : position / 2 = index
  · subst same
    rw [ite_eq_left (by unfold Nat.ceilDiv; omega), ite_eq_left rfl]
  · -- The two entries under another parent are not the one written.
    have unchanged : parentAt height (writeEntry level position node) index
        = parentAt height level index := by
      simp only [parentAt_eq, getElem?_writeEntry within]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [unchanged, ite_eq_right same]
    by_cases inside : index < level.size.ceilDiv 2
    · rw [ite_eq_left inside, ite_eq_left (by unfold Nat.ceilDiv at inside ⊢; omega)]
    · rw [ite_eq_right inside, ite_eq_right (by unfold Nat.ceilDiv at inside ⊢; omega)]

/--
Updating the levels of a tree gives the levels of the tree over the written first level.

The position is inside the first level or just past it.
-/
theorem updateLevels_buildLevels :
    ∀ (above height : Nat) (level : Array Bytes) {position : Nat}
      (_ : position ≤ level.size) (node : Bytes),
      updateLevels height position node (buildLevels height level above)
        = buildLevels height (writeEntry level position node) above
  | 0, height, level, position, _, node => by
    simp [buildLevels, updateLevels]
  | above + 1, height, level, position, within, node => by
    have higher : position / 2 ≤ (pairUp height level).size := by
      simp only [pairUp, Array.size_ofFn, Nat.ceilDiv]
      omega
    rw [buildLevels, buildLevels, pairUp_writeEntry height level within,
      ← updateLevels_buildLevels above (height + 1) _ higher]
    -- The levels above the first are never empty, so the update goes on up.
    obtain ⟨first, rest, nonempty⟩ :
        ∃ first rest, buildLevels (height + 1) (pairUp height level) above = first :: rest := by
      cases above <;> exact ⟨_, _, rfl⟩
    rw [nonempty]
    simp only [updateLevels]

/--
The levels with a count of levels built on top, from the top level given.

The height is that of the subtrees in the top level given.
-/
def raiseLevels (height : Nat) (levels : List (Array Bytes)) (count : Nat) : List (Array Bytes) :=
  -- A tree of depth `d` raised to depth `d + c`: its top paired with zero subtrees `c` times.
  levels ++ (buildLevels height (levels.getLast?.getD #[]) count).tail

/-- Raising the levels of a tree gives the levels of the same leaves up to a greater height. -/
theorem raiseLevels_buildLevels (height : Nat) (level : Array Bytes) (count above : Nat) :
    raiseLevels (height + above) (buildLevels height level above) count
      = buildLevels height level (above + count) := by
  induction above generalizing height level with
  | zero => cases count <;> simp [raiseLevels, buildLevels]
  | succ above ih =>
    -- The levels above the first are never empty, so the top is theirs.
    obtain ⟨first, rest, nonempty⟩ :
        ∃ first rest, buildLevels (height + 1) (pairUp height level) above = first :: rest := by
      cases above <;> exact ⟨_, _, rfl⟩
    have below := ih (height + 1) (pairUp height level)
    rw [show height + 1 + above = height + (above + 1) by omega, raiseLevels, nonempty] at below
    rw [raiseLevels, buildLevels, nonempty, show above + 1 + count = above + count + 1 by omega,
      buildLevels, ← below]
    simp

/-- Raising the levels over the leaves gives their levels up to a greater height. -/
theorem raiseLevels_buildLevels_leaves (level : Array Bytes) (above count : Nat) :
    raiseLevels above (buildLevels 0 level above) count = buildLevels 0 level (above + count) := by
  simpa using raiseLevels_buildLevels 0 level count above

/-- The top node of a tree from its levels, or the zero subtree of its depth if it has no leaf. -/
def topOfLevels (depth : Nat) (levels : List (Array Bytes)) : Bytes :=
  -- The root is entry 0 of the top level; a tree with no leaf is all zero, so its root is `Z_d`.
  ((levels.getLast?.bind fun top => top[0]?)).getD (zeroSubtree depth)

open SszType

/-- The leaf of an element in a rooted sequence: its root, or the zero node if it has none. -/
def leafRoot {α : Type} [SszType α] (a : α) : Bytes :=
  -- A composite element is one leaf, its root.
  --
  -- An element of a lawful type whose counts are bounded always has a root.
  --
  -- The SSZ type of a rooted sequence asks its element type to bound its counts.
  --
  -- So under that type, the zero node stands in only for an element type that is not lawful.
  match root a with
  | .ok node => node
  | .error _ => zeroChunk

/-- The leaves of a rooted sequence: the roots of its elements. -/
def leafRoots {α : Type} [SszType α] (elements : Array α) : Array Bytes :=
  -- A loop over the indices: a map over a generic element type keeps one stack frame per element.
  Array.ofFn fun index : Fin elements.size => leafRoot elements[index]

/-- Each leaf is the root of the element at its index. -/
theorem getElem?_leafRoots {α : Type} [SszType α] (elements : Array α) (index : Nat) :
    (leafRoots elements)[index]? = elements[index]?.map leafRoot := by
  simp only [leafRoots, Array.getElem?_ofFn]
  split <;> simp_all

/-- The leaves of a rooted sequence are the leaf of each element, in order. -/
theorem leafRoots_eq_map {α : Type} [SszType α] (elements : Array α) :
    leafRoots elements = elements.map leafRoot := by
  apply Array.ext_getElem?
  intro index
  rw [getElem?_leafRoots, Array.getElem?_map]

/-- The encoding of an element, or no bytes if it has none. -/
def elementBytes {α : Type} [SszType α] (a : α) : Bytes :=
  -- A lawful element always has an encoding, so the empty one never stands in.
  match Ssz.serialize (desc α) (toValue a) with
  | .ok bytes => bytes
  | .error _ => .empty

/-- How many elements of a basic type share one leaf: those that fit in a node, at least one. -/
def perChunk (α : Type) [SszType α] : Nat :=
  -- Basic elements of `L` bytes pack `k = 32 / L` to a chunk, since the basic widths divide 32.
  max 1 (bytesPerChunk / (desc α).itemLength)

/-- The leaf at an index of basic elements: the encodings of its elements, padded to a node. -/
def packedChunk {α : Type} [SszType α] (elements : Array α) (index : Nat) : Bytes :=
  -- Chunk `i` holds the elements `i * k` to `i * k + k - 1`, serialized and concatenated.
  --
  -- With `k * L = 32`, this is chunk `i` of the packing of all the elements.
  let start := index * perChunk α
  -- A loop over the few elements of the leaf, never over the whole sequence.
  let piece := (elements.extract start (start + perChunk α)).foldl
    (fun bytes a => bytes ++ elementBytes a) .empty
  -- Each chunk is right-padded with zero bytes to 32; only the last one can be short.
  piece ++ ⟨Array.replicate (bytesPerChunk - piece.size) 0⟩

/-- The leaves of basic elements, each holding the elements that share it. -/
def packedChunks {α : Type} [SszType α] (elements : Array α) : Array Bytes :=
  -- `n` elements fill `ceil(n / k)` chunks, as their packing does.
  Array.ofFn fun index : Fin (elements.size.ceilDiv (perChunk α)) =>
    packedChunk elements index

/-- The leaves of a rooted sequence: packed elements if they are basic, else their roots. -/
def sequenceLeaves {α : Type} [SszType α] (elements : Array α) : Array Bytes :=
  -- Basic elements: the chunks of their packing; composite elements: one chunk each, its root.
  if (desc α).isBasic then packedChunks elements else leafRoots elements

/-- The count of leaves a capacity of elements takes, as SSZ measures a tree's width. -/
def leafCapacity (α : Type) [SszType α] (count : Nat) : Nat :=
  -- `N` basic elements of `L` bytes take `ceil(N * L / 32)` chunks, and `N` composite ones `N`.
  if (desc α).isBasic then chunksForBytes (count * (desc α).itemLength) else count

/-- The position of the leaf that holds the element at an index. -/
def leafIndex (α : Type) [SszType α] (index : Nat) : Nat :=
  -- A packed element `i` sits in chunk `floor(i / k)`, and a composite one in leaf `i`.
  if (desc α).isBasic then index / perChunk α else index

/-- The count of leaves that a count of elements fills. -/
def leafCount (α : Type) [SszType α] (count : Nat) : Nat :=
  -- `n` packed elements fill `ceil(n / k)` chunks, and `n` composite ones `n` leaves.
  if (desc α).isBasic then count.ceilDiv (perChunk α) else count

/-- The leaf that holds the element at an index, once that element is the one given. -/
def leafNode {α : Type} [SszType α] (elements : Array α) (index : Nat) (a : α) : Bytes :=
  -- A packed element changes its whole chunk, so the chunk is packed again from the elements.
  if (desc α).isBasic then packedChunk elements (index / perChunk α) else leafRoot a

/-- A positive count of elements shares each leaf. -/
theorem perChunk_pos (α : Type) [SszType α] : 0 < perChunk α :=
  Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_left _ _)

/-- Leaf `index` lies within the leaves of `count` elements exactly when its first element does. -/
theorem lt_chunks_iff {per : Nat} (positive : 0 < per) (index count : Nat) :
    index < count.ceilDiv per ↔ index * per < count := by
  rw [Nat.ceilDiv, Nat.lt_div_iff_mul_lt positive]
  omega

/-- An element sits in leaf `chunk` exactly when it lies in that leaf's run of elements. -/
theorem div_eq_iff_between {per : Nat} (positive : 0 < per) (index chunk : Nat) :
    index / per = chunk ↔ chunk * per ≤ index ∧ index < chunk * per + per := by
  rw [Nat.div_eq_iff positive]
  omega

/-- A packed leaf reads only the elements of its own run. -/
theorem packedChunk_congr {α : Type} [SszType α] {elements other : Array α} {chunk : Nat}
    (same : ∀ offset, offset < perChunk α →
      elements[chunk * perChunk α + offset]? = other[chunk * perChunk α + offset]?) :
    packedChunk elements chunk = packedChunk other chunk := by
  have runs : elements.extract (chunk * perChunk α) (chunk * perChunk α + perChunk α)
      = other.extract (chunk * perChunk α) (chunk * perChunk α + perChunk α) := by
    apply Array.ext_getElem?
    intro offset
    rw [Array.getElem?_extract, Array.getElem?_extract]
    by_cases inside : offset < perChunk α
    · have here := same offset inside
      -- Both runs end where the leaf or the sequence ends, so they hold the same elements.
      by_cases left : offset < min (chunk * perChunk α + perChunk α) elements.size
          - chunk * perChunk α
      · rw [ite_eq_left left]
        by_cases right : offset < min (chunk * perChunk α + perChunk α) other.size
            - chunk * perChunk α
        · rw [ite_eq_left right, here]
        · rw [ite_eq_right right, here]
          exact Array.getElem?_eq_none (by omega)
      · rw [ite_eq_right left]
        by_cases right : offset < min (chunk * perChunk α + perChunk α) other.size
            - chunk * perChunk α
        · rw [ite_eq_left right, ← here]
          exact (Array.getElem?_eq_none (by omega)).symm
        · rw [ite_eq_right right]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  simp only [packedChunk, runs]

/-- The leaf of an element inside the sequence or just past it is inside the leaves or just past. -/
theorem leafIndex_le {α : Type} [SszType α] {elements : Array α} {index : Nat}
    (within : index ≤ elements.size) : leafIndex α index ≤ (sequenceLeaves elements).size := by
  unfold leafIndex sequenceLeaves
  split
  · simp only [packedChunks, Array.size_ofFn, Nat.ceilDiv]
    apply Nat.le_of_lt_succ
    rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le (perChunk_pos α)]
    have := Nat.div_mul_le_self index (perChunk α)
    have := perChunk_pos α
    omega
  · simpa [leafRoots] using within

/-- The leaves of a sequence are as many as its count of elements fills. -/
theorem size_sequenceLeaves {α : Type} [SszType α] (elements : Array α) :
    (sequenceLeaves elements).size = leafCount α elements.size := by
  unfold sequenceLeaves leafCount
  split <;> simp [packedChunks, leafRoots]

/-- One more element fills at least as many leaves. -/
theorem leafCount_le_succ (α : Type) [SszType α] (count : Nat) :
    leafCount α count ≤ leafCount α (count + 1) := by
  unfold leafCount
  split
  · exact Nat.div_le_div_right (by omega)
  · omega

/--
Writing one element, inside or just past the end, writes the one leaf that holds it.

The other elements stay where they were.
-/
theorem sequenceLeaves_write {α : Type} [SszType α] {elements written : Array α} {index : Nat}
    {a : α} (put : written[index]? = some a)
    (grow : written.size = elements.size ∨ (written.size = elements.size + 1 ∧
      index = elements.size))
    (others : ∀ other, other ≠ index → written[other]? = elements[other]?) :
    sequenceLeaves written = writeEntry (sequenceLeaves elements) (leafIndex α index)
      (leafNode written index a) := by
  have inside : index < written.size := (Array.getElem?_eq_some_iff.mp put).1
  have positive := perChunk_pos α
  unfold sequenceLeaves leafIndex leafNode
  split
  · -- Basic elements: only the leaf of the written element reads it.
    have within : index / perChunk α ≤ (packedChunks elements).size := by
      simp only [packedChunks, Array.size_ofFn, Nat.ceilDiv]
      apply Nat.le_of_lt_succ
      rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le positive]
      have := Nat.div_mul_le_self index (perChunk α)
      omega
    apply Array.ext_getElem?
    intro chunk
    rw [getElem?_writeEntry within]
    simp only [packedChunks, Array.getElem?_ofFn]
    by_cases same : index / perChunk α = chunk
    · subst same
      rw [dite_eq_left ((lt_chunks_iff positive _ _).mpr (by
        have := Nat.div_mul_le_self index (perChunk α)
        omega)), ite_eq_left rfl]
    · rw [ite_eq_right same]
      have away := mt (div_eq_iff_between positive index chunk).mpr same
      have unchanged : packedChunk written chunk = packedChunk elements chunk :=
        packedChunk_congr fun offset _ => others _ (by omega)
      rw [unchanged]
      by_cases before : chunk * perChunk α < elements.size
      · rw [dite_eq_left ((lt_chunks_iff positive _ _).mpr (by omega)),
          dite_eq_left ((lt_chunks_iff positive _ _).mpr before)]
      · rw [dite_eq_right (fun lt => before ((lt_chunks_iff positive _ _).mp lt)),
          dite_eq_right (fun lt => by have := (lt_chunks_iff positive _ _).mp lt; omega)]
  · -- Composite elements: each leaf is the root of its own element.
    apply Array.ext_getElem?
    intro other
    rw [getElem?_writeEntry (by simp [leafRoots]; omega), getElem?_leafRoots,
      getElem?_leafRoots]
    by_cases same : index = other
    · subst same
      simp [put]
    · rw [ite_eq_right same, others other (Ne.symm same)]

/-- `Vector[α, length]`, with every level of its Merkle tree. -/
structure RootedVector (α : Type) [SszType α] (length : Nat) where
  /-- The elements, in order. -/
  elements : Vector α length
  /-- The levels of the tree, from the leaves up to the top node, built on their first read. -/
  levels : Deferred (List (Array Bytes))
  /-- The levels are those of the tree over the leaves of the elements. -/
  built :
    levels.get
      = buildLevels 0 (sequenceLeaves elements.toArray) (depthFor (leafCapacity α length))

namespace RootedVector

variable {α : Type} [SszType α] {length : Nat}

/-- A vector with the levels of its tree, built from the leaves up on their first read. -/
def ofVector (elements : Vector α length) : RootedVector α length :=
  -- Vector[type, N]: a tree of the least depth `d` with `2^d >= C`, `C` the leaf capacity.
  let depth := depthFor (leafCapacity α length)
  { elements
    levels := .later fun _ => buildLevels 0 (sequenceLeaves elements.toArray) depth
    built := rfl }

/-- The element at an index. -/
def get (v : RootedVector α length) (index : Nat) (inside : index < length := by get_elem_tactic) :
    α :=
  v.elements[index]

instance : GetElem (RootedVector α length) Nat α fun _ index => index < length where
  getElem v index inside := v.get index inside

/-- The vector with the element at an index replaced, its tree rehashed along one path. -/
def set (v : RootedVector α length) (index : Nat) (a : α)
    (inside : index < length := by get_elem_tactic) : RootedVector α length :=
  -- Read the tree first, so that the write finds the elements and the levels unshared.
  let levels := v.levels.get
  let elements := v.elements.set index a inside
  -- The leaf that holds the element changes, then its path to the root, one parent per level.
  let node := leafNode elements.toArray index a
  { elements
    levels := .now (updateLevels 0 (leafIndex α index) node levels)
    built := by
      simp only [levels, elements, node, Deferred.get_now]
      rw [v.built, updateLevels_buildLevels _ 0 _ (leafIndex_le (by simp; omega))]
      congr 1
      symm
      apply sequenceLeaves_write (by simp [inside]) (.inl (by simp))
      intro other differ
      simp [Vector.toArray_set, Ne.symm differ] }

/-- The leaves of the tree, read from its first level. -/
def leaves (v : RootedVector α length) : Array Bytes :=
  v.levels.get.head (by rw [v.built]; exact buildLevels_ne_nil _ _ _)

/-- The first level of the tree holds the leaves of the elements. -/
theorem leaves_eq (v : RootedVector α length) :
    v.leaves = sequenceLeaves v.elements.toArray := by
  unfold leaves
  rw [List.head_eq_iff_head?_eq_some, v.built, head?_buildLevels]

/-- The elements after the first `count`, then the fresh elements, so that the length stays. -/
def shiftElements (v : RootedVector α length) {count : Nat} (fresh : Vector α count)
    (le : count ≤ length) : Vector α length :=
  ⟨v.elements.toArray.extract count length ++ fresh.toArray, by simp; omega⟩

/--
The vector with its first `count` elements dropped and the fresh elements appended.

Composite elements keep the leaves of the elements that stay, so only the fresh leaves are hashed.

The levels above the leaves are built again on their first read.
-/
def shift (v : RootedVector α length) {count : Nat} (fresh : Vector α count)
    (le : count ≤ length) : RootedVector α length :=
  -- The elements after the first `c`, then the `c` fresh ones, so the vector keeps its length.
  let elements := v.shiftElements fresh le
  let depth := depthFor (leafCapacity α length)
  -- Basic elements share leaves, so a shift that is not by whole leaves moves every leaf.
  let leaves := fun _ : Unit =>
    if (desc α).isBasic then sequenceLeaves elements.toArray
    else v.leaves.extract count length ++ leafRoots fresh.toArray
  { elements
    levels := .later fun _ => buildLevels 0 (leaves ()) depth
    built := by
      simp only [Deferred.get_later]
      congr 1
      simp only [leaves, sequenceLeaves]
      split
      · rfl
      · rw [leaves_eq, sequenceLeaves, ite_eq_right (by assumption), leafRoots_eq_map,
          leafRoots_eq_map, leafRoots_eq_map]
        simp [elements, shiftElements, Array.map_append, Array.map_extract] }

/-- The elements of a shifted vector are the shifted elements. -/
@[simp] theorem elements_shift (v : RootedVector α length) {count : Nat} (fresh : Vector α count)
    (le : count ≤ length) : (v.shift fresh le).elements = v.shiftElements fresh le := rfl

/-- Two rooted vectors with the same elements are the same, since the elements fix the levels. -/
theorem ext {v w : RootedVector α length} (same : v.elements = w.elements) : v = w := by
  cases v with
  | mk elements levels built =>
    cases w with
    | mk _ other built' =>
      subst same
      cases Deferred.ext (built.trans built'.symm)
      rfl

instance [Repr α] : Repr (RootedVector α length) where
  reprPrec v := reprPrec v.elements

instance [DecidableEq α] : DecidableEq (RootedVector α length) := fun v w =>
  if same : v.elements = w.elements then isTrue (ext same)
  else isFalse fun equal => same (equal ▸ rfl)

end RootedVector

open RootedVector

/-- `Vector[α, length]`, which reads its root from the top of its levels. -/
instance {α : Type} [SszType α] [SszType.CountsBounded α] {length : Nat} :
    SszType (RootedVector α length) where
  desc := desc (Vector α length)
  toValue v := toValue v.elements
  -- A decoded vector builds its tree on the first read of the root or the first write.
  --
  -- A call that never needs the tree then never hashes it.
  ofValue value := ofVector <$> ofValue value
  -- Vector[type, N]: the root of its leaves at the depth of the capacity, with no mix-in.
  --
  -- The root is read from the top level, and the proofs show that it is the root of the vector.
  --
  -- A lawful element type that bounds its counts gives every element a root.
  --
  -- So for a lawful element type, no leaf falls back to the zero node.
  root v := .ok (topOfLevels (depthFor (leafCapacity α length)) v.levels.get)
  encode v := encode v.elements

end EthLib.Serialization.Ssz
