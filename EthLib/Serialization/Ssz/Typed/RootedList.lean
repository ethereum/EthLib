module

public import EthLib.Serialization.Ssz.Typed.ForkKind
public import EthLib.Serialization.Ssz.Typed.Rooted

/-!
# Typed SSZ values: fork-chosen lists that keep their Merkle tree

A rooted fork-chosen list holds its elements together with every level of their Merkle tree.

From the switch fork on, the list follows the progressive spine of [EIP-7916][eip7916].

Its root mixes in the length as [EIP-7916][eip7916-root] states for a progressive list.

In the comments, `H` is SHA-256 and `Z_h` is the root of an all-zero tree of height `h`.

`d(m)` is the least depth with `2^d(m) >= m`, and `len` is the length as a 32-byte word.

[eip7916]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7916.md#progressive-merkle-tree
[eip7916-root]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7916.md#merkleization
-/

@[expose] public section

namespace EthLib.Serialization.Ssz

open Base SszType

/--
The levels a fork-chosen list keeps over its leaves.

Before the switch, they are the levels of the least deep tree that holds the leaves.

From the switch on, there are none.
-/
def forkListLevels (switch fork : Fork) (leaves : Array Bytes) : List (Array Bytes) :=
  -- Before the switch: the levels of depth `d(n)` over `n` leaves, the least deep tree.
  --
  -- They reach only as high as the leaves need, so a write costs a hash per level of that tree.
  --
  -- EthLib's choice: the depth that the limit sets is reached only at the root, with zero subtrees.
  if fork < switch then buildLevels 0 leaves (depthFor leaves.size) else []

/--
The levels of the trees on a progressive spine, from the tree that starts at a given leaf.

Each tree stands over one run of the progressive spine, so a run at `level` has `2 * level` levels.
-/
def spineLevels (leaves : Array Bytes) (start level : Nat) : List (List (Array Bytes)) :=
  -- EIP-7916: level `k` takes the next `4^k` chunks, in a tree of `4^k` leaves, so depth `2k`.
  --
  -- So the leaves fill a spine of trees of one, four, sixteen leaves and so on.
  (progressiveWindows (leaves.toList.drop start) level).map fun (window, windowLevel) =>
    buildLevels 0 window.toArray (2 * windowLevel)

/-- The spine trees from a leaf: none past the leaves, else the tree over the next `4 ^ level`. -/
theorem spineLevels_unfold (leaves : Array Bytes) (start level : Nat) :
    spineLevels leaves start level
      = if start < leaves.size then
          buildLevels 0 (leaves.extract start (start + 4 ^ level)) (2 * level)
            :: spineLevels leaves (start + 4 ^ level) (level + 1)
        else [] := by
  rw [spineLevels, progressiveWindows]
  by_cases inside : start < leaves.size
  · rw [ite_eq_right (by simp; omega), ite_eq_left inside, List.map_cons, spineLevels,
      List.drop_drop]
    -- The first run, taken from the list, is the slice of the array.
    show buildLevels 0 _ _ :: _ = _
    congr 2
    apply Array.toList_inj.mp
    simp
  · rw [ite_eq_left (by simp; omega), ite_eq_right inside, List.map_nil]

/-- Induction along the spine trees: a property of the trees from a leaf, from those after it. -/
theorem spineLevels_induct (leaves : Array Bytes) {motive : Nat → Nat → Prop}
    (case1 : ∀ start level, start < leaves.size → motive (start + 4 ^ level) (level + 1) →
      motive start level)
    (case2 : ∀ start level, ¬start < leaves.size → motive start level) (start level : Nat) :
    motive start level := by
  by_cases inside : start < leaves.size
  · exact case1 start level inside (spineLevels_induct leaves case1 case2 _ _)
  · exact case2 start level inside
termination_by leaves.size - start
decreasing_by
  have : 0 < 4 ^ level := Nat.pos_of_neZero _
  omega

/--
The levels of the spine trees after one leaf is written, replaced or appended.

The position counts from the start of the first tree given.

Only the tree that holds the position changes, along one path.

A position just past the last tree opens a new tree that holds the one leaf.
-/
def spineWrite (level position : Nat) (node : Bytes) :
    List (List (Array Bytes)) → List (List (Array Bytes))
  -- No tree left: the leaf opens the tree of level `k`, as its first of `4^k` leaves.
  | [] => [buildLevels 0 #[node] (2 * level)]
  -- A position under `4^k` lies in the tree of level `k`; any other counts from the next tree.
  | levels :: rest =>
    if position < 4 ^ level then updateLevels 0 position node levels :: rest
    else levels :: spineWrite (level + 1) (position - 4 ^ level) node rest

/-- Writing into a progressive spine adds one tree iff the position passes all trees. -/
theorem length_spineWrite (level position : Nat) (node : Bytes)
    (trees : List (List (Array Bytes))) :
    -- The spine grows by one tree iff `4 ^ (level + trees.length) ≤ 3 * position + 4 ^ level`.
    (spineWrite level position node trees).length =
      if 4 ^ (level + trees.length) ≤ 3 * position + 4 ^ level then
        trees.length + 1
      else
        trees.length := by
  induction trees generalizing level position with
  | nil =>
    have hlen : (spineWrite level position node []).length = 1 := rfl
    rw [hlen]
    simp only [List.length_nil, Nat.add_zero]
    split <;> omega
  | cons levels rest ih =>
    by_cases here : position < 4 ^ level
    · have hlen : (spineWrite level position node (levels :: rest)).length = rest.length + 1 := by
        rw [spineWrite, ite_eq_left here]
        rfl
      have hpow : 4 ^ (level + 1) ≤ 4 ^ (level + (rest.length + 1)) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hstep : (4 : Nat) ^ (level + 1) = 4 * 4 ^ level := by
        rw [Nat.pow_succ]
        omega
      rw [hlen]
      simp only [List.length_cons]
      split <;> omega
    · have hlen : (spineWrite level position node (levels :: rest)).length =
          (spineWrite (level + 1) (position - 4 ^ level) node rest).length + 1 := by
        rw [spineWrite, ite_eq_right here]
        rfl
      have hstep : (4 : Nat) ^ (level + 1) = 4 * 4 ^ level := by
        rw [Nat.pow_succ]
        omega
      have hexp : level + 1 + rest.length = level + (rest.length + 1) := by omega
      have hrec := ih (level := level + 1) (position := position - 4 ^ level)
      rw [hexp] at hrec
      rw [hlen, hrec]
      simp only [List.length_cons]
      split <;> split <;> omega

/--
The root of a progressive spine from the levels of its trees, closed by a zero node.

It is the progressive spine over the top of each tree, the first one at the given level.
-/
def spineRoot (level : Nat) (trees : List (List (Array Bytes))) : Bytes :=
  -- EIP-7916: `H(a || b)`, `a` the root of the tree of level `k` and `b` the spine after it.
  --
  -- The root of that tree is the top of its levels, or `Z_{2k}` if it holds no leaf.
  --
  -- With no level left, the spine is the zero chunk.
  spine combine zeroChunk <| (trees.zipIdx level).map fun (levels, k) => topOfLevels (2 * k) levels

/-- The levels of the spine trees of a fork-chosen list: none before the switch. -/
def forkListSpine (switch fork : Fork) (leaves : Array Bytes) : List (List (Array Bytes)) :=
  -- From the switch, the spine trees from the first leaf at level 0; before it, none.
  if fork < switch then [] else spineLevels leaves 0 0

/-- An entry of a slice is the entry at the same offset from its start, inside the slice. -/
theorem getElem?_extract_of {xs : Array Bytes} {start stop : Nat} (index : Nat) :
    (xs.extract start stop)[index]?
      = if index < stop - start then xs[start + index]? else none := by
  rw [Array.getElem?_extract]
  by_cases inside : index < stop - start
  · rw [ite_eq_left inside]
    split
    · rfl
    · exact (Array.getElem?_eq_none (by omega)).symm
  · rw [ite_eq_right inside, ite_eq_right (by omega)]

/-- The spine trees from a leaf on read only the leaves from there on. -/
theorem spineLevels_congr {leaves other : Array Bytes} :
    ∀ {start : Nat} (level : Nat), (∀ index, start ≤ index → leaves[index]? = other[index]?) →
      spineLevels leaves start level = spineLevels other start level := by
  intro start level same
  induction start, level using spineLevels_induct leaves with
  | case1 start level inside ih =>
    -- The first leaf of the tree is present in both, so both have the tree.
    have there : start < other.size := by
      have here := same start (Nat.le_refl _)
      rw [Array.getElem?_eq_getElem inside] at here
      exact (Array.getElem?_eq_some_iff.mp here.symm).1
    have slice :
        leaves.extract start (start + 4 ^ level) = other.extract start (start + 4 ^ level) := by
      apply Array.ext_getElem?
      intro index
      rw [getElem?_extract_of, getElem?_extract_of, same (start + index) (Nat.le_add_right _ _)]
    rw [spineLevels_unfold leaves, spineLevels_unfold other, ite_eq_left inside, ite_eq_left there,
      slice, ih fun index past => same index (Nat.le_trans (Nat.le_add_right _ _) past)]
  | case2 start level outside =>
    have gone : ¬start < other.size := by
      intro there
      have here := same start (Nat.le_refl _)
      rw [Array.getElem?_eq_none (Nat.not_lt.mp outside), Array.getElem?_eq_getElem there] at here
      cases here
    rw [spineLevels_unfold leaves, spineLevels_unfold other, ite_eq_right outside,
      ite_eq_right gone]

/-- Writing a leaf inside a slice, or just past the leaves, writes the slice at its offset. -/
theorem extract_writeEntry {leaves : Array Bytes} {start stop position : Nat} (node : Bytes)
    (after : start ≤ position) (to : position < stop) (within : position ≤ leaves.size) :
    (writeEntry leaves position node).extract start stop
      = writeEntry (leaves.extract start stop) (position - start) node := by
  have room : position - start ≤ (leaves.extract start stop).size := by
    rw [Array.size_extract]
    omega
  apply Array.ext_getElem?
  intro index
  rw [getElem?_writeEntry room, getElem?_extract_of, getElem?_extract_of,
    getElem?_writeEntry within]
  by_cases same : position - start = index
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left same]
  · rw [ite_eq_right same]
    split
    · rw [ite_eq_right (by omega)]
    · rfl

/--
Writing the spine trees at a leaf gives the spine trees over the written leaves.

The leaf lies inside the leaves or just past them, and not before the first tree given.
-/
theorem spineWrite_spineLevels (leaves : Array Bytes) (node : Bytes) :
    ∀ {start : Nat} (level : Nat) {position : Nat}, start ≤ position → position ≤ leaves.size →
      spineWrite level (position - start) node (spineLevels leaves start level)
        = spineLevels (writeEntry leaves position node) start level := by
  intro start level position after within
  have written : ∀ index, (writeEntry leaves position node)[index]?
      = if position = index then some node else leaves[index]? := getElem?_writeEntry within node
  induction start, level using spineLevels_induct leaves with
  | case1 start level inside ih =>
    have grown : start < (writeEntry leaves position node).size := by
      unfold writeEntry
      split <;> simp <;> omega
    rw [spineLevels_unfold leaves, ite_eq_left inside, spineLevels_unfold (writeEntry _ _ _),
      ite_eq_left grown, spineWrite]
    by_cases here : position - start < 4 ^ level
    · -- The tree that holds the leaf takes the write, and the trees after it read none of it.
      rw [ite_eq_left here, extract_writeEntry node after (by omega) within,
        updateLevels_buildLevels _ 0 _ (by simp; omega)]
      congr 1
      apply spineLevels_congr
      intro index past
      rw [written, ite_eq_right (by omega)]
    · -- The leaf lies in a later tree, so this one reads none of it.
      rw [ite_eq_right here, show position - start - 4 ^ level = position - (start + 4 ^ level)
        by omega, ih (by omega)]
      congr 2
      apply Array.ext_getElem?
      intro index
      rw [getElem?_extract_of, getElem?_extract_of]
      split
      · rw [written, ite_eq_right (by omega)]
      · rfl
  | case2 start level outside =>
    -- The leaf is the first past the leaves, and it opens a tree of its own.
    have first : position = start := by omega
    subst first
    have last : position = leaves.size := by omega
    have pushed : writeEntry leaves position node = leaves.push node := by
      simp [writeEntry, last]
    have wide : 0 < 4 ^ level := Nat.pos_of_neZero _
    have slice : (leaves.push node).extract position (position + 4 ^ level) = #[node] := by
      apply Array.ext_getElem?
      intro index
      rw [getElem?_extract_of, Nat.add_sub_cancel_left]
      rcases Nat.eq_zero_or_pos index with zero | positive
      · subst zero
        simp [last, wide]
      · rw [Array.getElem?_eq_none (show (leaves.push node).size ≤ position + index by
            simp; omega),
          Array.getElem?_eq_none (show (#[node] : Array Bytes).size ≤ index by simp; omega)]
        split <;> rfl
    rw [spineLevels_unfold leaves, ite_eq_right outside, Nat.sub_self, spineWrite, pushed,
      spineLevels_unfold (leaves.push node), ite_eq_left (by simp; omega), slice,
      spineLevels_unfold (leaves.push node), ite_eq_right (by simp; omega)]

/-- A list with a limit before the switch fork and a progressive list from it on, with its tree. -/
structure RootedForkList (switch fork : Fork) (α : Type) [SszType α] (limit : Nat)
    (progressive : Option Nat) where
  /-- The elements, in order. -/
  data : Array α
  /-- The count stays within the limit at the fork, if there is one. -/
  bound : withinBound (forkLimit switch fork limit progressive) data.size
  /-- Before the switch, the levels of the tree, from the leaves up to the top node. -/
  levels : Deferred (List (Array Bytes))
  /-- The levels are those of the tree over the leaves of the elements. -/
  built : levels.get = forkListLevels switch fork (sequenceLeaves data)
  /-- From the switch on, the levels of each tree on the spine, in spine order. -/
  spine : Deferred (List (List (Array Bytes)))
  /-- The spine trees are those over the leaves of the elements. -/
  spineBuilt : spine.get = forkListSpine switch fork (sequenceLeaves data)

namespace RootedForkList

variable {switch fork : Fork} {α : Type} [SszType α] {limit : Nat} {progressive : Option Nat}

/-- Before the switch, a rooted list stays within its limit. -/
theorem size_le (l : RootedForkList switch fork α limit progressive) (before : fork < switch) :
    l.data.size ≤ limit :=
  le_of_forkLimit l.bound before

/-- A list with the levels of its trees, built from the leaves up on their first read. -/
def ofData (data : Array α)
    (bound : withinBound (forkLimit switch fork limit progressive) data.size) :
    RootedForkList switch fork α limit progressive :=
  -- Only one of the two holds trees, so only that one is built.
  { data
    bound
    levels :=
      if fork < switch then .later fun _ => forkListLevels switch fork (sequenceLeaves data)
      else .now []
    built := by split <;> simp_all [forkListLevels]
    spine :=
      if fork < switch then .now []
      else .later fun _ => forkListSpine switch fork (sequenceLeaves data)
    spineBuilt := by split <;> simp_all [forkListSpine] }

/-- The fork-chosen list with the same elements, without its tree. -/
def toForkList (l : RootedForkList switch fork α limit progressive) :
    ForkList switch fork α limit progressive :=
  ⟨l.data, l.bound⟩

/-- A fork-chosen list with the levels of its trees. -/
def ofForkList (l : ForkList switch fork α limit progressive) :
    RootedForkList switch fork α limit progressive :=
  ofData l.data l.bound

/-- The list with the element at an index replaced, its tree rehashed along one path. -/
def set (l : RootedForkList switch fork α limit progressive) (index : Nat) (a : α)
    (inside : index < l.data.size := by get_elem_tactic) :
    RootedForkList switch fork α limit progressive :=
  -- Read the trees before the write, so that the write finds the elements unshared.
  let levels := l.levels.get
  let spine := l.spine.get
  let data := l.data.set index a inside
  -- The leaf that holds the element changes, then its path to the top, one parent per level.
  --
  -- A list of basic elements packs them into shared leaves, several to a leaf.
  let node := leafNode data index a
  -- Only one of the two holds trees: the levels before the switch, the spine from it on.
  let before := fork < switch
  have leaves : sequenceLeaves data
      = writeEntry (sequenceLeaves l.data) (leafIndex α index) node := by
    apply sequenceLeaves_write (by simp [data, inside]) (.inl (by simp [data]))
    intro other differ
    simp [data, Ne.symm differ]
  { data
    bound := by simpa [data] using l.bound
    levels := .now (if before then updateLevels 0 (leafIndex α index) node levels else levels)
    built := by
      simp only [levels, before, Deferred.get_now]
      rw [l.built, forkListLevels, forkListLevels]
      split
      · rw [size_sequenceLeaves, size_sequenceLeaves, Array.size_set,
          updateLevels_buildLevels _ 0 _ (leafIndex_le (by omega)), leaves]
      · rfl
    spine := .now (if before then spine else spineWrite 0 (leafIndex α index) node spine)
    spineBuilt := by
      simp only [spine, before, Deferred.get_now]
      rw [l.spineBuilt, forkListSpine, forkListSpine]
      split
      · rfl
      · rw [leaves, ← spineWrite_spineLevels _ _ 0 (Nat.zero_le _) (leafIndex_le (by omega)),
          Nat.sub_zero] }

/--
The list with one more element at its end, its tree rehashed along one path.

Before the switch, a new leaf that the tree cannot hold first grows the tree by one level.

From the switch on, a leaf past the last spine tree opens a new tree.
-/
def push (l : RootedForkList switch fork α limit progressive) (a : α)
    (room : withinBound (forkLimit switch fork limit progressive) (l.data.size + 1)) :
    RootedForkList switch fork α limit progressive :=
  let size := l.data.size
  let depth := depthFor (leafCount α size)
  -- Every read of the old list comes first, so that the append finds the elements unshared.
  let levels := l.levels.get
  let spine := l.spine.get
  let data := l.data.push a
  -- The new element sits in a new leaf, or in the last packed chunk, which changes.
  let node := leafNode data size a
  -- Only one of the two holds trees: the levels before the switch, the spine from it on.
  let before := fork < switch
  have leaves : sequenceLeaves data
      = writeEntry (sequenceLeaves l.data) (leafIndex α size) node := by
    apply sequenceLeaves_write (by simp [data]) (.inr ⟨by simp [data], rfl⟩)
    intro other differ
    simp only [data, Array.getElem?_push, ite_eq_right differ]
  { data
    bound := by simpa [data] using room
    -- Before the switch, the tree first grows to the depth of the new leaf count, by zero subtrees.
    levels :=
      .now (if before then updateLevels 0 (leafIndex α size) node
        (raiseLevels depth levels (depthFor (leafCount α (size + 1)) - depth))
      else levels)
    built := by
      have grows := depthFor_le_depthFor (leafCount_le_succ α l.data.size)
      simp only [levels, depth, size, before, Deferred.get_now]
      rw [l.built, forkListLevels, forkListLevels]
      split
      · rw [size_sequenceLeaves, size_sequenceLeaves, Array.size_push,
          raiseLevels_buildLevels_leaves, Nat.add_sub_cancel' grows,
          updateLevels_buildLevels _ 0 _ (leafIndex_le (Nat.le_refl _)), leaves]
      · rfl
    spine := .now (if before then spine else spineWrite 0 (leafIndex α size) node spine)
    spineBuilt := by
      simp only [spine, before, Deferred.get_now]
      rw [l.spineBuilt, forkListSpine, forkListSpine]
      split
      · rfl
      · rw [leaves,
          ← spineWrite_spineLevels _ _ 0 (Nat.zero_le _) (leafIndex_le (Nat.le_refl _)),
          Nat.sub_zero] }

/-- Two rooted lists with the same elements are the same, since the elements fix the trees. -/
theorem ext {l m : RootedForkList switch fork α limit progressive} (same : l.data = m.data) :
    l = m := by
  cases l with
  | mk data bound levels built spine spineBuilt =>
    cases m with
    | mk _ _ levels' built' spine' spineBuilt' =>
      subst same
      cases Deferred.ext (built.trans built'.symm)
      cases Deferred.ext (spineBuilt.trans spineBuilt'.symm)
      rfl

instance [DecidableEq α] : DecidableEq (RootedForkList switch fork α limit progressive) :=
  fun l m =>
    if same : l.data = m.data then isTrue (ext same)
    else isFalse fun equal => same (equal ▸ rfl)

end RootedForkList

open RootedForkList

/--
The fork-chosen list, which reads its root from the top of its levels before the switch.

The top is first raised to the depth that the limit sets.

From the switch on, it folds the tops of the spine trees.

Either way, the length is mixed in last.
-/
instance {switch fork : Fork} {α : Type} [SszType α] [SszType.CountsBounded α] {limit : Nat}
    {progressive : Option Nat} :
    SszType (RootedForkList switch fork α limit progressive) where
  desc := desc (ForkList switch fork α limit progressive)
  toValue l := toValue l.toForkList
  -- A decoded list builds its trees on the first read of the root or the first write.
  ofValue value := ofForkList <$> ofValue value
  -- A lawful element type that bounds its counts gives every element a root.
  --
  -- So for a lawful element type, no leaf falls back to the zero node.
  root l := do
    -- List[type, N]: `H(r || len)`, `r` the root of the leaves at the depth of the capacity.
    --
    -- The kept levels reach depth `d(n)` over `n` leaves, so the top is raised to the full depth.
    --
    -- The raise pairs the top with zero subtrees.
    if fork < switch then
      let depth := depthFor (leafCount α l.data.size)
      let full := depthFor (leafCapacity α limit)
      return mixIn (topOfLevels full (raiseLevels depth l.levels.get (full - depth)))
        (← lengthWord l.data.size)
    -- EIP-7916, Merkleization: `H(r || len)`, `r` the progressive root of the leaves.
    else return mixIn (spineRoot 0 l.spine.get) (← lengthWord l.data.size)
  encode l := encode l.toForkList

end EthLib.Serialization.Ssz
