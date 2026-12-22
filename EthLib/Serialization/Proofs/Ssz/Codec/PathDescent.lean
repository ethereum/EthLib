module

public import EthLib.Serialization.Proofs.Ssz.Codec.NestedProof
public import EthLib.Serialization.Proofs.Ssz.Type.PathLaws
public import EthLib.Serialization.Proofs.Ssz.Codec.LayoutProofTree

/-! A path spliced below a composite leaf reads the same node inside that value. -/

@[expose] public section

namespace EthLib.Serialization.Ssz

/-- Dropping the appended turns recovers the outer generalized index. -/
theorem gindexSplice_prefix (outer inner : Nat) (named : 1 ≤ inner) :
    (outer * 2 ^ Nat.log2 inner + (inner - 2 ^ Nat.log2 inner)) >>> Nat.log2 inner = outer := by
  -- The removed inner leading bit leaves a remainder strictly smaller than its binary width.
  obtain ⟨lower, upper⟩ := gindexDepth_bounds named
  -- The appended suffix cannot carry into the outer path because its width excludes the removed leading bit.
  have remainder : inner - 2 ^ Nat.log2 inner < 2 ^ Nat.log2 inner := by
    rw [Nat.pow_succ] at upper
    omega
  rw [Nat.shiftRight_eq_div_pow, Nat.add_div (Nat.two_pow_pos _)]
  simp [Nat.div_eq_of_lt remainder, Nat.mod_eq_of_lt remainder, remainder, Nat.two_pow_pos]

/-- Splicing a path beneath a filled bounded leaf agrees with reading that nested value directly. -/
theorem boundedNode_splice
    -- The layout of the enclosing value, the walk budget and the slots of its leaves are any.
    (layout : MerkleLayout) (budget : Nat) (slots : List (Option (Desc × Value)))
    -- The leaves of the layout are nested values, one slot per leaf.
    (nested : layout.leaves = .nested slots)
    -- `child` and `value` are the type and value held by the selected slot.
    (child : Desc) (value : Value)
    -- The budget covers the nesting of that type.
    (enough : child.nesting ≤ budget)
    -- The outer and inner indices, and the first leaf and capacity of the tree, are any.
    (outer inner start capacity : Nat)
    -- The inner index is at least 1.
    (named : 1 ≤ inner)
    -- The slot that the last turns of `outer` select, counted from `start`, holds that value.
    (selected : slots[start + gindexBelow outer (depthFor capacity)]? = some (some (child, value))) :
    -- Walking the spliced index through both depths reads node `inner` of the nested value.
    boundedNode budget layout
      (outer * 2 ^ Nat.log2 inner + (inner - 2 ^ Nat.log2 inner))
      (depthFor capacity + Nat.log2 inner) start capacity = nodeRoot child value inner := by
  -- The outer leaf consumes its bounded height, leaving precisely the appended inner path.
  have remaining : depthFor capacity + Nat.log2 inner - depthFor capacity = Nat.log2 inner := by omega
  rw [boundedNode_nested_at layout budget slots nested child value enough _ _ start capacity
    (by omega) (by simpa only [remaining, gindexSplice_prefix outer inner named] using selected)]
  rw [remaining, gindexRebase_splice outer inner named]

/-- A successful generalized-index splice has the same nested-value reading. -/
theorem boundedNode_concat
    -- The layout of the enclosing value, the walk budget and the slots of its leaves are any.
    (layout : MerkleLayout) (budget : Nat) (slots : List (Option (Desc × Value)))
    -- The leaves of the layout are nested values, one slot per leaf.
    (nested : layout.leaves = .nested slots)
    -- `child` and `value` are the type and value held by the selected slot.
    (child : Desc) (value : Value)
    -- The budget covers the nesting of that type.
    (enough : child.nesting ≤ budget)
    -- The outer, inner and joined indices, and the first leaf and capacity of the tree, are any.
    (outer inner index start capacity : Nat)
    -- The outer index is at least 1.
    (outerNamed : 1 ≤ outer)
    -- The inner index is at least 1.
    (innerNamed : 1 ≤ inner)
    -- Concatenating `outer` and `inner` succeeds with `index`.
    (joined : gindexConcat outer inner = .ok index)
    -- The slot that the last turns of `outer` select, counted from `start`, holds that value.
    (selected : slots[start + gindexBelow outer (depthFor capacity)]? = some (some (child, value))) :
    -- Walking `index` through both depths reads node `inner` of the nested value.
    boundedNode budget layout index (depthFor capacity + Nat.log2 inner) start capacity =
      nodeRoot child value inner := by
  -- The executable concatenation is the same leading-bit splice used by the leaf-descent law.
  rw [gindexConcat_eq outerNamed innerNamed] at joined
  cases joined
  exact boundedNode_splice layout budget slots nested child value enough outer inner start capacity
    innerNamed selected

/-- Appending low turns leaves every earlier turn of the path unchanged. -/
theorem gindexBit_append (outer combined extra position : Nat)
    (shifted : combined >>> extra = outer) :
    gindexBit combined (position + extra) = gindexBit outer position := by
  -- Shifting away the appended suffix exposes the original bit positions.
  rw [← shifted]
  simp [gindexBit, Nat.testBit_shiftRight, Nat.add_comm]

/-- Appended turns stay inside the same progressive level after its left turn has been taken. -/
theorem spineWalk_append_left (count outer combined extra : Nat)
    -- The combined index is the outer index followed by `extra` more turns.
    (shifted : combined >>> extra = outer) :
    -- Take a walk of the outer index that stops after a left turn.
    ∀ depth start capacity stop,
      spineWalk count outer depth start capacity = .ok stop → stop.turnedLeft = true →
      -- The walk of the combined index stops after the same left turn, with `extra` more turns.
      spineWalk count combined (depth + extra) start capacity =
        .ok { depth := stop.depth + extra
              leavesFrom := stop.leavesFrom
              capacity := stop.capacity
              turnedLeft := true } := by
  -- Right turns follow the unchanged spine prefix until the same left turn enters a level.
  intro depth
  induction depth with
  | zero =>
    intro start capacity stop walked left
    simp [spineWalk] at walked
    simp [← walked] at left
  | succ depth ih =>
    intro start capacity stop walked left
    have bit := gindexBit_append outer combined extra depth shifted
    -- Appending low turns extends the remaining depth without changing the next spine decision.
    have extended : depth + 1 + extra = depth + extra + 1 := by omega
    rw [extended, spineWalk]
    simp only [spineWalk] at walked
    by_cases empty : start ≥ count
    · simp [empty, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at walked
    · simp only [ite_eq_right empty] at walked ⊢
      rw [bit]
      -- The preserved turn either exits at the same bounded segment or continues along the same spine prefix.
      cases turn : gindexBit outer depth with
      | false =>
        simp [turn, Pure.pure, Except.pure] at walked
        simp [← walked, Pure.pure, Except.pure]
      | true =>
        simp only [turn, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at walked ⊢
        exact ih _ _ _ walked left

/-- A suffix appended beneath a progressive composite leaf reads that nested value directly. -/
theorem progressiveNode_splice
    -- The layout of the enclosing value, the walk budget and the slots of its leaves are any.
    (layout : MerkleLayout) (budget : Nat) (slots : List (Option (Desc × Value)))
    -- The leaves of the layout are nested values, one slot per leaf.
    (nested : layout.leaves = .nested slots)
    -- `child` and `value` are the type and value held by the selected slot.
    (child : Desc) (value : Value)
    -- The budget covers the nesting of that type.
    (enough : child.nesting ≤ budget)
    -- The indices, the turns of `outer` left, and the level's first leaf and capacity are any.
    (outer inner depth start capacity : Nat)
    -- The inner index is at least 1.
    (named : 1 ≤ inner)
    -- `stop` is the point where the spine walk stops.
    (stop : SpineStop)
    -- The spine walk of `outer` from that level succeeds and stops at `stop`.
    (walked : spineWalk layout.leaves.count outer depth start capacity = .ok stop)
    -- The walk turned off the spine into a bounded level.
    (left : stop.turnedLeft = true)
    -- The turns left at the stop equal the depth of the tree of that level.
    (atLeaf : stop.depth = depthFor stop.capacity)
    -- The slot that the last turns of `outer` select in that level holds that value.
    (selected : slots[stop.leavesFrom + gindexBelow outer (depthFor stop.capacity)]? =
      some (some (child, value))) :
    -- Walking the spliced index, with the inner depth added, reads node `inner` of that value.
    progressiveNode budget layout
      (outer * 2 ^ Nat.log2 inner + (inner - 2 ^ Nat.log2 inner))
      (depth + Nat.log2 inner) start capacity = nodeRoot child value inner := by
  -- The spine keeps the outer prefix, then the bounded level consumes only its own height.
  -- Appending low turns extends the remaining depth without changing the next spine decision.
  have extended := spineWalk_append_left layout.leaves.count outer
    (outer * 2 ^ Nat.log2 inner + (inner - 2 ^ Nat.log2 inner)) (Nat.log2 inner)
    (gindexSplice_prefix outer inner named) depth start capacity stop walked left
  simp only [progressiveNode, extended, Bind.bind, Except.bind, ↓reduceIte, atLeaf]
  exact boundedNode_splice layout budget slots nested child value enough outer inner
    stop.leavesFrom stop.capacity named selected

/-- A non-root path entering the contents uses the canonical bounded or progressive walker. -/
theorem nodeRoot_left_contents
    -- `shape` and `value` are a type and a value, and `layout` is a layout.
    (shape : Desc) (value : Value) (layout : MerkleLayout)
    -- The value lays out as `layout`.
    (laid : merkleLayout shape value = .ok layout)
    -- `index` is the generalized index read.
    (index : Nat)
    -- The index is at least 2, so it is not the root.
    (named : 2 ≤ index)
    -- When the layout mixes in a word, the first turn of `index` is to the left.
    (left : ∀ word, layout.mixin = some word →
      gindexBit index (Nat.log2 index - 1) = false) :
    -- The node at `index` is the walk of the contents below any mixing turn.
    nodeRoot shape value index =
      -- The turns of the walk leave out the mixing turn, if the layout has one.
      (let turns := if layout.mixin.isSome then Nat.log2 index - 1 else Nat.log2 index
       match layout.limit with
       -- A bounded layout walks its tree from leaf 0.
       | some capacity => boundedNode (shape.nesting - 1) layout index turns 0 capacity
       -- A progressive layout walks its spine from leaf 0, with a first level of 1 leaf.
       | none => progressiveNode (shape.nesting - 1) layout index turns 0 1) := by
  -- A left mixing turn, when present, leaves the rest of the path inside the contents tree.
  have positive : 0 < shape.nesting := shape.nesting_pos
  have depthPositive : Nat.log2 index ≠ 0 := by
    have := gindexDepthOf_parent named; simp only [gindexDepthOf] at this; omega
  rw [← nodeRootAt_eq_nodeRoot shape value index shape.nesting (Nat.le_refl _)]
  cases depth : shape.nesting with
  | zero => omega
  | succ budget =>
    simp only [Nat.add_sub_cancel]
    simp only [nodeRootAt, layoutNodeRoot, show ¬index < 1 by omega, ↓reduceIte, beq_iff_eq,
      show index ≠ 1 by omega, bind,
      Except.bind, laid, gindexLength, gindexDepth, depthPositive, bne_iff_ne, ne_eq, ite_not]
    cases mixed : layout.mixin with
    | none => simp; cases layout.limit <;> rfl
    | some word => simp [left word mixed]; cases layout.limit <;> rfl

private theorem nodeRoot_bounded_unmixed (shape : Desc) (value : Value) (layout : MerkleLayout)
    (laid : merkleLayout shape value = .ok layout) (chunks : Array Bytes)
    (materialized : layoutChunksAt (shape.nesting - 1) layout = .ok chunks)
    (capacity : Nat) (bounded : layout.limit = some capacity) (unmixed : layout.mixin = none)
    (fits : chunks.size ≤ capacity) (index : Nat) (named : 1 ≤ index) :
    nodeRoot shape value index =
      boundedNode (shape.nesting - 1) layout index (Nat.log2 index) 0 capacity := by
  -- The root uses the full materialized tree, and every lower node uses the same bounded walk.
  by_cases atRoot : index = 1
  · subst index
    rw [nodeRoot_root, hashTreeRoot_bounded_layout laid materialized bounded fits, unmixed]
    have read := boundedNode_window
      (layoutChunksAt_window (shape.nesting - 1) layout chunks materialized) 1 0 0 capacity (by omega)
    simpa [boundedTreeNode, gindexBelow, show Nat.log2 1 = 0 from rfl] using read.symm
  · rw [nodeRoot_left_contents shape value layout laid index (by omega)
      (by intro word same; rw [unmixed] at same; cases same)]
    simp [bounded, unmixed]

/-- Concatenating a path beneath an unmixed bounded composite leaf reads the nested value. -/
theorem nodeRoot_bounded_splice
    -- `shape` and `value` are a type and a value, and `layout` is a layout.
    (shape : Desc) (value : Value) (layout : MerkleLayout)
    -- The value lays out as `layout`.
    (laid : merkleLayout shape value = .ok layout)
    -- `chunks` is an array of chunks.
    (chunks : Array Bytes)
    -- The leaves of the layout materialize as `chunks`.
    (materialized : layoutChunksAt (shape.nesting - 1) layout = .ok chunks)
    -- `capacity` is the capacity of the tree.
    (capacity : Nat)
    -- The layout is a bounded tree of capacity `capacity`.
    (bounded : layout.limit = some capacity)
    -- The layout mixes in no word.
    (unmixed : layout.mixin = none)
    -- There are at most `capacity` chunks.
    (fits : chunks.size ≤ capacity)
    -- `slots` holds the slots of the leaves.
    (slots : List (Option (Desc × Value)))
    -- The leaves of the layout are nested values, one slot per leaf.
    (nested : layout.leaves = .nested slots)
    -- The selected slot's type and value, and the outer, inner and joined indices, are any.
    (child : Desc) (innerValue : Value) (outer inner index : Nat)
    -- The outer index is at least 1.
    (outerNamed : 1 ≤ outer)
    -- The inner index is at least 1.
    (innerNamed : 1 ≤ inner)
    -- Concatenating `outer` and `inner` succeeds with `index`.
    (joined : gindexConcat outer inner = .ok index)
    -- The depth of `outer` is the depth of the tree for `capacity`.
    (leafDepth : Nat.log2 outer = depthFor capacity)
    -- The slot that the last turns of `outer` select holds that type and value.
    (selected : slots[gindexBelow outer (depthFor capacity)]? = some (some (child, innerValue))) :
    -- The node at `index` is node `inner` of the nested value.
    nodeRoot shape value index = nodeRoot child innerValue inner := by
  -- The full path has the bounded leaf depth followed by the inner suffix depth.
  -- The selected child is strictly shallower than its enclosing declaration, so the remaining budget covers it.
  have smaller := merkleLayout_child_nesting shape value layout laid slots nested child innerValue
    (List.mem_of_getElem? selected)
  have enough : child.nesting ≤ shape.nesting - 1 := by omega
  rw [nodeRoot_bounded_unmixed shape value layout laid chunks materialized capacity bounded unmixed
    fits index (gindexConcat_positive joined), gindexConcat_depth joined, leafDepth]
  exact boundedNode_concat layout (shape.nesting - 1) slots nested child innerValue enough
    outer inner index 0 capacity outerNamed innerNamed joined (by simpa using selected)

private theorem concat_left_turn (outer inner index : Nat) (named : 2 ≤ outer)
    (joined : gindexConcat outer inner = .ok index)
    (left : gindexBit outer (Nat.log2 outer - 1) = false) :
    2 ≤ index ∧ gindexBit index (Nat.log2 index - 1) = false ∧
      Nat.log2 index - 1 = (Nat.log2 outer - 1) + Nat.log2 inner := by
  -- Appending turns preserves the leading left choice and adds only lower path depth.
  obtain ⟨_, innerNamed, value⟩ := gindexConcat_facts joined
  -- Removing the appended suffix recovers the original outer address.
  have shifted : index >>> Nat.log2 inner = outer := by
    rw [value]; exact gindexSplice_prefix outer inner innerNamed
  have outerDepth : 0 < Nat.log2 outer := by
    have := gindexDepthOf_parent named; simp only [gindexDepthOf] at this; omega
  have depth := gindexConcat_depth joined
  have remaining : Nat.log2 index - 1 = (Nat.log2 outer - 1) + Nat.log2 inner := by omega
  refine ⟨?_, ?_, remaining⟩
  · have := shifted ▸ Nat.shiftRight_le index (Nat.log2 inner); omega
  · rw [remaining, gindexBit_append outer index (Nat.log2 inner) (Nat.log2 outer - 1) shifted, left]

/-- Concatenating a path beneath mixed bounded contents reads the selected nested value. -/
theorem nodeRoot_mixed_bounded_splice
    -- `shape` and `value` are a type and a value, and `layout` is a layout.
    (shape : Desc) (value : Value) (layout : MerkleLayout)
    -- The value lays out as `layout`.
    (laid : merkleLayout shape value = .ok layout)
    -- `capacity` is the capacity of the tree.
    (capacity : Nat)
    -- The layout is a bounded tree of capacity `capacity`.
    (bounded : layout.limit = some capacity)
    -- `word` is the mixed-in word.
    (word : Bytes)
    -- The layout mixes in the word `word`.
    (mixed : layout.mixin = some word)
    -- `slots` holds the slots of the leaves.
    (slots : List (Option (Desc × Value)))
    -- The leaves of the layout are nested values, one slot per leaf.
    (nested : layout.leaves = .nested slots)
    -- The selected slot's type and value, and the outer, inner and joined indices, are any.
    (child : Desc) (innerValue : Value) (outer inner index : Nat)
    -- The outer index is at least 2, so it is not the root.
    (outerNamed : 2 ≤ outer)
    -- The inner index is at least 1.
    (innerNamed : 1 ≤ inner)
    -- Concatenating `outer` and `inner` succeeds with `index`.
    (joined : gindexConcat outer inner = .ok index)
    -- The first turn of `outer` is to the left, into the contents.
    (left : gindexBit outer (Nat.log2 outer - 1) = false)
    -- Below that first turn, the depth of `outer` is the depth of the tree for `capacity`.
    (leafDepth : Nat.log2 outer - 1 = depthFor capacity)
    -- The slot that the last turns of `outer` select holds that type and value.
    (selected : slots[gindexBelow outer (depthFor capacity)]? = some (some (child, innerValue))) :
    -- The node at `index` is node `inner` of the nested value.
    nodeRoot shape value index = nodeRoot child innerValue inner := by
  -- The mixing turn is retained, followed by the same bounded leaf and appended nested path.
  obtain ⟨indexNamed, indexLeft, depth⟩ := concat_left_turn outer inner index outerNamed joined left
  -- The selected child is strictly shallower than its enclosing declaration, so the remaining budget covers it.
  have smaller := merkleLayout_child_nesting shape value layout laid slots nested child innerValue
    (List.mem_of_getElem? selected)
  rw [nodeRoot_left_contents shape value layout laid index indexNamed (by intro _ _; exact indexLeft)]
  simp only [mixed, Option.isSome_some, ↓reduceIte, bounded, depth, leafDepth]
  exact boundedNode_concat layout (shape.nesting - 1) slots nested child innerValue (by omega)
    outer inner index 0 capacity (by omega) innerNamed joined (by simpa using selected)

/-- A path appended beneath a progressive leaf reads the nested value across the same spine prefix. -/
theorem nodeRoot_progressive_splice
    -- `shape` and `value` are a type and a value, and `layout` is a layout.
    (shape : Desc) (value : Value) (layout : MerkleLayout)
    -- The value lays out as `layout`.
    (laid : merkleLayout shape value = .ok layout)
    -- The layout is a progressive spine, with no capacity.
    (progressive : layout.limit = none)
    -- `slots` holds the slots of the leaves.
    (slots : List (Option (Desc × Value)))
    -- The leaves of the layout are nested values, one slot per leaf.
    (nested : layout.leaves = .nested slots)
    -- The selected slot's type and value, and the outer, inner and joined indices, are any.
    (child : Desc) (innerValue : Value) (outer inner index : Nat)
    -- The outer index is at least 2, so it is not the root.
    (outerNamed : 2 ≤ outer)
    -- The inner index is at least 1.
    (innerNamed : 1 ≤ inner)
    -- Concatenating `outer` and `inner` succeeds with `index`.
    (joined : gindexConcat outer inner = .ok index)
    -- When the layout mixes in a word, the first turn of `outer` is to the left.
    (left : ∀ word, layout.mixin = some word → gindexBit outer (Nat.log2 outer - 1) = false)
    -- `stop` is the point where the spine walk stops.
    (stop : SpineStop)
    -- The spine walk of `outer` from the first level, below any mixing turn, stops at `stop`.
    (walked : spineWalk layout.leaves.count outer
      (if layout.mixin.isSome then Nat.log2 outer - 1 else Nat.log2 outer) 0 1 = .ok stop)
    -- The walk turned off the spine into a bounded level.
    (turned : stop.turnedLeft = true)
    -- The turns left at the stop equal the depth of the tree of that level.
    (atLeaf : stop.depth = depthFor stop.capacity)
    -- The slot that the last turns of `outer` select in that level holds that type and value.
    (selected : slots[stop.leavesFrom + gindexBelow outer (depthFor stop.capacity)]? =
      some (some (child, innerValue))) :
    -- The node at `index` is node `inner` of the nested value.
    nodeRoot shape value index = nodeRoot child innerValue inner := by
  -- The spine stop identifies the containing level before any appended turns are consumed.
  obtain ⟨_, _, combined⟩ := gindexConcat_facts joined
  -- The selected child is strictly shallower than its enclosing declaration, so the remaining budget covers it.
  have smaller := merkleLayout_child_nesting shape value layout laid slots nested child innerValue
    (List.mem_of_getElem? selected)
  have enough : child.nesting ≤ shape.nesting - 1 := by omega
  -- Removing the appended suffix recovers the original outer address.
  have shifted : index >>> Nat.log2 inner = outer := by
    rw [combined]; exact gindexSplice_prefix outer inner innerNamed
  have indexNamed : 2 ≤ index := by
    have := shifted ▸ Nat.shiftRight_le index (Nat.log2 inner); omega
  -- Appending a child path preserves the initial left turn past a mixing word.
  have indexLeft : ∀ word, layout.mixin = some word → gindexBit index (Nat.log2 index - 1) = false :=
    fun word mixed => (concat_left_turn outer inner index outerNamed joined (left word mixed)).2.1
  rw [nodeRoot_left_contents shape value layout laid index indexNamed indexLeft]
  have descend := progressiveNode_splice layout (shape.nesting - 1) slots nested child innerValue
    enough outer inner _ 0 1 innerNamed stop walked turned atLeaf selected
  cases mixed : layout.mixin with
  | none =>
    simpa only [progressive, mixed, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      gindexConcat_depth joined, ← combined] using descend
  | some word =>
    have depth := (concat_left_turn outer inner index outerNamed joined (left word mixed)).2.2
    simpa only [progressive, mixed, Option.isSome_some, ↓reduceIte, depth, ← combined] using descend

end EthLib.Serialization.Ssz
