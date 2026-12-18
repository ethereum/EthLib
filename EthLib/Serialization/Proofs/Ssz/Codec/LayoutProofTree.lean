module

public import EthLib.Serialization.Proofs.Ssz.Codec.ProgressiveProofTree
public import EthLib.Serialization.Proofs.Ssz.Codec.ProofBudget

/-! A value's materialized leaves determine its top-level proof tree, including nested field roots. -/

@[expose] public section

namespace EthLib.Serialization.Ssz

/-- A bounded layout hashes its materialized leaves, then its optional mixing word. -/
theorem hashTreeRoot_bounded_layout {shape : Desc} {value : Value} {layout : MerkleLayout}
    {chunks : Array Bytes} {capacity : Nat}
    -- The value has the Merkle layout `layout`.
    (laid : merkleLayout shape value = .ok layout)
    -- With a budget one less than the nesting of the type, the leaves of the layout are `chunks`.
    (materialized : layoutChunksAt (shape.nesting - 1) layout = .ok chunks)
    -- The layout is a bounded tree of `capacity` leaves.
    (bounded : layout.limit = some capacity)
    -- There are at most `capacity` leaves.
    (fits : chunks.size ≤ capacity) :
    -- The root of the value is the node below, which depends on whether the layout mixes in a word.
    hashTreeRoot shape value = .ok (match layout.mixin with
      -- With no word, the root is that of the tree of the leaves, of the height for `capacity`.
      | none => subtreeAt chunks (depthFor capacity) 0
      -- With a word, the root combines the root of that tree with the word.
      | some word => combine (subtreeAt chunks (depthFor capacity) 0) word) := by
  -- The type's positive nesting depth leaves one budget unit for its own layout.
  have positive := shape.nesting_pos
  rw [hashTreeRoot_eq_nesting]
  cases nesting : shape.nesting with
  | zero => omega
  | succ budget =>
    -- The enclosing type consumes one recursion level, matching the budget used for its materialized leaves.
    simp only [nesting, Nat.add_sub_cancel] at materialized
    simp [hashTreeRootAt_succ, laid, materialized, bounded, merkleizeBoundedUnchecked_eq,
      Nat.not_lt.mpr fits, mixIn_eq, Bind.bind, Except.bind, Pure.pure, Except.pure]
    rfl

/-- Every top-level node in an unmixed bounded layout is its corresponding binary subtree. -/
theorem nodeRoot_bounded_layout {shape : Desc} {value : Value} {layout : MerkleLayout}
    {chunks : Array Bytes} {capacity : Nat}
    -- The value has the Merkle layout `layout`.
    (laid : merkleLayout shape value = .ok layout)
    -- With a budget one less than the nesting of the type, the leaves of the layout are `chunks`.
    (materialized : layoutChunksAt (shape.nesting - 1) layout = .ok chunks)
    -- The layout is a bounded tree of `capacity` leaves.
    (bounded : layout.limit = some capacity)
    -- The layout mixes in no word.
    (unmixed : layout.mixin = none)
    -- There are at most `capacity` leaves.
    (fits : chunks.size ≤ capacity)
    -- `index` is the generalized index of a node.
    (index : Nat)
    -- The index is at least 1.
    (named : 1 ≤ index)
    -- The depth of the index is at most the height of the tree for `capacity`.
    (inside : Nat.log2 index ≤ depthFor capacity) :
    -- The node at the index is the node at that index in the tree of the leaves.
    nodeRoot shape value index = .ok (boundedReading chunks (depthFor capacity) index) := by
  -- A sufficient walk budget can be replaced by the exact budget used to materialize the leaves.
  by_cases root : index = 1
  · subst index
    rw [nodeRoot_root, hashTreeRoot_bounded_layout laid materialized bounded fits, unmixed,
      boundedReading_root]
  · have positive := shape.nesting_pos
    have below : 2 ≤ index := by omega
    have deep : Nat.log2 index ≠ 0 := by
      have recursion := gindexDepthOf_parent below
      change Nat.log2 index = _ at recursion
      omega
    rw [← nodeRootAt_eq_nodeRoot shape value index shape.nesting (Nat.le_refl _)]
    cases nesting : shape.nesting with
    | zero => omega
    | succ budget =>
      -- The enclosing type consumes one recursion level, matching the budget used for its materialized leaves.
      simp only [nesting, Nat.add_sub_cancel] at materialized
      simp only [nodeRootAt, layoutNodeRoot, Nat.not_lt.mpr named, ↓reduceIte, beq_iff_eq, root,
        bind, Except.bind, laid,
        gindexLength, gindexDepth, deep, unmixed, bounded, Option.isSome_none, Bool.false_eq_true]
      exact boundedNode_window (layoutChunksAt_window budget layout chunks materialized)
        index (Nat.log2 index) 0 capacity inside

/-- Every top-level node of a bounded mixed layout is its contents or its single mixing word. -/
theorem nodeRoot_mixed_layout {shape : Desc} {value : Value} {layout : MerkleLayout}
    {chunks : Array Bytes} {capacity : Nat} {word : Bytes}
    -- The value has the Merkle layout `layout`.
    (laid : merkleLayout shape value = .ok layout)
    -- With a budget one less than the nesting of the type, the leaves of the layout are `chunks`.
    (materialized : layoutChunksAt (shape.nesting - 1) layout = .ok chunks)
    -- The layout is a bounded tree of `capacity` leaves.
    (bounded : layout.limit = some capacity)
    -- The layout mixes in the word `word`.
    (mixed : layout.mixin = some word)
    -- There are at most `capacity` leaves.
    (fits : chunks.size ≤ capacity)
    -- `index` is the generalized index of a node.
    (index : Nat)
    -- The index is the root, the mixed-in word, or the left child of the root or a node below it.
    (readable : index = 1 ∨ index = 3 ∨
      -- The index is at least 2, so it is not the root.
      (2 ≤ index ∧
        -- Its first turn below the root goes left.
        gindexBit index (Nat.log2 index - 1) = false ∧
        -- Its depth below the left child is at most the height of the tree for `capacity`.
        Nat.log2 index - 1 ≤ depthFor capacity)) :
    -- The node at the index is the node at that index in the tree with the word mixed in.
    nodeRoot shape value index = .ok (mixedReading chunks (depthFor capacity) word index) := by
  -- Mixed words end at depth one, while contents continue through their bounded intervals.
  rcases readable with root | wordIndex | ⟨named, leftSide, inside⟩
  · subst index
    rw [nodeRoot_root, hashTreeRoot_bounded_layout laid materialized bounded fits, mixed]
    simp [mixedReading]
  · subst index
    have depth : gindexLength 3 = .ok 1 := rfl
    simp [nodeRoot, nodeRootAt, layoutNodeRoot, laid, mixed, depth, gindexBit, mixedReading,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  · have positive := shape.nesting_pos
    have notRoot : index ≠ 1 := by omega
    -- The contents’ initial left turn excludes the right-hand word even at the same depth.
    have notWord : index ≠ 3 := by
      rintro rfl
      cases leftSide
    have deep : Nat.log2 index ≠ 0 := by
      have recursion := gindexDepthOf_parent named
      change Nat.log2 index = _ at recursion
      omega
    rw [← nodeRootAt_eq_nodeRoot shape value index shape.nesting (Nat.le_refl _)]
    cases nesting : shape.nesting with
    | zero => omega
    | succ budget =>
      -- The enclosing type consumes one recursion level, matching the budget used for its materialized leaves.
      simp only [nesting, Nat.add_sub_cancel] at materialized
      simp only [nodeRootAt, layoutNodeRoot, show ¬index < 1 by omega, ↓reduceIte, beq_iff_eq,
        notRoot, bind, Except.bind,
        laid, gindexLength, gindexDepth, deep, mixed, Option.isSome_some, leftSide, Bool.false_eq_true,
        bounded, mixedReading, notWord]
      exact boundedNode_window (layoutChunksAt_window budget layout chunks materialized)
        index (Nat.log2 index - 1) 0 capacity inside

/-- Reading the right child of any mixed layout returns its word. -/
theorem nodeRoot_mixin {shape : Desc} {value : Value} {layout : MerkleLayout} {word : Bytes}
    (laid : merkleLayout shape value = .ok layout) (mixed : layout.mixin = some word) :
    nodeRoot shape value 3 = .ok word := by
  -- The right child ends after the mixing turn, so its leaves and capacity are irrelevant.
  have depth : gindexLength 3 = .ok 1 := rfl
  simp [nodeRoot, nodeRootAt, layoutNodeRoot, laid, mixed, depth, gindexBit,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

end EthLib.Serialization.Ssz
