module

public import EthLib.Serialization.Proofs.Ssz.Codec.WalkerClosure
public import EthLib.Serialization.Proofs.Ssz.Codec.ProgressiveProofTree

/-! Progressive walks retain readable siblings and parents even when they enter nested values. -/

@[expose] public section

namespace EthLib.Serialization.Ssz

private theorem progressiveReading_parent_eq (chunks : Array Bytes) (index depth start level : Nat)
    -- At least one turn is left.
    (positive : 0 < depth)
    -- The parent position has two children in the progressive tree.
    (interior : ProgressiveInterior chunks.size (index / 2) (depth - 1) start level) :
    -- The reading of the parent hashes the readings of the node and its sibling.
    progressiveReading chunks (index / 2) (depth - 1) start level =
      -- An even index is the left child, so its own reading comes first.
      if index % 2 = 0 then
        combine (progressiveReading chunks index depth start level)
          (progressiveReading chunks (gindexSibling index) depth start level)
      -- An odd index is the right child, so the reading of its sibling comes first.
      else combine (progressiveReading chunks (gindexSibling index) depth start level)
        (progressiveReading chunks index depth start level) := by
  -- The current node and its sibling are the two ordered children of their shared parent.
  have equation := progressiveReading_split chunks (index / 2) (depth - 1) start level interior
  rw [show depth - 1 + 1 = depth by omega] at equation
  rcases Nat.mod_two_eq_zero_or_one index with even | odd
  · obtain ⟨child, sibling⟩ := gindexSibling_even even
    rw [← sibling, ← child] at equation
    simpa only [ite_eq_left even] using equation
  · obtain ⟨child, sibling⟩ := gindexSibling_odd odd
    rw [← child, ← sibling] at equation
    simpa only [ite_eq_right (by omega : index % 2 ≠ 0)] using equation

/-- A successful progressive read has a sibling and parent whenever its nested values do. -/
theorem progressiveNode_closed
    -- The layout, the walk budget and the chunks of the leaves are any.
    (layout : MerkleLayout) (budget : Nat) (chunks : Array Bytes)
    -- The leaves of the layout materialize as `chunks`.
    (materialized : layoutChunksAt budget layout = .ok chunks)
    -- Each nested type is within the budget, and its node reads expose sibling and parent.
    (children : ∀ slots, layout.leaves = .nested slots → ∀ child inner,
      some (child, inner) ∈ slots → child.nesting ≤ budget ∧ WalkerClosed (nodeRoot child inner))
    -- The index, its turns left, and the first leaf and level number of the spine level are any.
    (index depth start level : Nat)
    -- At least one turn is left.
    (positive : 0 < depth)
    -- `node` is the node that is read.
    (node : Bytes)
    -- The progressive walk from a level of `4 ^ level` leaves reads `node`.
    (read : progressiveNode budget layout index depth start (4 ^ level) = .ok node) :
    -- There are a parent node and a sibling node.
    ∃ parent sibling,
      -- The walk of the parent index, with one turn fewer, reads `parent`.
      progressiveNode budget layout (index / 2) (depth - 1) start (4 ^ level) = .ok parent ∧
      -- The walk of the sibling index reads `sibling`.
      progressiveNode budget layout (gindexSibling index) depth start (4 ^ level) = .ok sibling ∧
      -- The parent hashes the two nodes, the one with the even index on the left.
      parent = if index % 2 = 0 then combine node sibling else combine sibling node := by
  -- A left turn delegates to bounded closure, and a right turn repeats the spine argument.
  induction depth generalizing start level node with
  | zero => omega
  | succ depth ih =>
    have count := layoutChunksAt_size budget layout chunks materialized
    -- A successful nonterminal spine read implies the current segment actually exists.
    have occupied : start < layout.leaves.count := Nat.lt_of_not_ge fun past => by
      rw [progressiveNode_step, ite_eq_left past] at read
      cases read
    cases depth with
    | zero =>
      -- Immediately below a spine node, both sides are present even when the suffix is empty.
      have currentPosition : ProgressivePosition chunks.size index 1 start level :=
        ⟨by omega, by split <;> first | omega | trivial⟩
      have siblingPosition : ProgressivePosition chunks.size (gindexSibling index) 1 start level :=
        ⟨by omega, by split <;> first | omega | trivial⟩
      cases (progressiveNode_read materialized index 1 start level currentPosition).symm.trans read
      exact ⟨progressiveReading chunks (index / 2) 0 start level,
        progressiveReading chunks (gindexSibling index) 1 start level,
        progressiveNode_read materialized _ 0 start level trivial,
        progressiveNode_read materialized _ 1 start level siblingPosition,
        progressiveReading_parent_eq chunks index 1 start level (by omega)
          (show start < chunks.size by omega)⟩
    | succ depth =>
      -- Parent and sibling addresses preserve the current spine decision above their final turn.
      have parentTurn : gindexBit (index / 2) depth = gindexBit index (depth + 1) := by
        simp [gindexBit, Nat.testBit_add_one]
      have siblingTurn := gindexBit_sibling_high index (depth + 1) (by omega)
      rw [progressiveNode_step, ite_eq_right (by omega)] at read
      by_cases left : (!gindexBit index (depth + 1)) = true
      · rw [ite_eq_left left] at read
        -- The selected segment or remaining spine supplies the same ordered parent hash for all three reads.
        obtain ⟨parent, sibling, parentRead, siblingRead, equation⟩ :=
          boundedNode_closed layout budget chunks materialized children index (depth + 1)
            start (4 ^ level) (by omega) node read
        refine ⟨parent, sibling, ?_, ?_, equation⟩
        · simpa only [Nat.add_sub_cancel, progressiveNode_step, ite_eq_right (by omega : ¬start ≥ layout.leaves.count),
            parentTurn, ite_eq_left left] using parentRead
        · simpa only [progressiveNode_step, ite_eq_right (by omega : ¬start ≥ layout.leaves.count),
            siblingTurn, ite_eq_left left] using siblingRead
      · rw [ite_eq_right left, ← Nat.pow_succ] at read
        -- The selected segment or remaining spine supplies the same ordered parent hash for all three reads.
        obtain ⟨parent, sibling, parentRead, siblingRead, equation⟩ :=
          ih (start + 4 ^ level) (level + 1) (by omega) node read
        refine ⟨parent, sibling, ?_, ?_, equation⟩
        · simpa only [Nat.add_sub_cancel, progressiveNode_step, ite_eq_right (by omega : ¬start ≥ layout.leaves.count),
            parentTurn, ite_eq_right left, Nat.pow_succ] using parentRead
        · simpa only [progressiveNode_step, ite_eq_right (by omega : ¬start ≥ layout.leaves.count),
            siblingTurn, ite_eq_right left, Nat.pow_succ] using siblingRead

end EthLib.Serialization.Ssz
