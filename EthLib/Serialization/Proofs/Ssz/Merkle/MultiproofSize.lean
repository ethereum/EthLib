module

public import EthLib.Serialization.Proofs.Ssz.Merkle.HelperUniqueness
public import Mathlib.Data.Nat.Digits.Defs
import EthLib.Base.Proofs.List
import EthLib.Base.Proofs.Nat
import EthLib.Serialization.Proofs.Ssz.Merkle.ClaimChecks
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Ring

/-! How many helper nodes a multiproof of several claims at one depth has to carry. -/

@[expose] public section

namespace EthLib.Serialization.Ssz

/-- The paths of a request hold one node per level below the root for each claim. -/
theorem claimPaths_length (indices : List Nat) :
    (claimPaths indices).length = (indices.map gindexDepthOf).sum := by
  -- Each claim contributes one node per level, and the level is the logarithm.
  simp [claimPaths]
  rfl

/-- Building the helper list never produces more nodes than the claims have ancestors. -/
theorem getHelperIndices_length_le_claimPaths {indices helpers : List Nat}
    (built : getHelperIndices indices = .ok helpers) :
    helpers.length ≤ (claimPaths indices).length := by
  -- The helpers repeat no index, and each is the sibling of a path node.
  obtain ⟨_, _, frontier⟩ := getHelperIndices_frontier built
  refine Nat.le_trans ((getHelperIndices_nodup built).length_le_of_subset
    fun index member => ((frontier index).mp member).1) ?_
  simp

private theorem sum_map_gindexDepthOf {indices : List Nat} {depth : Nat}
    (uniform : ∀ index ∈ indices, gindexDepthOf index = depth) :
    (indices.map gindexDepthOf).sum = indices.length * depth := by
  induction indices <;> simp_all [Nat.add_mul]
  omega

/--
A proof of several nodes at one depth carries at most one helper per claim per level.

This is the crude bound: every claim pays for its whole branch, with no sharing counted.
-/
theorem getHelperIndices_length_le_depth {indices helpers : List Nat} {depth : Nat}
    (built : getHelperIndices indices = .ok helpers)
    (uniform : ∀ index ∈ indices, gindexDepthOf index = depth) :
    helpers.length ≤ indices.length * depth := by
  simpa [claimPaths_length, sum_map_gindexDepthOf uniform] using
    getHelperIndices_length_le_claimPaths built

/--
Claiming every node at one depth leaves the proof with nothing to carry.

Every sibling of an ancestor of a claim is an ancestor of another claim, so none is left.
-/
theorem getHelperIndices_full_level {indices helpers : List Nat} {depth : Nat}
    (built : getHelperIndices indices = .ok helpers)
    (uniform : ∀ index ∈ indices, gindexDepthOf index = depth)
    (complete : ∀ index, 2 ^ depth ≤ index → index < 2 ^ (depth + 1) → index ∈ indices) :
    helpers = [] := by
  obtain ⟨_, valid, frontier⟩ := getHelperIndices_frontier built
  refine List.eq_nil_iff_forall_not_mem.mpr ?_
  intro node member
  obtain ⟨mapped, missing⟩ := (frontier node).mp member
  obtain ⟨ancestor, onPath, flipped⟩ := List.mem_map.mp mapped
  obtain ⟨claim, claimed, stepMember⟩ := List.mem_flatMap.mp onPath
  obtain ⟨step, inRange, reached⟩ := List.mem_map.mp stepMember
  subst node
  have claimDepth : Nat.log2 claim = depth := uniform claim claimed
  have below : step < depth := claimDepth ▸ List.mem_range.mp inRange
  obtain ⟨lower, upper⟩ := gindexDepth_bounds (show 1 ≤ claim by have := valid claim claimed; omega)
  rw [claimDepth] at lower upper
  rw [Nat.shiftRight_eq_div_pow] at reached
  subst ancestor
  have positive : 0 < 2 ^ step := Nat.two_pow_pos step
  have split : 2 ^ depth = 2 ^ (depth - step) * 2 ^ step := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt below)]
  have splitUp : 2 ^ (depth + 1) = 2 ^ (depth - step + 1) * 2 ^ step := by
    rw [← Nat.pow_add, show depth - step + 1 + step = depth + 1 by omega]
  have ancestorLower : 2 ^ (depth - step) ≤ claim / 2 ^ step :=
    (Nat.le_div_iff_mul_le positive).mpr (by rw [← split]; exact lower)
  have ancestorUpper : claim / 2 ^ step < 2 ^ (depth - step + 1) :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← splitUp]; exact upper)
  have even : 2 ^ (depth - step) = 2 * 2 ^ (depth - step - 1) := by
    rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  have half := gindexSibling_half (claim / 2 ^ step)
  have parity := gindexSibling_parity (claim / 2 ^ step)
  have siblingLower : 2 ^ (depth - step) ≤ gindexSibling (claim / 2 ^ step) := by omega
  have siblingUpper : gindexSibling (claim / 2 ^ step) < 2 ^ (depth - step + 1) := by omega
  have targetLower : 2 ^ depth ≤ gindexSibling (claim / 2 ^ step) * 2 ^ step :=
    split ▸ Nat.mul_le_mul_right _ siblingLower
  have targetUpper : gindexSibling (claim / 2 ^ step) * 2 ^ step < 2 ^ (depth + 1) :=
    splitUp ▸ Nat.mul_lt_mul_of_lt_of_le siblingUpper (Nat.le_refl _) positive
  have targetClaimed := complete _ targetLower targetUpper
  have targetDepth : Nat.log2 (gindexSibling (claim / 2 ^ step) * 2 ^ step) = depth :=
    uniform _ targetClaimed
  refine missing (List.mem_flatMap.mpr ⟨_, targetClaimed, List.mem_map.mpr
    ⟨step, List.mem_range.mpr (targetDepth ▸ below), ?_⟩⟩)
  rw [Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ positive]


/-- The ancestors of the claims, with each node named once however many claims share it. -/
def sharedPaths (indices : List Nat) : List Nat :=
  (claimPaths indices).eraseDups

/-- The shared ancestor list holds exactly the nodes that appear among the claim paths. -/
theorem mem_sharedPaths {indices : List Nat} {node : Nat} :
    node ∈ sharedPaths indices ↔ node ∈ claimPaths indices := by
  simp [sharedPaths, List.mem_eraseDups]

/-- The shared ancestor list names each node it holds once. -/
theorem sharedPaths_nodup (indices : List Nat) : (sharedPaths indices).Nodup :=
  (eraseDups_sublist_nodup _).2

private theorem length_filter_split (l : List Nat) (bound : Nat) :
    (l.filter fun node => node < bound).length + (l.filter fun node => bound ≤ node).length
      = l.length := by
  -- Each node lands in exactly one of the two filters.
  induction l with
  | nil => simp
  | cons head rest ih =>
    by_cases small : head < bound <;> simp [small, Nat.le_of_not_lt, Nat.not_le_of_lt] <;> omega

private theorem sum_map_const (l : List Nat) (value : Nat) :
    (l.map fun _ => value).sum = l.length * value := by
  rw [List.map_const', List.sum_replicate_nat]

private theorem claimPaths_lt {indices : List Nat} {depth : Nat}
    (uniform : ∀ index ∈ indices, gindexDepthOf index = depth) {node : Nat}
    (member : node ∈ claimPaths indices) : node < 2 ^ (depth + 1) := by
  obtain ⟨claim, claimed, stepMember⟩ := List.mem_flatMap.mp member
  obtain ⟨step, _, reached⟩ := List.mem_map.mp stepMember
  have claimDepth : Nat.log2 claim = depth := uniform claim claimed
  have bound : claim < 2 ^ (depth + 1) := claimDepth ▸ Nat.lt_log2_self
  exact Nat.lt_of_le_of_lt (reached ▸ Nat.shiftRight_le claim step) bound

private theorem helper_lt {indices helpers : List Nat} {depth : Nat}
    (built : getHelperIndices indices = .ok helpers)
    (uniform : ∀ index ∈ indices, gindexDepthOf index = depth) {node : Nat}
    (member : node ∈ helpers) : node < 2 ^ (depth + 1) := by
  obtain ⟨_, _, frontier⟩ := getHelperIndices_frontier built
  obtain ⟨mapped, _⟩ := (frontier node).mp member
  obtain ⟨ancestor, onPath, flipped⟩ := List.mem_map.mp mapped
  subst node
  have bound := claimPaths_lt uniform onPath
  have half := gindexSibling_half ancestor
  have parity := gindexSibling_parity ancestor
  omega

private theorem frontier_nodup {indices helpers : List Nat}
    (built : getHelperIndices indices = .ok helpers) :
    (helpers ++ sharedPaths indices).Nodup := by
  obtain ⟨_, _, frontier⟩ := getHelperIndices_frontier built
  rw [List.nodup_append]
  refine ⟨getHelperIndices_nodup built, sharedPaths_nodup indices, ?_⟩
  intro supplied member shared onPath same
  subst same
  exact ((frontier supplied).mp member).2 (mem_sharedPaths.mp onPath)

private theorem children_length (parents : List Nat) :
    (parents.flatMap fun parent => [2 * parent, 2 * parent + 1]).length
      = 2 * parents.length :=
  Base.length_flatMap_eq_mul fun _ _ => rfl

private theorem frontier_subset_children {indices helpers : List Nat} {depth : Nat}
    (built : getHelperIndices indices = .ok helpers)
    (uniform : ∀ index ∈ indices, gindexDepthOf index = depth) :
    helpers ++ sharedPaths indices ⊆
      (((sharedPaths indices).filter fun node => node < 2 ^ depth) ++ [1]).flatMap
        fun parent => [2 * parent, 2 * parent + 1] := by
  intro node member
  obtain ⟨classified, bound⟩ : (node ∈ claimPaths indices ∨ node ∈ helpers) ∧
      node < 2 ^ (depth + 1) := by
    rcases List.mem_append.mp member with supplied | shared
    · exact ⟨Or.inr supplied, helper_lt built uniform supplied⟩
    · have onPath := mem_sharedPaths.mp shared
      exact ⟨Or.inl onPath, claimPaths_lt uniform onPath⟩
  have small : node / 2 < 2 ^ depth := by omega
  obtain ⟨_, _, parent⟩ := helperFrontier_sibling built classified
  refine List.mem_flatMap.mpr ⟨node / 2, ?_, ?_⟩
  · rcases parent with root | onPath
    · simp [root]
    · exact List.mem_append_left _ (List.mem_filter.mpr
        ⟨mem_sharedPaths.mpr onPath, by simpa using small⟩)
  -- The node is the even or the odd child of its half.
  · simp
    omega

private theorem claim_lower {indices : List Nat} {depth : Nat}
    (valid : ∀ index ∈ indices, 2 ≤ index)
    (uniform : ∀ index ∈ indices, gindexDepthOf index = depth) {claim : Nat}
    (claimed : claim ∈ indices) : 2 ^ depth ≤ claim := by
  have claimDepth : Nat.log2 claim = depth := uniform claim claimed
  exact claimDepth ▸ Nat.log2_self_le (by have := valid claim claimed; omega)

/--
The shared ancestors outnumber the helpers by at least twice the claim count, less two.

Every claim and every helper is a child of a shared ancestor above the claimed level.

The shared ancestors at the claimed level are the claims themselves.
-/
theorem getHelperIndices_length_add_le {indices helpers : List Nat} {depth : Nat}
    (built : getHelperIndices indices = .ok helpers)
    (uniform : ∀ index ∈ indices, gindexDepthOf index = depth) :
    helpers.length + 2 * indices.length ≤ (sharedPaths indices).length + 2 := by
  obtain ⟨_, valid, _⟩ := getHelperIndices_frontier built
  have accepted : rejectRelated indices = .ok () := (getHelperIndices_ok built).1
  have claims : indices.Nodup := rejectRelated_nodup accepted
  have pigeon := (frontier_nodup built).length_le_of_subset
    (frontier_subset_children built uniform)
  simp only [List.length_append, children_length, List.length_singleton] at pigeon
  have split := length_filter_split (sharedPaths indices) (2 ^ depth)
  have high : indices.length
      ≤ ((sharedPaths indices).filter fun node => 2 ^ depth ≤ node).length := by
    refine claims.length_le_of_subset ?_
    intro claim claimed
    exact List.mem_filter.mpr ⟨mem_sharedPaths.mpr (claim_mem_paths valid claimed),
      by simpa using claim_lower valid uniform claimed⟩
  omega

/--
The shared ancestors split into a full top of the tree and one branch per claim below it.

The cut is free: above it every node of the tree is allowed.

Below the cut each level holds at most one ancestor per claim.
-/
theorem sharedPaths_length_le {indices : List Nat} {depth : Nat}
    (uniform : ∀ index ∈ indices, gindexDepthOf index = depth)
    (valid : ∀ index ∈ indices, 2 ≤ index) (cut : Nat) :
    (sharedPaths indices).length ≤ 2 ^ (cut + 1) - 2 + (depth - cut) * indices.length := by
  have flatLength : ((List.range (depth - cut)).flatMap
      fun step => indices.map fun claim => claim >>> step).length
      = (depth - cut) * indices.length := by
    rw [Base.length_flatMap_eq_mul fun _ _ => List.length_map _, List.length_range, Nat.mul_comm]
  have covered : sharedPaths indices ⊆
      ((List.range (2 ^ (cut + 1) - 2)).map fun offset => offset + 2) ++
        (List.range (depth - cut)).flatMap fun step => indices.map fun claim => claim >>> step := by
    intro node member
    obtain ⟨claim, claimed, stepMember⟩ := List.mem_flatMap.mp (mem_sharedPaths.mp member)
    obtain ⟨step, inRange, reached⟩ := List.mem_map.mp stepMember
    have claimDepth : Nat.log2 claim = depth := uniform claim claimed
    have below : step < depth := claimDepth ▸ List.mem_range.mp inRange
    by_cases deep : step < depth - cut
    · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨step, List.mem_range.mpr deep,
        List.mem_map.mpr ⟨claim, claimed, reached⟩⟩)
    · have twoLe : 2 ≤ node := (claimPaths_bounds valid (mem_sharedPaths.mp member)).1
      have upper : claim < 2 ^ (depth + 1) := claimDepth ▸ Nat.lt_log2_self
      have splitUp : 2 ^ (depth + 1) = 2 ^ (depth - step + 1) * 2 ^ step := by
        rw [← Nat.pow_add, show depth - step + 1 + step = depth + 1 by omega]
      have nodeUpper : node < 2 ^ (depth - step + 1) := by
        rw [← reached, Nat.shiftRight_eq_div_pow]
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← splitUp]; exact upper)
      have grow : (2:Nat) ^ (depth - step + 1) ≤ 2 ^ (cut + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      exact List.mem_append_left _ (List.mem_map.mpr
        ⟨node - 2, List.mem_range.mpr (by omega), by omega⟩)
  simpa [flatLength] using (sharedPaths_nodup indices).length_le_of_subset covered

/--
A proof of `k` nodes at depth `d` carries at most `k(d - c) - 2(k - 2^c)` helpers.

Here `c = ⌊log₂ k⌋`.

The claims cover the top `c` levels of the tree between them, so those levels cost nothing.

Below them each claim costs at most one helper per level, less two for each claim past `2^c`.
-/
theorem getHelperIndices_length_le_shared {indices helpers : List Nat} {depth : Nat}
    -- The helper indices are accepted for the request.
    (built : getHelperIndices indices = .ok helpers)
    -- Every claimed index sits at the same depth.
    (uniform : ∀ index ∈ indices, gindexDepthOf index = depth) :
    -- The bound, with the saving moved to the left to avoid truncated subtraction.
    helpers.length + 2 * indices.length ≤
      indices.length * (depth - Nat.log2 indices.length) + 2 ^ (Nat.log2 indices.length + 1) := by
  obtain ⟨_, valid, _⟩ := getHelperIndices_frontier built
  have children := getHelperIndices_length_add_le built uniform
  have shared := sharedPaths_length_le uniform valid (Nat.log2 indices.length)
  have two : 2 ≤ 2 ^ (Nat.log2 indices.length + 1) := Nat.le_self_pow (by omega) 2
  rw [Nat.mul_comm indices.length]
  omega

private theorem children_nodup {parents : List Nat} (distinct : parents.Nodup) :
    (parents.flatMap fun parent => [2 * parent, 2 * parent + 1]).Nodup := by
  induction parents with
  | nil => simp
  | cons head rest ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp distinct
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨by simp, ih tail, ?_⟩
    intro child here other there
    obtain ⟨parent, member, pair⟩ := List.mem_flatMap.mp there
    have apart : parent ≠ head := fun same => fresh (same ▸ member)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at here pair
    omega

private theorem children_subset_frontier {indices helpers : List Nat} {depth : Nat}
    (built : getHelperIndices indices = .ok helpers)
    (uniform : ∀ index ∈ indices, gindexDepthOf index = depth) :
    (((sharedPaths indices).filter fun node => node < 2 ^ depth) ++ [1]).flatMap
        (fun parent => [2 * parent, 2 * parent + 1]) ⊆ helpers ++ sharedPaths indices := by
  obtain ⟨_, valid, _⟩ := getHelperIndices_frontier built
  intro child member
  obtain ⟨parent, above, pair⟩ := List.mem_flatMap.mp member
  have classified : (parent = 1 ∨ parent ∈ claimPaths indices) ∧ parent ∉ indices := by
    rcases List.mem_append.mp above with shared | root
    · obtain ⟨onPath, small⟩ := List.mem_filter.mp shared
      refine ⟨Or.inr (mem_sharedPaths.mp onPath), fun claimed => ?_⟩
      have := claim_lower valid uniform claimed
      simp only [decide_eq_true_eq] at small
      omega
    · simp only [List.mem_singleton] at root
      exact ⟨Or.inl root, fun claimed => by have := valid parent claimed; omega⟩
  obtain ⟨left, right⟩ := helperFrontier_children built classified.1 classified.2
  -- The child is one of the two, and each is a shared ancestor or a helper.
  simp only [List.mem_cons, List.not_mem_nil, or_false] at pair
  rcases pair with rfl | rfl <;> simp only [List.mem_append, mem_sharedPaths]
    <;> exact Or.symm ‹_›

/--
The shared ancestors outnumber the helpers by at most twice the claim count, less two.

Both children of a shared ancestor above the claimed level are shared ancestors or helpers.

That is what makes the two counts determine each other.
-/
theorem getHelperIndices_length_add_ge {indices helpers : List Nat} {depth : Nat}
    (built : getHelperIndices indices = .ok helpers)
    (uniform : ∀ index ∈ indices, gindexDepthOf index = depth) :
    (sharedPaths indices).length + 2 ≤ helpers.length + 2 * indices.length := by
  obtain ⟨_, valid, _⟩ := getHelperIndices_frontier built
  have parents : (((sharedPaths indices).filter fun node => node < 2 ^ depth) ++ [1]).Nodup := by
    rw [List.nodup_append]
    refine ⟨(sharedPaths_nodup indices).filter _, by simp, ?_⟩
    intro node member root onRoot same
    simp only [List.mem_singleton] at onRoot
    have := (claimPaths_bounds valid (mem_sharedPaths.mp (List.mem_filter.mp member).1)).1
    omega
  have pigeon := (children_nodup parents).length_le_of_subset
    (children_subset_frontier built uniform)
  simp only [children_length, List.length_append, List.length_singleton] at pigeon
  have split := length_filter_split (sharedPaths indices) (2 ^ depth)
  have high : ((sharedPaths indices).filter fun node => 2 ^ depth ≤ node).length
      ≤ indices.length := by
    refine List.Nodup.length_le_of_subset ((sharedPaths_nodup indices).filter _) ?_
    intro node member
    obtain ⟨shared, big⟩ := List.mem_filter.mp member
    simp only [decide_eq_true_eq] at big
    obtain ⟨claim, claimed, stepMember⟩ := List.mem_flatMap.mp (mem_sharedPaths.mp shared)
    obtain ⟨step, _, reached⟩ := List.mem_map.mp stepMember
    by_cases bottom : step = 0
    · subst bottom
      simpa using reached ▸ claimed
    · have claimDepth : Nat.log2 claim = depth := uniform claim claimed
      have upper : claim < 2 ^ (depth + 1) := claimDepth ▸ Nat.lt_log2_self
      have climbed : claim >>> step ≤ claim >>> 1 := by
        rw [show step = 1 + (step - 1) by omega, Nat.shiftRight_add]
        exact Nat.shiftRight_le _ _
      rw [Nat.shiftRight_eq_div_pow] at climbed
      omega
  omega

/-- The helper count and the claim count together fix how many ancestors the claims have. -/
theorem getHelperIndices_length_add_eq {indices helpers : List Nat} {depth : Nat}
    (built : getHelperIndices indices = .ok helpers)
    (uniform : ∀ index ∈ indices, gindexDepthOf index = depth) :
    helpers.length + 2 * indices.length = (sharedPaths indices).length + 2 :=
  Nat.le_antisymm (getHelperIndices_length_add_le built uniform)
    (getHelperIndices_length_add_ge built uniform)

private theorem shift_lower {value depth shift : Nat} (lower : 2 ^ depth ≤ value)
    (below : shift ≤ depth) : 2 ^ (depth - shift) ≤ value >>> shift := by
  rw [Nat.shiftRight_eq_div_pow]
  refine (Nat.le_div_iff_mul_le (Nat.two_pow_pos shift)).mpr ?_
  rwa [← Nat.pow_add, show depth - shift + shift = depth by omega]

private theorem shift_upper {value depth shift : Nat} (upper : value < 2 ^ (depth + 1))
    (below : shift ≤ depth) : value >>> shift < 2 ^ (depth - shift + 1) := by
  rw [Nat.shiftRight_eq_div_pow]
  refine Nat.div_lt_of_lt_mul ?_
  rwa [← Nat.pow_add, show shift + (depth - shift + 1) = depth + 1 by omega]

private theorem log2_shift {value depth shift : Nat} (lower : 2 ^ depth ≤ value)
    (upper : value < 2 ^ (depth + 1)) (below : shift ≤ depth) :
    Nat.log2 (value >>> shift) = depth - shift := by
  have bottom := shift_lower lower below
  exact (Nat.log2_eq_iff (by have := Nat.two_pow_pos (depth - shift); omega)).mpr
    ⟨bottom, shift_upper upper below⟩

private theorem claim_upper {indices : List Nat} {depth : Nat}
    (uniform : ∀ index ∈ indices, gindexDepthOf index = depth) {claim : Nat}
    (claimed : claim ∈ indices) : claim < 2 ^ (depth + 1) :=
  (show Nat.log2 claim = depth from uniform claim claimed) ▸ Nat.lt_log2_self

/-- The distinct ancestors of the claims, `shift` levels above them. -/
private def ancestorsAt (indices : List Nat) (shift : Nat) : Finset Nat :=
  indices.toFinset.image (· >>> shift)

private theorem sharedPaths_length_eq_sum {indices : List Nat} {depth : Nat}
    (valid : ∀ index ∈ indices, 2 ≤ index)
    (uniform : ∀ index ∈ indices, gindexDepthOf index = depth) :
    (sharedPaths indices).length =
      ∑ shift ∈ Finset.range depth, (ancestorsAt indices shift).card := by
  rw [← List.toFinset_card_of_nodup (sharedPaths_nodup indices)]
  have levels : (sharedPaths indices).toFinset =
      (Finset.range depth).biUnion (ancestorsAt indices) := by
    ext node
    simp only [List.mem_toFinset, mem_sharedPaths, Finset.mem_biUnion, Finset.mem_range,
      ancestorsAt, Finset.mem_image, claimPaths, List.mem_flatMap, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨claim, claimed, shift, below, rfl⟩
      exact ⟨shift, by have := uniform claim claimed; simp only [gindexDepthOf] at this; omega,
        claim, claimed, rfl⟩
    · rintro ⟨shift, below, claim, claimed, rfl⟩
      exact ⟨claim, claimed, shift,
        by have := uniform claim claimed; simp only [gindexDepthOf] at this; omega, rfl⟩
  rw [levels, Finset.card_biUnion]
  -- Ancestors at different levels have different depths, so the levels are disjoint.
  intro first firstBelow second secondBelow apart
  rw [Function.onFun, Finset.disjoint_left]
  intro node inFirst inSecond
  have depthAt : ∀ shift ∈ Finset.range depth, node ∈ ancestorsAt indices shift →
      Nat.log2 node = depth - shift := by
    intro shift below member
    obtain ⟨claim, claimed, rfl⟩ := Finset.mem_image.mp member
    have claimed := List.mem_toFinset.mp claimed
    exact log2_shift (claim_lower valid uniform claimed) (claim_upper uniform claimed)
      (Nat.le_of_lt (Finset.mem_range.mp below))
  have := depthAt first firstBelow inFirst
  have := depthAt second secondBelow inSecond
  have := Finset.mem_range.mp firstBelow
  have := Finset.mem_range.mp secondBelow
  omega

private theorem card_le_ancestorsAt (indices : List Nat) (shift : Nat) :
    indices.toFinset.card ≤ 2 ^ shift * (ancestorsAt indices shift).card := by
  -- Each ancestor has at most `2 ^ shift` descendants `shift` levels down.
  refine Finset.card_le_mul_card_image _ (2 ^ shift) fun ancestor _ => ?_
  have below : indices.toFinset.filter (fun claim => claim >>> shift = ancestor) ⊆
      Finset.Ico (2 ^ shift * ancestor) (2 ^ shift * ancestor + 2 ^ shift) := by
    intro claim member
    have reached := (Finset.mem_filter.mp member).2
    rw [Nat.shiftRight_eq_div_pow] at reached
    have split := Nat.div_add_mod claim (2 ^ shift)
    have small := Nat.mod_lt claim (Nat.two_pow_pos shift)
    rw [reached] at split
    simp only [Finset.mem_Ico]
    omega
  exact (Finset.card_le_card below).trans (by simp)

private theorem card_le_two_pow {indices : List Nat} {depth : Nat}
    (valid : ∀ index ∈ indices, 2 ≤ index)
    (uniform : ∀ index ∈ indices, gindexDepthOf index = depth) :
    indices.toFinset.card ≤ 2 ^ depth := by
  have level : indices.toFinset ⊆ Finset.Ico (2 ^ depth) (2 ^ depth + 2 ^ depth) := by
    intro claim member
    have claimed := List.mem_toFinset.mp member
    have lower := claim_lower valid uniform claimed
    have upper := claim_upper uniform claimed
    rw [Nat.pow_succ] at upper
    simp only [Finset.mem_Ico]
    omega
  exact (Finset.card_le_card level).trans (by simp)

private theorem sum_div_two_pow_add_digits : ∀ (levels value : Nat), value < 2 ^ levels →
    ∑ shift ∈ Finset.range levels, value / 2 ^ shift + (Nat.digits 2 value).sum = 2 * value
  | 0, value, small => by
    obtain rfl : value = 0 := by simpa using small
    simp
  | levels + 1, value, small => by
    rw [Finset.sum_range_succ']
    have half : value / 2 < 2 ^ levels := by
      rw [Nat.pow_succ] at small
      omega
    have rest := sum_div_two_pow_add_digits levels (value / 2) half
    have shifted : ∀ shift, value / 2 ^ (shift + 1) = value / 2 / 2 ^ shift := by
      intro shift
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
    simp only [shifted, pow_zero, Nat.div_one]
    rcases Nat.eq_zero_or_pos value with zero | positive
    · subst zero
      simp
    -- The lowest digit is what halving drops.
    · rw [Nat.digits_def' (by omega) positive, List.sum_cons]
      have := Nat.div_add_mod value 2
      omega

/--
Claims at one depth have at least one shared ancestor per level, and more where they are many.

At `shift` levels above them, `k` distinct claims have at least `⌈k / 2^shift⌉` ancestors.

Those counts add up to the depth plus `2(k - 1)`, less the binary digit sum of `k - 1`.
-/
theorem sharedPaths_length_ge_digitSum {indices : List Nat} {depth : Nat}
    -- At least one claim.
    (nonempty : indices ≠ [])
    -- No claim is repeated.
    (distinct : indices.Nodup)
    -- Every claim lies below the root.
    (valid : ∀ index ∈ indices, 2 ≤ index)
    -- Every claim sits at the same depth.
    (uniform : ∀ index ∈ indices, gindexDepthOf index = depth) :
    -- The bound, with the digit sum moved to the right to avoid truncated subtraction.
    depth + 2 * (indices.length - 1) ≤
      (sharedPaths indices).length + (Nat.digits 2 (indices.length - 1)).sum := by
  have count : indices.toFinset.card = indices.length := List.toFinset_card_of_nodup distinct
  have positive : 1 ≤ indices.length := List.length_pos_iff.mpr nonempty
  have fits := card_le_two_pow valid uniform
  rw [count] at fits
  have perLevel : ∀ shift ∈ Finset.range depth,
      (indices.length - 1) / 2 ^ shift + 1 ≤ (ancestorsAt indices shift).card := by
    intro shift _
    have spread := card_le_ancestorsAt indices shift
    rw [count, Nat.mul_comm] at spread
    have : (indices.length - 1) / 2 ^ shift < (ancestorsAt indices shift).card :=
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos shift)).mpr (by omega)
    omega
  have summed := Finset.sum_le_sum perLevel
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_one]
    at summed
  have digits := sum_div_two_pow_add_digits depth (indices.length - 1) (by omega)
  rw [sharedPaths_length_eq_sum valid uniform]
  omega

/--
A proof of `k` nodes at depth `d` carries at least `d - s(k - 1)` helpers.

Here `s` is the binary digit sum.

An ancestor `shift` levels up covers at most `2^shift` claims, so the claims keep many ancestors.

The siblings of those ancestors are the helpers.
-/
theorem getHelperIndices_length_ge_digitSum {indices helpers : List Nat} {depth : Nat}
    -- The helper indices are accepted for the request.
    (built : getHelperIndices indices = .ok helpers)
    -- Every claimed index sits at the same depth.
    (uniform : ∀ index ∈ indices, gindexDepthOf index = depth) :
    -- The bound, with the digit sum moved to the right to avoid truncated subtraction.
    depth ≤ helpers.length + (Nat.digits 2 (indices.length - 1)).sum := by
  obtain ⟨nonempty, valid, _⟩ := getHelperIndices_frontier built
  have distinct := rejectRelated_nodup (getHelperIndices_ok built).1
  have positive : 1 ≤ indices.length := List.length_pos_iff.mpr nonempty
  have balance := getHelperIndices_length_add_eq built uniform
  have shared := sharedPaths_length_ge_digitSum nonempty distinct valid uniform
  omega

private theorem shift_two_pow_add {depth shift offset : Nat} (below : shift ≤ depth) :
    (2 ^ depth + offset) >>> shift = offset / 2 ^ shift + 2 ^ (depth - shift) := by
  have split : 2 ^ depth = 2 ^ (depth - shift) * 2 ^ shift := by
    rw [← Nat.pow_add, Nat.sub_add_cancel below]
  rw [Nat.shiftRight_eq_div_pow, split, Nat.add_comm, Nat.add_mul_div_right _ _
    (Nat.two_pow_pos shift)]

/--
A proof of the first `k` nodes at depth `d` carries exactly `d - s(k - 1)` helpers.

Here `s` is the binary digit sum.

At each level the run has as few ancestors as `k` claims allow, so it attains the lower bound.
-/
theorem getHelperIndices_range'_length {count depth : Nat}
    -- The claims sit below the root.
    (positive : 1 ≤ depth)
    -- At least one claim.
    (nonempty : 1 ≤ count)
    -- The run fits in its level.
    (fits : count ≤ 2 ^ depth) :
    -- The helper indices exist, and their count is the lower bound exactly.
    (getHelperIndices (List.range' (2 ^ depth) count)).map List.length =
      .ok (depth - (Nat.digits 2 (count - 1)).sum) := by
  have uniform : ∀ index ∈ List.range' (2 ^ depth) count, gindexDepthOf index = depth := by
    intro index member
    obtain ⟨lower, upper⟩ := List.mem_range'_1.mp member
    exact (Nat.log2_eq_iff (by omega)).mpr ⟨lower, by rw [Nat.pow_succ]; omega⟩
  have accepted := (rejectRelated_eq_ok_iff_of_uniform positive uniform).mpr
    ⟨by simp; omega, List.nodup_range'⟩
  obtain ⟨helpers, built⟩ : ∃ helpers, getHelperIndices (List.range' (2 ^ depth) count) =
      .ok helpers := ⟨_, getHelperIndices_of_rejectRelated accepted⟩
  have lower := getHelperIndices_length_ge_digitSum built uniform
  have balance := getHelperIndices_length_add_eq built uniform
  rw [sharedPaths_length_eq_sum (getHelperIndices_frontier built).2.1 uniform] at balance
  simp only [List.length_range'] at lower balance
  -- At `shift` levels up, the run's ancestors form one block of consecutive nodes.
  have perLevel : ∀ shift ∈ Finset.range depth,
      (ancestorsAt (List.range' (2 ^ depth) count) shift).card ≤ (count - 1) / 2 ^ shift + 1 := by
    intro shift below
    have below := Finset.mem_range.mp below
    have block : ancestorsAt (List.range' (2 ^ depth) count) shift ⊆
        Finset.Ico (2 ^ (depth - shift)) (2 ^ (depth - shift) + ((count - 1) / 2 ^ shift + 1)) := by
      intro node member
      obtain ⟨claim, claimed, rfl⟩ := Finset.mem_image.mp member
      obtain ⟨lowerClaim, upperClaim⟩ := List.mem_range'_1.mp (List.mem_toFinset.mp claimed)
      obtain ⟨offset, rfl⟩ : ∃ offset, claim = 2 ^ depth + offset :=
        ⟨claim - 2 ^ depth, by omega⟩
      have : offset / 2 ^ shift ≤ (count - 1) / 2 ^ shift := Nat.div_le_div_right (by omega)
      rw [shift_two_pow_add (Nat.le_of_lt below)]
      exact Finset.mem_Ico.mpr ⟨Nat.le_add_left _ _, by omega⟩
    exact (Finset.card_le_card block).trans (by simp)
  have summed := Finset.sum_le_sum perLevel
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_one]
    at summed
  have digits := sum_div_two_pow_add_digits depth (count - 1) (by omega)
  rw [built]
  simp only [Except.map]
  congr 1
  omega

/--
The subtree, of the `2^(c+1)` at level `c + 1`, that holds claim `i` of a spread request.

The first `2^c` claims take the even subtrees, and the rest take the odd ones.
-/
private def spreadPosition (c i : Nat) : Nat :=
  if i < 2 ^ c then 2 * i else 2 * (i - 2 ^ c) + 1

/-- A spread request: the leftmost node at depth `d` of each subtree that holds a claim. -/
private def spreadIndices (depth c count : Nat) : List Nat :=
  (List.range count).map fun i => 2 ^ depth + spreadPosition c i * 2 ^ (depth - c - 1)

private theorem sum_two_pow_sub_add_two : ∀ c : Nat,
    ∑ level ∈ Finset.range c, 2 ^ (c - level) + 2 = 2 ^ (c + 1)
  | 0 => by simp
  | c + 1 => by
    rw [Finset.sum_range_succ']
    have rest := sum_two_pow_sub_add_two c
    have shifted : ∀ level, 2 ^ (c + 1 - (level + 1)) = 2 ^ (c - level) := fun level => by
      rw [Nat.add_sub_add_right]
    simp only [shifted, Nat.sub_zero]
    rw [Nat.pow_succ 2 (c + 1)]
    omega

/--
For every positive depth and claim count that fits, some request meets the upper bound exactly.

Below the top levels its claims sit in distinct subtrees, and the top levels are full.
-/
theorem exists_getHelperIndices_length_eq_max {depth count : Nat}
    -- The claims sit below the root.
    (positive : 1 ≤ depth)
    -- At least one claim.
    (nonempty : 1 ≤ count)
    -- The claims fit in their level.
    (fits : count ≤ 2 ^ depth) :
    -- Some accepted request of `count` claims at `depth` has the largest helper count allowed.
    ∃ indices helpers : List Nat,
      indices.length = count ∧
      (∀ index ∈ indices, gindexDepthOf index = depth) ∧
      getHelperIndices indices = .ok helpers ∧
      helpers.length + 2 * count = count * (depth - Nat.log2 count) + 2 ^ (Nat.log2 count + 1) := by
  rcases Nat.lt_or_ge count (2 ^ depth) with notFull | full
  case inr =>
    -- The full level needs no helper at all.
    obtain rfl : count = 2 ^ depth := by omega
    have uniform : ∀ index ∈ List.range' (2 ^ depth) (2 ^ depth), gindexDepthOf index = depth := by
      intro index member
      obtain ⟨lower, upper⟩ := List.mem_range'_1.mp member
      exact (Nat.log2_eq_iff (by omega)).mpr ⟨lower, by rw [Nat.pow_succ]; omega⟩
    have accepted := (rejectRelated_eq_ok_iff_of_uniform positive uniform).mpr
      ⟨by simp, List.nodup_range'⟩
    have built := getHelperIndices_of_rejectRelated accepted
    refine ⟨_, _, List.length_range', uniform, built, ?_⟩
    have empty := getHelperIndices_full_level built uniform fun index lower upper =>
      List.mem_range'_1.mpr ⟨lower, by rw [Nat.pow_succ] at upper; omega⟩
    rw [empty, Nat.log2_two_pow, Nat.pow_succ]
    simp
    omega
  case inl =>
    have below : Nat.log2 count < depth := (Nat.log2_lt (by omega)).mpr notFull
    have lowerCount : 2 ^ Nat.log2 count ≤ count := Nat.log2_self_le (by omega)
    have upperCount : count < 2 ^ (Nat.log2 count + 1) := Nat.lt_log2_self
    generalize hc : Nat.log2 count = c at below lowerCount upperCount
    obtain ⟨e, rfl⟩ : ∃ e, depth = e + c := ⟨depth - c, by omega⟩
    have position_lt : ∀ i < count, spreadPosition c i < 2 ^ (c + 1) := by
      intro i small
      unfold spreadPosition
      rw [Nat.pow_succ] at upperCount ⊢
      split <;> omega
    have position_inj : ∀ i < count, ∀ j < count,
        spreadPosition c i = spreadPosition c j → i = j := by
      intro i _ j _ same
      unfold spreadPosition at same
      split at same <;> split at same <;> omega
    have width : 2 ^ (c + 1) * 2 ^ (e + c - c - 1) = 2 ^ (e + c) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    have mem : ∀ x ∈ spreadIndices (e + c) c count,
        ∃ i < count, x = 2 ^ (e + c) + spreadPosition c i * 2 ^ (e + c - c - 1) := by
      intro x member
      obtain ⟨i, small, rfl⟩ := List.mem_map.mp member
      exact ⟨i, List.mem_range.mp small, rfl⟩
    have uniform : ∀ x ∈ spreadIndices (e + c) c count, gindexDepthOf x = e + c := by
      intro x member
      obtain ⟨i, small, rfl⟩ := mem x member
      have : spreadPosition c i * 2 ^ (e + c - c - 1) < 2 ^ (e + c) :=
        width ▸ Nat.mul_lt_mul_of_pos_right (position_lt i small) (Nat.two_pow_pos _)
      exact Base.log2_two_pow_add this
    have distinct : (spreadIndices (e + c) c count).Nodup := by
      refine List.Nodup.map_on ?_ List.nodup_range
      intro i first j second same
      have := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) (Nat.add_left_cancel same)
      exact position_inj i (List.mem_range.mp first) j (List.mem_range.mp second) this
    have length : (spreadIndices (e + c) c count).length = count := by simp [spreadIndices]
    have accepted := (rejectRelated_eq_ok_iff_of_uniform (by omega) uniform).mpr
      ⟨fun empty => by rw [empty] at length; simp at length; omega, distinct⟩
    have built := getHelperIndices_of_rejectRelated accepted
    refine ⟨_, _, length, uniform, built, ?_⟩
    have upper := getHelperIndices_length_le_shared built uniform
    rw [length, hc] at upper
    have balance := getHelperIndices_length_add_eq built uniform
    rw [sharedPaths_length_eq_sum (getHelperIndices_frontier built).2.1 uniform, length,
      Finset.sum_range_add] at balance
    have count' : (spreadIndices (e + c) c count).toFinset.card = count := by
      rw [List.toFinset_card_of_nodup distinct, length]
    -- Below the top `c` levels, the claims stay in distinct subtrees.
    have low : ∀ shift ∈ Finset.range e,
        count ≤ (ancestorsAt (spreadIndices (e + c) c count) shift).card := by
      intro shift small
      have small := Finset.mem_range.mp small
      rw [ancestorsAt, Finset.card_image_of_injOn, count']
      intro x first y second same
      obtain ⟨i, hi, rfl⟩ := mem x (List.mem_toFinset.mp first)
      obtain ⟨j, hj, rfl⟩ := mem y (List.mem_toFinset.mp second)
      have split : 2 ^ (e + c - c - 1) = 2 ^ (e - 1 - shift) * 2 ^ shift := by
        rw [← Nat.pow_add]
        congr 1
        omega
      simp only at same
      rw [shift_two_pow_add (by omega), shift_two_pow_add (by omega), split, ← Nat.mul_assoc,
        ← Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.two_pow_pos shift),
        Nat.mul_div_cancel _ (Nat.two_pow_pos shift)] at same
      have := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) (Nat.add_right_cancel same)
      rw [position_inj i hi j hj this]
    -- In the top `c` levels, every node has a claim below it.
    have high : ∀ level ∈ Finset.range c,
        2 ^ (c - level) ≤ (ancestorsAt (spreadIndices (e + c) c count) (e + level)).card := by
      intro level small
      have small := Finset.mem_range.mp small
      have full : Finset.Ico (2 ^ (c - level)) (2 ^ (c - level) + 2 ^ (c - level))
          ⊆ ancestorsAt (spreadIndices (e + c) c count) (e + level) := by
        intro node member
        obtain ⟨lowerNode, upperNode⟩ := Finset.mem_Ico.mp member
        obtain ⟨q, rfl⟩ : ∃ q, node = 2 ^ (c - level) + q := ⟨node - 2 ^ (c - level), by omega⟩
        have qSmall : q < 2 ^ (c - level) := by omega
        have iSmall : q * 2 ^ level < 2 ^ c := by
          have := Nat.mul_lt_mul_of_pos_right qSmall (Nat.two_pow_pos level)
          rwa [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt small)] at this
        refine Finset.mem_image.mpr
          ⟨2 ^ (e + c) + spreadPosition c (q * 2 ^ level) * 2 ^ (e + c - c - 1), ?_, ?_⟩
        · exact List.mem_toFinset.mpr
            (List.mem_map.mpr ⟨q * 2 ^ level, List.mem_range.mpr (by omega), rfl⟩)
        · have position : spreadPosition c (q * 2 ^ level) = 2 * (q * 2 ^ level) := by
            simp [spreadPosition, iSmall]
          have scaled : 2 * (q * 2 ^ level) * 2 ^ (e + c - c - 1) = q * 2 ^ (e + level) := by
            rw [show e + level = (e + c - c - 1) + level + 1 by omega, Nat.pow_succ, Nat.pow_add]
            ring
          rw [position, scaled, shift_two_pow_add (by omega),
            Nat.mul_div_cancel _ (Nat.two_pow_pos _), show e + c - (e + level) = c - level by omega]
          omega
      exact (Finset.card_le_card full).trans_eq' (by simp)
    have lowSum := Finset.sum_le_sum low
    have highSum := Finset.sum_le_sum high
    have geometric := sum_two_pow_sub_add_two c
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at lowSum
    have cancel : e + c - c = e := by omega
    rw [cancel] at upper ⊢
    rw [Nat.mul_comm] at lowSum
    omega

end EthLib.Serialization.Ssz
