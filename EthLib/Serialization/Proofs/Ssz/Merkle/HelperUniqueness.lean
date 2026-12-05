module

public import EthLib.Serialization.Proofs.Ssz.Merkle.HelperFrontier
import EthLib.Base.Proofs.List

/-! A multiproof assigns exactly one supplied node to each claimed or helper index. -/

@[expose] public section

namespace EthLib.Serialization.Ssz

/-- Removing duplicates keeps a sublist with no repeated entry. -/
theorem eraseDups_sublist_nodup (indices : List Nat) :
    List.Sublist indices.eraseDups indices ∧ indices.eraseDups.Nodup := by
  -- Keep the first occurrence and remove all equal later entries before recursing.
  cases indices with
  | nil => simp
  | cons head rest =>
    rw [List.eraseDups_cons]
    -- Removing later copies makes the retained head distinct from every recursively retained element.
    have filtered := eraseDups_sublist_nodup (rest.filter fun item => !item == head)
    exact ⟨.cons_cons _ (filtered.1.trans List.filter_sublist),
      List.nodup_cons.mpr ⟨by simp, filtered.2⟩⟩
termination_by indices.length
decreasing_by have := List.length_filter_le (fun item => !item == head) rest; simp_all; omega

/-- Duplicate-index rejection leaves each claim with exactly one supplied value. -/
theorem rejectRelated_nodup {indices : List Nat}
    (accepted : rejectRelated indices = .ok ()) : indices.Nodup := by
  -- A repeated claim is what the scan finds, and then the check refuses the request.
  cases scan : EthLib.Base.firstRepeated indices with
  | none => exact (EthLib.Base.firstRepeated_eq_none_iff indices).mp scan
  | some _ =>
    simp [rejectRelated, scan, Bind.bind, Except.bind, throw, throwThe,
      MonadExceptOf.throw] at accepted
    split at accepted <;> cases accepted

/-- Sorting the deduplicated helper frontier preserves uniqueness. -/
theorem getHelperIndices_nodup {indices helpers : List Nat}
    (built : getHelperIndices indices = .ok helpers) : helpers.Nodup := by
  -- The Merkle helpers repeat no position, and nodes of the tree have distinct indices.
  obtain ⟨accepted, rfl⟩ := getHelperIndices_ok built
  have inside := rejectRelated_inTree accepted
  exact List.pairwise_map.mpr ((Cryptography.Merkle.helpers_nodup _ _).imp_of_mem
    fun ha hb distinct same => distinct (positionGindex_injective
      (Cryptography.Merkle.helpers_inside inside ha)
      (Cryptography.Merkle.helpers_inside inside hb) same))

/-- Of two distinct nodes of the tree, the one first in the helper order has the larger index. -/
theorem positionGindex_lt_of_helperBefore {H : Nat} {a b : Cryptography.Merkle.Position}
    (aInside : InTree H a) (bInside : InTree H b) (distinct : a ≠ b)
    (before : Cryptography.Merkle.Position.helperBefore a b = true) :
    positionGindex H b < positionGindex H a := by
  obtain ⟨aLow, aRange⟩ := inTree_iff.mp aInside
  obtain ⟨bLow, bRange⟩ := inTree_iff.mp bInside
  simp only [Cryptography.Merkle.Position.helperBefore, Bool.or_eq_true, decide_eq_true_eq,
    Bool.and_eq_true, beq_iff_eq] at before
  simp only [positionGindex]
  rcases before with deeper | ⟨level, right⟩
  · -- A deeper node has an index of at least `2^(H - b.level + 1)`, above every index of level `b`.
    have room : 2 ^ (H - b.level) * 2 ≤ 2 ^ (H - a.level) := by
      rw [← Nat.pow_succ]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · -- On one level, distinct nodes differ by index, and `a` is the one to the right.
    have : b.index ≠ a.index := fun same =>
      distinct (Cryptography.Merkle.Position.ext level same.symm)
    rw [level]
    omega

/-- The helper indices come in strictly decreasing order. -/
theorem getHelperIndices_strictly_decreasing {indices helpers : List Nat}
    (built : getHelperIndices indices = .ok helpers) : helpers.Pairwise (· > ·) := by
  -- The Merkle helpers are sorted by their order and repeat no position.
  obtain ⟨accepted, rfl⟩ := getHelperIndices_ok built
  have inside := rejectRelated_inTree accepted
  have sorted := List.pairwise_mergeSort
    (le := Cryptography.Merkle.Position.helperBefore)
    (fun a b c ab bc => by
      simp only [Cryptography.Merkle.Position.helperBefore, Bool.or_eq_true, decide_eq_true_eq,
        Bool.and_eq_true, beq_iff_eq] at ab bc ⊢
      omega)
    (fun a b => by
      simp only [Cryptography.Merkle.Position.helperBefore, Bool.or_eq_true, decide_eq_true_eq,
        Bool.and_eq_true, beq_iff_eq]
      omega)
    (Cryptography.Merkle.helpers.go (indices.map (gindexPosition (gindexHeight indices)))
      (gindexHeight indices) 0)
  -- Distinct nodes of the tree in that order have decreasing indices.
  refine List.pairwise_map.mpr (((Cryptography.Merkle.helpers_nodup _ _).and sorted).imp_of_mem
    fun ha hb ⟨distinct, before⟩ => positionGindex_lt_of_helperBefore
      (Cryptography.Merkle.helpers_inside inside ha)
      (Cryptography.Merkle.helpers_inside inside hb) distinct before)

/-- Claimed nodes and required helpers never assign two values to the same index. -/
theorem getHelperIndices_all_nodup {indices helpers : List Nat}
    (built : getHelperIndices indices = .ok helpers) : (indices ++ helpers).Nodup := by
  -- Claims lie on their own paths, whereas helpers are explicitly excluded from every claim path.
  obtain ⟨_, valid, frontier⟩ := getHelperIndices_frontier built
  have claims : indices.Nodup := rejectRelated_nodup (getHelperIndices_ok built).1
  -- Uniqueness of the combined frontier also requires the claim and helper sets to be disjoint.
  refine List.nodup_append.mpr ⟨claims, getHelperIndices_nodup built, ?_⟩
  rintro claim claimed _ supplied rfl
  exact (frontier claim |>.mp supplied).2 (claim_mem_paths valid claimed)

end EthLib.Serialization.Ssz
