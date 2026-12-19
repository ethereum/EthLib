module

public import EthLib.Serialization.Proofs.Ssz.Merkle.HelperUniqueness
import EthLib.Base.Proofs.List

/-!
The index checks of a multiproof, read one claim at a time.

A path is walked by halving until the root, and a claim is refused when one of its strict ancestors is claimed too.
-/

@[expose] public section

namespace EthLib.Serialization.Ssz

/-- The level of an index halves away: one fewer level per halving, down to one. -/
theorem log2_half (index : Nat) (two : 2 ≤ index) : Nat.log2 (index / 2) + 1 = Nat.log2 index := by
  rw [Nat.log2_def index]
  -- The definition takes one halving step whenever the index is at least two.
  simp [two]

/-- An index of zero or one sits on level zero. -/
theorem log2_small (index : Nat) (small : index ≤ 1) : Nat.log2 index = 0 := by
  rw [Nat.log2_def index]
  -- The definition stops at once below two.
  simp [show ¬ 2 ≤ index by omega]

/-- An index and its ancestors below the root, the deepest first. -/
def pathOf (index : Nat) : List Nat :=
  (List.range (Nat.log2 index)).map fun step => index >>> step

/-- Zero and the root have no path below the root. -/
theorem pathOf_small (index : Nat) (small : index ≤ 1) : pathOf index = [] := by
  -- Their level is zero, so the path has no step.
  simp [pathOf, log2_small index small]

/-- An index of two or more starts its path, and its parent's path follows. -/
theorem pathOf_cons (index : Nat) (two : 2 ≤ index) : pathOf index = index :: pathOf (index / 2) := by
  have half := log2_half index two
  rw [pathOf, ← half, List.range_succ_eq_map, List.map_cons, List.map_map, pathOf]
  -- One more shift is one halving first.
  congr 1
  apply List.map_congr_left
  intro step _
  simp only [Function.comp, Nat.shiftRight_eq_div_pow, Nat.pow_succ, Nat.div_div_eq_div_mul]
  rw [Nat.mul_comm]

/-- The paths of several claims, one after the other, are the claim paths. -/
theorem claimPaths_eq (indices : List Nat) : claimPaths indices = indices.flatMap pathOf := rfl

/-- A claim is refused for its strict ancestors exactly when one of them is claimed too. -/
theorem rejectAncestors_eq (indices : List Nat) (claim : Nat) :
    ∀ ancestors : List Nat, rejectAncestors indices claim ancestors =
      if ancestors.any (fun x => indices.contains x) then .error (.nestedIndex claim) else .ok ()
  | [] => rfl
  | x :: rest => by
    -- The first ancestor is checked, then the rest in order.
    rw [rejectAncestors]
    by_cases hx : x ∈ indices
    · simp [hx, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    · rw [rejectAncestors_eq indices claim rest]
      simp [hx]

/-- One claim: zero and the root are refused, then a claimed strict ancestor, then the rest are checked. -/
theorem rejectClaimPaths_cons (indices : List Nat) (claim : Nat) (rest : List Nat) :
    rejectClaimPaths indices (claim :: rest) =
      if claim = 0 then .error (.notAGindex 0) else if claim = 1 then .error .rootHasNoBranch
      else if (pathOf (claim / 2)).any (fun x => indices.contains x) then .error (.nestedIndex claim)
      else rejectClaimPaths indices rest := by
  by_cases zero : claim = 0
  · subst zero
    simp [rejectClaimPaths, getPathIndices, gindexLength, gindexDepth, bind, Except.bind]
  by_cases one : claim = 1
  · subst one
    simp [rejectClaimPaths, getPathIndices, gindexLength, gindexDepth, bind, Except.bind, log2_small 1]
  -- Past both refusals, the path is the claim followed by its strict ancestors.
  have two : 2 ≤ claim := by omega
  have path : getPathIndices claim = .ok (pathOf claim) := by
    simp [getPathIndices, gindexLength_of_two two, pathOf, bind, Except.bind, pure, Except.pure]
  simp only [rejectClaimPaths, path, zero, one, ite_false, bind, Except.bind, pathOf_cons claim two,
    List.drop_succ_cons, List.drop_zero, rejectAncestors_eq]
  by_cases a : ∃ x, x ∈ pathOf (claim / 2) ∧ x ∈ indices <;> simp [a]

/-- Claims checked in two runs are checked as one. -/
theorem rejectClaimPaths_append (indices : List Nat) :
    ∀ first second : List Nat, rejectClaimPaths indices (first ++ second) =
      (rejectClaimPaths indices first).bind fun _ => rejectClaimPaths indices second
  | [], _ => rfl
  | claim :: rest, second => by
    -- A refusal in the first run stops both sides, and otherwise the rest of the run continues.
    rw [List.cons_append, rejectClaimPaths_cons, rejectClaimPaths_cons]
    split
    · rfl
    split
    · rfl
    split
    · rfl
    exact rejectClaimPaths_append indices rest second

/-- A list keeps its length after removing duplicates exactly when it has none. -/
theorem eraseDups_length_iff (indices : List Nat) : indices.eraseDups.length = indices.length ↔ indices.Nodup := by
  constructor
  · intro same
    exact (eraseDups_sublist_nodup indices).1.eq_of_length same ▸ (eraseDups_sublist_nodup indices).2
  · intro nodup
    -- With no duplicates there is nothing to remove.
    have : indices.eraseDups = indices := by
      induction indices with
      | nil => rfl
      | cons head rest ih =>
        rw [List.eraseDups_cons]
        have fresh := (List.nodup_cons.mp nodup)
        rw [List.filter_eq_self.mpr (by intro x hx; simp; intro e; subst e; exact fresh.1 hx), ih fresh.2]
    rw [this]

/-- The index checks: no index, a repeated index, then each claim in order. -/
theorem rejectRelated_eq (indices : List Nat) :
    rejectRelated indices =
      if indices = [] then .error .emptyRequest else if ¬ indices.Nodup then .error .repeatedIndex
      else rejectClaimPaths indices indices := by
  by_cases empty : indices = []
  · subst empty; rfl
  -- The scan finds a repeated index exactly when the indices are not distinct.
  have scan : (EthLib.Base.firstRepeated indices).isSome = !decide indices.Nodup := by
    rw [← EthLib.Base.isNone_firstRepeated, ← Option.not_isSome, Bool.not_not]
  by_cases nodup : indices.Nodup
  · simp [rejectRelated, empty, nodup, scan]
  · simp [rejectRelated, empty, nodup, scan, bind, Except.bind, throw, throwThe,
      MonadExceptOf.throw]

/-- The index checks never report an incomplete reconstruction. -/
theorem getHelperIndices_ne_proofIncomplete (indices : List Nat) :
    getHelperIndices indices ≠ .error .proofIncomplete := by
  -- Each path check rejects a bad index or a nested claim, or continues to the next claim.
  have paths (rest : List Nat) : rejectClaimPaths indices rest ≠ .error .proofIncomplete := by
    induction rest with
    | nil => simp [rejectClaimPaths]
    | cons claim rest ih =>
      rw [rejectClaimPaths_cons]
      repeat' split
      all_goals simp [ih]
  have valid : rejectRelated indices ≠ .error .proofIncomplete := by
    rw [rejectRelated_eq]
    split
    · simp
    split
    · simp
    exact paths indices
  cases checked : rejectRelated indices <;>
    simp_all [getHelperIndices, claimPositions, bind, Except.bind, pure, Except.pure]

/-- Pending claims pass when each sits below the root with no claimed strict ancestor. -/
theorem rejectClaimPaths_eq_ok_iff (indices : List Nat) :
    ∀ pending : List Nat, rejectClaimPaths indices pending = .ok () ↔
      ∀ claim ∈ pending, 2 ≤ claim ∧
        ∀ ancestor ∈ pathOf (claim / 2), ancestor ∉ indices
  | [] => by
    constructor
    · intro _ claim h
      cases h
    · intro _
      rfl
  | claim :: rest => by
    have ih := rejectClaimPaths_eq_ok_iff indices rest
    rw [rejectClaimPaths_cons]
    by_cases zero : claim = 0
    · subst zero
      simp
    by_cases one : claim = 1
    · subst one
      simp
    have two : 2 ≤ claim := by omega
    by_cases anc : ∃ a, a ∈ pathOf (claim / 2) ∧ a ∈ indices
    · have found : (pathOf (claim / 2)).any (fun x => indices.contains x) = true := by
        simp only [List.any_eq_true, List.contains_iff_mem]
        exact anc
      simp only [zero, one, found, ↓reduceIte]
      constructor
      · intro h
        cases h
      · intro h
        obtain ⟨a, ha, hai⟩ := anc
        exact absurd hai ((h claim List.mem_cons_self).2 a ha)
    · have missing : (pathOf (claim / 2)).any (fun x => indices.contains x) = false := by
        simp only [List.any_eq_false, List.contains_iff_mem]
        exact fun a ha hai => anc ⟨a, ha, hai⟩
      simp only [zero, one, missing, Bool.false_eq_true, ↓reduceIte, ih]
      constructor
      · intro h c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact ⟨two, fun a ha hai => anc ⟨a, ha, hai⟩⟩
        · exact h c hc
      · intro h c hc
        exact h c (List.mem_cons_of_mem claim hc)

/-- A request passes when nonempty, duplicate-free, and an antichain below the root. -/
theorem rejectRelated_eq_ok_iff (indices : List Nat) :
    rejectRelated indices = .ok () ↔
      indices ≠ [] ∧ indices.Nodup ∧
        ∀ claim ∈ indices, 2 ≤ claim ∧
          ∀ ancestor ∈ pathOf (claim / 2), ancestor ∉ indices := by
  rw [rejectRelated_eq]
  by_cases empty : indices = []
  · subst empty
    simp
  by_cases nodup : indices.Nodup
  · simp [empty, nodup, rejectClaimPaths_eq_ok_iff]
  · simp [empty, nodup]

end EthLib.Serialization.Ssz
