-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
module

public import EthLib.Serialization.Proofs.Ssz.Merkle.MultiproofSize
public import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Ring

/-!
# Proofs: exact helper-count spectrum of SSZ multiproofs

A request of `k` claims at depth `d` takes at least `d - s(k - 1)` helpers.

It takes at most `k(d - c) - 2(k - 2^c)` helpers, where `c = floor(log2 k)`.

For every depth `d ≥ 1` and every `1 ≤ k ≤ 2 ^ d`, both bounds are attained by accepted requests.
-/

@[expose] public section

namespace EthLib.Serialization.Ssz

private theorem log2_of_bounds {x d : Nat} (lo : 2 ^ d ≤ x) (hi : x < 2 ^ (d + 1)) :
    Nat.log2 x = d :=
  (Nat.log2_eq_iff (by have := Nat.two_pow_pos d; omega)).mpr ⟨lo, hi⟩

private theorem bounds_of_log2 {x d : Nat} (pos : 1 ≤ x) (h : Nat.log2 x = d) :
    2 ^ d ≤ x ∧ x < 2 ^ (d + 1) := by
  subst h
  exact ⟨Nat.log2_self_le (by omega), Nat.lt_log2_self⟩

/-! ## Acceptance of a uniform-depth request -/

private theorem rejectAncestors_ok (indices : List Nat) (claim : Nat) :
    ∀ (anc : List Nat), (∀ a ∈ anc, a ∉ indices) → rejectAncestors indices claim anc = .ok ()
  | [], _ => rfl
  | a :: rest, h => by
    unfold rejectAncestors
    have ha : indices.contains a = false := by
      simpa using h a (by simp)
    simp only [ha, Bool.false_eq_true, ↓reduceIte]
    exact rejectAncestors_ok indices claim rest fun b hb => h b (by simp [hb])

private theorem path_ok {claim : Nat} (two : 2 ≤ claim) :
    getPathIndices claim =
      .ok ((List.range (Nat.log2 claim)).map fun level => claim >>> level) := by
  have pos : Nat.log2 claim ≠ 0 := by
    have := (Nat.le_log2 (by omega : claim ≠ 0)).mpr (show 2 ^ 1 ≤ claim by omega)
    omega
  have hlen : gindexLength claim = .ok (Nat.log2 claim) := by
    simp only [gindexLength, gindexDepth, show ¬ claim < 1 by omega, ↓reduceIte, Bind.bind,
      Except.bind, beq_iff_eq, pos]
  simp only [getPathIndices, hlen, Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem shift_log2 {x d t : Nat} (lo : 2 ^ d ≤ x) (hi : x < 2 ^ (d + 1)) (ht : t ≤ d) :
    2 ^ (d - t) ≤ x >>> t ∧ x >>> t < 2 ^ (d - t + 1) := by
  rw [Nat.shiftRight_eq_div_pow]
  have p : 0 < 2 ^ t := Nat.two_pow_pos t
  have e1 : 2 ^ d = 2 ^ (d - t) * 2 ^ t := by rw [← Nat.pow_add, Nat.sub_add_cancel ht]
  have e2 : 2 ^ (d + 1) = 2 ^ (d - t + 1) * 2 ^ t := by
    rw [← Nat.pow_add]; congr 1; omega
  constructor
  · exact (Nat.le_div_iff_mul_le p).mpr (e1 ▸ lo)
  · exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact e2 ▸ hi)

private theorem rejectClaimPaths_ok (indices : List Nat) (depth : Nat) (dpos : 1 ≤ depth)
    (uniform : ∀ i ∈ indices, gindexDepthOf i = depth) :
    ∀ (pending : List Nat), (∀ i ∈ pending, gindexDepthOf i = depth) →
      rejectClaimPaths indices pending = .ok ()
  | [], _ => rfl
  | c :: rest, h => by
    have hc : Nat.log2 c = depth := h c (by simp)
    have cpos : 1 ≤ c := by
      rcases Nat.lt_or_ge c 1 with h0 | h0
      · have : c = 0 := by omega
        subst this; simp at hc; omega
      · exact h0
    obtain ⟨lo, hi⟩ := bounds_of_log2 cpos hc
    have two : 2 ≤ c := by
      have : 2 ^ 1 ≤ 2 ^ depth := Nat.pow_le_pow_right (by omega) dpos
      omega
    unfold rejectClaimPaths
    rw [path_ok two]
    have anc : ∀ a ∈ ((List.range (Nat.log2 c)).map fun level => c >>> level).drop 1,
        a ∉ indices := by
      intro a ha hin
      obtain ⟨m, hm⟩ : ∃ m, Nat.log2 c = m + 1 := ⟨depth - 1, by omega⟩
      rw [hm, List.range_succ_eq_map, List.map_cons, List.drop_one, List.tail_cons,
        List.map_map] at ha
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
      have hs' := List.mem_range.mp hs
      have h1 : Nat.log2 (c >>> (s + 1)) = depth := uniform _ hin
      obtain ⟨l2, h2⟩ := shift_log2 lo hi (show s + 1 ≤ depth by omega)
      have : Nat.log2 (c >>> (s + 1)) = depth - (s + 1) := log2_of_bounds l2 h2
      omega
    simp only [Bind.bind, Except.bind, rejectAncestors_ok indices c _ anc]
    exact rejectClaimPaths_ok indices depth dpos uniform rest fun i hi => h i (by simp [hi])

private theorem rejectRelated_of_uniform {indices : List Nat} {depth : Nat} (dpos : 1 ≤ depth)
    (nonempty : indices ≠ []) (distinct : indices.Nodup)
    (uniform : ∀ i ∈ indices, gindexDepthOf i = depth) :
    rejectRelated indices = .ok () := by
  have e : indices.isEmpty = false := by simpa using nonempty
  have r : EthLib.Base.firstRepeated indices = none :=
    (EthLib.Base.firstRepeated_eq_none_iff indices).mpr distinct
  simp only [rejectRelated, e, r, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  exact rejectClaimPaths_ok indices depth dpos uniform indices uniform

/-! ## Shared ancestors, level by level -/

private def ancestorsAt (s : Finset Nat) (shift : Nat) : Finset Nat :=
  s.image (· >>> shift)

private theorem mem_ancestorsAt {s : Finset Nat} {shift x : Nat} :
    x ∈ ancestorsAt s shift ↔ ∃ i ∈ s, i >>> shift = x := by
  simp [ancestorsAt]

private theorem ancestorsAt_log2 {indices : List Nat} {depth shift x : Nat}
    (uniform : ∀ i ∈ indices, gindexDepthOf i = depth) (valid : ∀ i ∈ indices, 2 ≤ i)
    (below : shift < depth) (member : x ∈ ancestorsAt indices.toFinset shift) :
    Nat.log2 x = depth - shift := by
  obtain ⟨i, hi, rfl⟩ := mem_ancestorsAt.mp member
  have hi' := List.mem_toFinset.mp hi
  obtain ⟨lo, up⟩ := bounds_of_log2 (by have := valid i hi'; omega) (uniform i hi')
  obtain ⟨l2, h2⟩ := shift_log2 lo up (Nat.le_of_lt below)
  exact log2_of_bounds l2 h2

private theorem sharedPaths_length_eq_sum {indices : List Nat} {depth : Nat}
    (uniform : ∀ i ∈ indices, gindexDepthOf i = depth) (valid : ∀ i ∈ indices, 2 ≤ i) :
    (sharedPaths indices).length =
      ∑ shift ∈ Finset.range depth, (ancestorsAt indices.toFinset shift).card := by
  have e1 : (sharedPaths indices).length = (sharedPaths indices).toFinset.card :=
    (List.toFinset_card_of_nodup (sharedPaths_nodup indices)).symm
  have e2 : (sharedPaths indices).toFinset =
      (Finset.range depth).biUnion (ancestorsAt indices.toFinset) := by
    ext x
    simp only [List.mem_toFinset, mem_sharedPaths, Finset.mem_biUnion, Finset.mem_range,
      mem_ancestorsAt, claimPaths, List.mem_flatMap, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨i, hi, shift, hs, rfl⟩
      exact ⟨shift, by have := uniform i hi; simp only [gindexDepthOf] at this; omega, i, hi, rfl⟩
    · rintro ⟨shift, hs, i, hi, rfl⟩
      exact ⟨i, hi, shift, by have := uniform i hi; simp only [gindexDepthOf] at this; omega, rfl⟩
  rw [e1, e2, Finset.card_biUnion]
  intro t ht u hu tu
  rw [Function.onFun, Finset.disjoint_left]
  intro x hx hx'
  have a := ancestorsAt_log2 uniform valid (Finset.mem_range.mp ht) hx
  have b := ancestorsAt_log2 uniform valid (Finset.mem_range.mp hu) hx'
  have := Finset.mem_range.mp ht
  have := Finset.mem_range.mp hu
  omega

private theorem card_le_ancestorsAt (s : Finset Nat) (shift : Nat) :
    s.card ≤ 2 ^ shift * (ancestorsAt s shift).card := by
  refine Finset.card_le_mul_card_image s (2 ^ shift) fun a _ => ?_
  have sub : s.filter (fun x => x >>> shift = a) ⊆
      Finset.Ico (2 ^ shift * a) (2 ^ shift * a + 2 ^ shift) := by
    intro x hx
    have hx := (Finset.mem_filter.mp hx).2
    rw [Nat.shiftRight_eq_div_pow] at hx
    have dm := Nat.div_add_mod x (2 ^ shift)
    have md := Nat.mod_lt x (Nat.two_pow_pos shift)
    rw [hx] at dm
    simp only [Finset.mem_Ico]
    omega
  refine (Finset.card_le_card sub).trans ?_
  simp

private theorem count_le_two_pow {indices : List Nat} {depth : Nat}
    (uniform : ∀ i ∈ indices, gindexDepthOf i = depth) (valid : ∀ i ∈ indices, 2 ≤ i) :
    indices.toFinset.card ≤ 2 ^ depth := by
  have sub : indices.toFinset ⊆ Finset.Ico (2 ^ depth) (2 ^ depth + 2 ^ depth) := by
    intro x hx
    have hx := List.mem_toFinset.mp hx
    obtain ⟨lo, up⟩ := bounds_of_log2 (by have := valid x hx; omega) (uniform x hx)
    simp only [Finset.mem_Ico]
    rw [Nat.pow_succ] at up
    omega
  refine (Finset.card_le_card sub).trans ?_
  simp

private theorem shifts_digits : ∀ (depth m : Nat), m < 2 ^ depth →
    ∑ shift ∈ Finset.range depth, m / 2 ^ shift + (Nat.digits 2 m).sum = 2 * m
  | 0, m, h => by
    have : m = 0 := by simp at h; omega
    subst this; simp
  | depth + 1, m, h => by
    rw [Finset.sum_range_succ']
    have half : m / 2 < 2 ^ depth := by
      rw [Nat.pow_succ] at h
      omega
    have ih := shifts_digits depth (m / 2) half
    have shift : ∀ t, m / 2 ^ (t + 1) = m / 2 / 2 ^ t := by
      intro t
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
    simp only [shift, pow_zero, Nat.div_one]
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; simp
    · rw [Nat.digits_def' (by omega) h0, List.sum_cons]
      have := Nat.div_add_mod m 2
      omega

private theorem least_sum (count depth : Nat) (hk : 1 ≤ count) (hkd : count ≤ 2 ^ depth) :
    ∑ shift ∈ Finset.range depth, ((count - 1) / 2 ^ shift + 1) + (Nat.digits 2 (count - 1)).sum =
      depth + 2 * (count - 1) := by
  rw [Finset.sum_add_distrib, ← Finset.card_eq_sum_ones, Finset.card_range]
  have := shifts_digits depth (count - 1) (by omega)
  omega

/-! ## Sharp lower and upper bounds -/

/-- Every uniform-depth multiproof carries at least depth minus the digit sum of `k - 1`. -/
theorem getHelperIndices_length_ge_digitSum {indices helpers : List Nat} {depth : Nat}
    -- The helper indices are accepted for the request.
    (built : getHelperIndices indices = .ok helpers)
    -- Every claimed generalized index sits at the same depth.
    (uniform : ∀ i ∈ indices, gindexDepthOf i = depth) :
    -- The helper count plus the binary digit sum of `k - 1` is at least the depth.
    depth ≤ helpers.length + (Nat.digits 2 (indices.length - 1)).sum := by
  obtain ⟨ne, valid, _⟩ := getHelperIndices_frontier built
  have nd := rejectRelated_nodup (getHelperIndices_ok built).1
  have eq := getHelperIndices_length_add_eq built uniform
  rw [sharedPaths_length_eq_sum uniform valid] at eq
  have kc : indices.toFinset.card = indices.length := List.toFinset_card_of_nodup nd
  have kpos : 1 ≤ indices.length := List.length_pos_iff.mpr ne
  have kd := count_le_two_pow uniform valid
  rw [kc] at kd
  have per : ∀ t ∈ Finset.range depth,
      (indices.length - 1) / 2 ^ t + 1 ≤ (ancestorsAt indices.toFinset t).card := by
    intro t _
    have := card_le_ancestorsAt indices.toFinset t
    rw [kc] at this
    have : (indices.length - 1) / 2 ^ t < (ancestorsAt indices.toFinset t).card := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos t)]
      rw [Nat.mul_comm] at this
      omega
    omega
  have sum := Finset.sum_le_sum per
  have ls := least_sum indices.length depth kpos kd
  omega

/-- Every uniform-depth multiproof carries at most `k(d - c) - 2(k - 2^c)` helpers. -/
theorem getHelperIndices_length_add_le_exact {indices helpers : List Nat} {depth : Nat}
    -- The helper indices are accepted for the request.
    (built : getHelperIndices indices = .ok helpers)
    -- Every claimed generalized index sits at the same depth.
    (uniform : ∀ i ∈ indices, gindexDepthOf i = depth) :
    -- Written without subtraction to avoid truncation.
    helpers.length + 2 * indices.length
      ≤ indices.length * (depth - Nat.log2 indices.length) +
          2 ^ (Nat.log2 indices.length + 1) := by
  obtain ⟨_, valid, _⟩ := getHelperIndices_frontier built
  have eq := getHelperIndices_length_add_eq built uniform
  have le := sharedPaths_length_le uniform valid (Nat.log2 indices.length)
  have two : 2 ≤ 2 ^ (Nat.log2 indices.length + 1) := by
    have := Nat.two_pow_pos (Nat.log2 indices.length)
    rw [Nat.pow_succ]; omega
  rw [Nat.mul_comm] at le
  omega

/-! ## Attainment of both bounds -/

private theorem run_uniform {depth count : Nat} (hkd : count ≤ 2 ^ depth) :
    ∀ i ∈ List.range' (2 ^ depth) count, gindexDepthOf i = depth := by
  intro i hi
  obtain ⟨lo, up⟩ := List.mem_range'_1.mp hi
  exact log2_of_bounds lo (by rw [Nat.pow_succ]; omega)

private theorem shift_add {depth shift j : Nat} (ht : shift ≤ depth) :
    (2 ^ depth + j) >>> shift = j / 2 ^ shift + 2 ^ (depth - shift) := by
  have e : 2 ^ depth = 2 ^ (depth - shift) * 2 ^ shift := by
    rw [← Nat.pow_add, Nat.sub_add_cancel ht]
  rw [Nat.shiftRight_eq_div_pow, e, Nat.add_comm (2 ^ (depth - shift) * 2 ^ shift) j,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos shift)]

/-- For every positive depth and valid claim count, some accepted request meets the minimum. -/
theorem exists_getHelperIndices_length_eq_min
    -- Positive depth of the claimed nodes.
    {depth count : Nat} (dpos : 1 ≤ depth)
    -- At least one claim.
    (hk : 1 ≤ count)
    -- At most the full level of `2 ^ depth` claims.
    (hkd : count ≤ 2 ^ depth) :
    -- Some accepted uniform-depth request of `count` claims meets the exact lower bound.
    ∃ indices helpers : List Nat,
      indices.length = count ∧
      (∀ i ∈ indices, gindexDepthOf i = depth) ∧
      getHelperIndices indices = .ok helpers ∧
      helpers.length + (Nat.digits 2 (count - 1)).sum = depth := by
  have uniform := run_uniform hkd
  have nd : (List.range' (2 ^ depth) count).Nodup := List.nodup_range'
  have ne : List.range' (2 ^ depth) count ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have built := getHelperIndices_of_rejectRelated (rejectRelated_of_uniform dpos ne nd uniform)
  refine ⟨_, _, List.length_range', uniform, built, ?_⟩
  have lo := getHelperIndices_length_ge_digitSum built uniform
  rw [List.length_range'] at lo
  obtain ⟨_, valid, _⟩ := getHelperIndices_frontier built
  have eq := getHelperIndices_length_add_eq built uniform
  rw [sharedPaths_length_eq_sum uniform valid, List.length_range'] at eq
  have per : ∀ t ∈ Finset.range depth,
      (ancestorsAt (List.range' (2 ^ depth) count).toFinset t).card ≤
        (count - 1) / 2 ^ t + 1 := by
    intro t ht
    have ht := Finset.mem_range.mp ht
    have sub : ancestorsAt (List.range' (2 ^ depth) count).toFinset t
        ⊆ Finset.Ico (2 ^ (depth - t)) (2 ^ (depth - t) + ((count - 1) / 2 ^ t + 1)) := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_ancestorsAt.mp hx
      obtain ⟨lo, up⟩ := List.mem_range'_1.mp (List.mem_toFinset.mp hi)
      obtain ⟨j, rfl⟩ : ∃ j, i = 2 ^ depth + j := ⟨i - 2 ^ depth, by omega⟩
      rw [shift_add (Nat.le_of_lt ht)]
      have : j / 2 ^ t ≤ (count - 1) / 2 ^ t := Nat.div_le_div_right (by omega)
      exact Finset.mem_Ico.mpr ⟨Nat.le_add_left _ _, by omega⟩
    exact (Finset.card_le_card sub).trans (by simp)
  have sum := Finset.sum_le_sum per
  have ls := least_sum count depth hk hkd
  omega

private def spreadPos (c i : Nat) : Nat :=
  if i < 2 ^ c then 2 * i else 2 * (i - 2 ^ c) + 1

private def spreadIndices (depth c count : Nat) : List Nat :=
  (List.range count).map fun i => 2 ^ depth + spreadPos c i * 2 ^ (depth - c - 1)

private theorem geo_sum : ∀ c : Nat, ∑ u ∈ Finset.range c, 2 ^ (c - u) + 2 = 2 ^ (c + 1)
  | 0 => by simp
  | c + 1 => by
    rw [Finset.sum_range_succ']
    have ih := geo_sum c
    have : ∀ u, 2 ^ (c + 1 - (u + 1)) = 2 ^ (c - u) := fun u => by
      rw [Nat.add_sub_add_right]
    simp only [this, Nat.sub_zero]
    rw [Nat.pow_succ 2 (c + 1)]
    omega

/-- For every positive depth and valid claim count, some accepted request meets the maximum. -/
theorem exists_getHelperIndices_length_eq_max
    -- Positive depth of the claimed nodes.
    {depth count : Nat} (dpos : 1 ≤ depth)
    -- At least one claim.
    (hk : 1 ≤ count)
    -- At most the full level of `2 ^ depth` claims.
    (hkd : count ≤ 2 ^ depth) :
    -- Some accepted uniform-depth request of `count` claims meets the exact upper bound.
    ∃ indices helpers : List Nat,
      indices.length = count ∧
      (∀ i ∈ indices, gindexDepthOf i = depth) ∧
      getHelperIndices indices = .ok helpers ∧
      helpers.length + 2 * count =
        count * (depth - Nat.log2 count) + 2 ^ (Nat.log2 count + 1) := by
  rcases Nat.lt_or_ge count (2 ^ depth) with small | full
  case inr =>
    have hk2 : count = 2 ^ depth := by omega
    subst hk2
    have uniform := run_uniform (Nat.le_refl (2 ^ depth))
    have nd : (List.range' (2 ^ depth) (2 ^ depth)).Nodup := List.nodup_range'
    have ne : List.range' (2 ^ depth) (2 ^ depth) ≠ [] := by
      intro h; have := congrArg List.length h; simp at this
    have built := getHelperIndices_of_rejectRelated (rejectRelated_of_uniform dpos ne nd uniform)
    refine ⟨_, _, List.length_range', uniform, built, ?_⟩
    have empty := getHelperIndices_full_level built uniform fun i lo up =>
      List.mem_range'_1.mpr ⟨lo, by rw [Nat.pow_succ] at up; omega⟩
    rw [empty, Nat.log2_two_pow, Nat.pow_succ]
    simp
    omega
  case inl =>
    have c_le : Nat.log2 count < depth := (Nat.log2_lt (by omega)).mpr small
    obtain ⟨klo, khi⟩ := bounds_of_log2 hk (rfl : Nat.log2 count = Nat.log2 count)
    generalize hc : Nat.log2 count = c at c_le klo khi
    obtain ⟨e, rfl⟩ : ∃ e, depth = e + c := ⟨depth - c, by omega⟩
    have epos : 1 ≤ e := by omega
    have pos_lt : ∀ i < count, spreadPos c i < 2 ^ (c + 1) := by
      intro i hi
      unfold spreadPos
      rw [Nat.pow_succ] at khi ⊢
      split <;> omega
    have pos_inj : ∀ i < count, ∀ j < count, spreadPos c i = spreadPos c j → i = j := by
      intro i hi j hj h
      unfold spreadPos at h
      split at h <;> split at h <;> omega
    have P : 2 ^ (c + 1) * 2 ^ (e + c - c - 1) = 2 ^ (e + c) := by
      rw [← Nat.pow_add]; congr 1; omega
    have mem : ∀ x ∈ spreadIndices (e + c) c count,
        ∃ i < count, x = 2 ^ (e + c) + spreadPos c i * 2 ^ (e + c - c - 1) := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      exact ⟨i, List.mem_range.mp hi, rfl⟩
    have uniform : ∀ x ∈ spreadIndices (e + c) c count, gindexDepthOf x = e + c := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem x hx
      have : spreadPos c i * 2 ^ (e + c - c - 1) < 2 ^ (e + c) :=
        P ▸ Nat.mul_lt_mul_of_pos_right (pos_lt i hi) (Nat.two_pow_pos _)
      exact log2_of_bounds (by omega) (by rw [Nat.pow_succ]; omega)
    have nd : (spreadIndices (e + c) c count).Nodup := by
      refine List.Nodup.map_on ?_ List.nodup_range
      intro i hi j hj h
      have h' := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) (Nat.add_left_cancel h)
      exact pos_inj i (List.mem_range.mp hi) j (List.mem_range.mp hj) h'
    have len : (spreadIndices (e + c) c count).length = count := by simp [spreadIndices]
    have ne : spreadIndices (e + c) c count ≠ [] := by
      intro h; have := congrArg List.length h; rw [len] at this; simp at this; omega
    have built := getHelperIndices_of_rejectRelated
      (rejectRelated_of_uniform (by omega) ne nd uniform)
    refine ⟨_, _, len, uniform, built, ?_⟩
    have up := getHelperIndices_length_add_le_exact built uniform
    rw [len, hc] at up
    obtain ⟨_, valid, _⟩ := getHelperIndices_frontier built
    have eq := getHelperIndices_length_add_eq built uniform
    rw [sharedPaths_length_eq_sum uniform valid, len, Finset.sum_range_add] at eq
    have kc : (spreadIndices (e + c) c count).toFinset.card = count := by
      rw [List.toFinset_card_of_nodup nd, len]
    -- Below level `c`, the claims stay in distinct subtrees.
    have low : ∀ t ∈ Finset.range e,
        count ≤ (ancestorsAt (spreadIndices (e + c) c count).toFinset t).card := by
      intro t ht
      have ht := Finset.mem_range.mp ht
      rw [ancestorsAt, Finset.card_image_of_injOn, kc]
      intro x hx y hy hxy
      obtain ⟨i, hi, rfl⟩ := mem x (List.mem_toFinset.mp hx)
      obtain ⟨j, hj, rfl⟩ := mem y (List.mem_toFinset.mp hy)
      have Q : 2 ^ (e + c - c - 1) = 2 ^ (e - 1 - t) * 2 ^ t := by
        rw [← Nat.pow_add]; congr 1; omega
      simp only at hxy
      rw [shift_add (by omega), shift_add (by omega), Q, ← Nat.mul_assoc, ← Nat.mul_assoc,
        Nat.mul_div_cancel _ (Nat.two_pow_pos t), Nat.mul_div_cancel _ (Nat.two_pow_pos t)] at hxy
      have := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) (Nat.add_right_cancel hxy)
      rw [pos_inj i hi j hj this]
    -- From level `c` up, every node has a claim below it.
    have high : ∀ u ∈ Finset.range c,
        2 ^ (c - u) ≤ (ancestorsAt (spreadIndices (e + c) c count).toFinset (e + u)).card := by
      intro u hu
      have hu := Finset.mem_range.mp hu
      have sub : Finset.Ico (2 ^ (c - u)) (2 ^ (c - u) + 2 ^ (c - u))
          ⊆ ancestorsAt (spreadIndices (e + c) c count).toFinset (e + u) := by
        intro y hy
        obtain ⟨lo, hi⟩ := Finset.mem_Ico.mp hy
        obtain ⟨q, rfl⟩ : ∃ q, y = 2 ^ (c - u) + q := ⟨y - 2 ^ (c - u), by omega⟩
        have qlt : q < 2 ^ (c - u) := by omega
        have ilt : q * 2 ^ u < 2 ^ c := by
          have := Nat.mul_lt_mul_of_pos_right qlt (Nat.two_pow_pos u)
          rwa [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hu)] at this
        refine mem_ancestorsAt.mpr
          ⟨2 ^ (e + c) + spreadPos c (q * 2 ^ u) * 2 ^ (e + c - c - 1), ?_, ?_⟩
        · exact List.mem_toFinset.mpr
            (List.mem_map.mpr ⟨q * 2 ^ u, List.mem_range.mpr (by omega), rfl⟩)
        · have pv : spreadPos c (q * 2 ^ u) = 2 * (q * 2 ^ u) := by simp [spreadPos, ilt]
          have R : 2 * (q * 2 ^ u) * 2 ^ (e + c - c - 1) = q * 2 ^ (e + u) := by
            rw [show e + u = (e + c - c - 1) + u + 1 by omega, Nat.pow_succ, Nat.pow_add]
            ring
          rw [pv, R, shift_add (by omega), Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
          rw [show e + c - (e + u) = c - u by omega]
          omega
      exact (Finset.card_le_card sub).trans_eq' (by simp)
    have s1 := Finset.sum_le_sum low
    have s2 := Finset.sum_le_sum high
    have g := geo_sum c
    have ek : ∑ _t ∈ Finset.range e, count = e * count := by
      rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_range]
    have ee : e + c - c = e := by omega
    rw [ee] at up ⊢
    rw [Nat.mul_comm] at ek
    omega

end EthLib.Serialization.Ssz
