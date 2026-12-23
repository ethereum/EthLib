module

public import EthLib.Cryptography.Proofs.MillerOrder
public import EthLib.Cryptography.Proofs.MillerUnique
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.RingTheory.Norm.Basic

/-!
# Proofs: normalized discrete valuation at infinity on a Weierstrass curve

The coordinate order at infinity extends to a normalized discrete valuation on the function field.

Its valuation ring is a discrete valuation ring with uniformizer `-x / y` and residue field `F`.

Every nonzero coordinate-ring element factors through its leading coefficient and that uniformizer.
-/

public section

namespace EthLib.Cryptography.Miller

open Polynomial WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing WithZero
open scoped WithZero nonZeroDivisors

variable {F : Type*} [Field F] {W : WeierstrassCurve.Affine F}

/-- The class used in the divisor formulas agrees with the second basis vector. -/
private theorem yZero (W : WeierstrassCurve.Affine F) : YClass W 0 = mk W X := by
  rw [YClass, map_zero, sub_zero]

/-- Evaluate the determinant by its two permutations, in column order. -/
private theorem rankTwo (M : Matrix (Fin 2) (Fin 2) F[X]) :
    M.det = M 0 0 * M 1 1 - M 1 0 * M 0 1 := by
  have h : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by
    intro e
    have h := congrArg (fun f : Equiv.Perm (Fin 2) ↦ f 0) e
    change (0 : Fin 2) = Equiv.swap 0 1 0 at h
    rw [Equiv.swap_apply_left] at h
    exact (by decide : (0 : Fin 2) ≠ 1) h
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    symm
    apply Finset.eq_univ_of_card
    rw [Finset.card_pair h, Fintype.card_perm, Fintype.card_fin]
    rfl
  rw [Matrix.det_apply, hu, Finset.sum_pair h, map_one, one_smul,
    Equiv.Perm.sign_swap (by decide), Units.smul_def, Units.val_neg, Units.val_one,
    neg_smul, one_smul, Fin.prod_univ_two, Fin.prod_univ_two,
    Equiv.swap_apply_left, Equiv.swap_apply_right, sub_eq_add_neg]
  rfl

/-- The determinant in the basis `1, y` separates a square, a cubic term and a cross term. -/
private theorem normFormula (p q : F[X]) :
    Algebra.norm F[X] (p • (1 : W.CoordinateRing) + q • mk W X) =
      p * p - q * q * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) -
        p * q * (C W.a₁ * X + C W.a₃) := by
  rw [Algebra.norm_eq_matrix_det (CoordinateRing.basis W), rankTwo]
  simp only [Algebra.leftMulMatrix_eq_repr_mul, basis_zero, basis_one, mul_one,
    smul_basis_mul_Y, (repr_smul_basis _ _).1, (repr_smul_basis _ _).2]
  rw [mul_sub, sub_right_comm, mul_assoc q, mul_assoc p]

private theorem squareDegree (p : F[X]) : (p * p).natDegree = 2 * p.natDegree := by
  by_cases hp : p = 0
  · rw [hp, zero_mul, natDegree_zero, mul_zero]
  have h := leadingCoeff_ne_zero.mpr hp
  rw [natDegree_mul' (mul_ne_zero h h), two_mul]

private theorem evenDegree (p : F[X]) :
    (Algebra.norm F[X] (p • (1 : W.CoordinateRing) + (0 : F[X]) • mk W X)).natDegree =
      2 * p.natDegree := by
  rw [normFormula, zero_mul, zero_mul, mul_zero, zero_mul, sub_zero, sub_zero, squareDegree]

/-- The mixed term is strictly below the larger of the two pure terms.

The latter have different degrees, even if `p` is zero. -/
private theorem normDegree (p : F[X]) {q : F[X]} (hq : q ≠ 0) :
    (Algebra.norm F[X] (p • (1 : W.CoordinateRing) + q • mk W X)).natDegree =
      max (2 * p.natDegree) (2 * q.natDegree + 3) := by
  let a := X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆
  have da : a.natDegree = 3 := by
    unfold a
    rw [← one_mul (X ^ 3), ← C_1]
    exact natDegree_cubic one_ne_zero
  have hq' := leadingCoeff_ne_zero.mpr hq
  have h : (q * q * a).natDegree = 2 * q.natDegree + 3 := by
    have ha := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (show 0 < a.natDegree by omega))
    have hqq := mul_ne_zero hq' hq'
    rw [natDegree_mul' (mul_ne_zero (by rwa [leadingCoeff_mul' hqq]) ha), squareDegree, da]
  have d : (p * p - q * q * a).natDegree = max (2 * p.natDegree) (2 * q.natDegree + 3) := by
    have hp := squareDegree p
    rcases lt_or_gt_of_ne (show (p * p).natDegree ≠ (q * q * a).natDegree by omega) with l | l
    · rw [natDegree_sub_eq_right_of_natDegree_lt l]; omega
    · rw [natDegree_sub_eq_left_of_natDegree_lt l]; omega
  rw [normFormula, natDegree_sub_eq_left_of_natDegree_lt, d]
  rw [d]
  refine natDegree_mul_le.trans_lt ?_
  have h1 := natDegree_mul_le (p := p) (q := q)
  have h2 : (C W.a₁ * X + C W.a₃).natDegree ≤ 1 := natDegree_linear_le
  omega

/-- The even and odd parts of the signed polynomial cannot cancel at the top degree.

No order on the field, nor any restriction on its characteristic, enters this comparison. -/
private theorem formDegree (p : F[X]) {q : F[X]} (hq : q ≠ 0) :
    (leadForm p q).natDegree = max (2 * p.natDegree) (2 * q.natDegree + 3) := by
  have h : (X ^ 3 * expand F 2 q).natDegree = 2 * q.natDegree + 3 := by
    rw [natDegree_X_pow_mul _ ((expand_ne_zero two_pos).mpr hq), natDegree_expand]
    omega
  unfold leadForm
  rcases lt_or_gt_of_ne (show (expand F 2 p).natDegree ≠ (X ^ 3 * expand F 2 q).natDegree by
    rw [h, natDegree_expand]; omega) with lt | gt
  · rw [natDegree_sub_eq_right_of_natDegree_lt lt, h]
    rw [natDegree_expand, h] at lt
    omega
  · rw [natDegree_sub_eq_left_of_natDegree_lt gt, natDegree_expand]
    rw [natDegree_expand, h] at gt
    omega

/-- Recover both the pole degree and the basis summand responsible for it.

For `q = 0` the odd part is absent, not a term of degree three. -/
private theorem basisOrder (W : WeierstrassCurve.Affine F) (p q : F[X]) :
    let o := orderAtO W (p • (1 : W.CoordinateRing) + q • YClass W 0)
    let a := 2 * (p.natDegree : ℤ)
    let b := 2 * (q.natDegree : ℤ) + 3
    (-o) = ((leadForm p q).natDegree : ℤ) ∧ (q = 0 → -o = a) ∧
      (q ≠ 0 → -o = max a b) ∧ (Even o ↔ q = 0 ∨ b < a) := by
  dsimp only
  rw [orderAtO, yZero]
  by_cases hq : q = 0
  · subst q
    rw [evenDegree, leadForm, map_zero, mul_zero, sub_zero, natDegree_expand]
    simp only [ne_eq, not_true_eq_false, false_implies, true_or, true_implies, iff_true,
      neg_neg, Nat.cast_mul, Nat.cast_ofNat]
    exact ⟨mul_comm .., trivial, trivial, -(p.natDegree : ℤ), by omega⟩
  rw [normDegree p hq, formDegree p hq]
  simp only [hq, ne_eq, not_false_eq_true, false_implies, true_implies, false_or, true_and,
    neg_neg]
  refine ⟨by omega, ?_, fun h ↦ ⟨-(p.natDegree : ℤ), by omega⟩⟩
  rintro ⟨k, hk⟩
  omega

/-- The additive polynomial representative of a coordinate function.

Its leading coefficient is `leadCoeffO`, but multiplication need not preserve its lower terms. -/
private noncomputable def profile (f : W.CoordinateRing) : F[X] :=
  leadForm ((CoordinateRing.basis W).repr f 0) ((CoordinateRing.basis W).repr f 1)

/-- The two definitions of pole degree agree even on the zero element. -/
private theorem profileOrder (f : W.CoordinateRing) :
    -orderAtO W f = ((profile f).natDegree : ℤ) := by
  obtain ⟨p, q, rfl⟩ := exists_smul_basis_eq f
  rw [profile, (repr_smul_basis p q).1, (repr_smul_basis p q).2, ← (basisOrder W p q).1, yZero]

/-- The odd coefficients detect a nonzero second coordinate; otherwise expansion is injective. -/
private theorem profileNe {f : W.CoordinateRing} (hf : f ≠ 0) : profile f ≠ 0 := by
  obtain ⟨p, q, rfl⟩ := exists_smul_basis_eq f
  rw [profile, (repr_smul_basis p q).1, (repr_smul_basis p q).2]
  by_cases hq : q = 0
  · rw [hq, leadForm, map_zero, mul_zero, sub_zero, expand_ne_zero two_pos]
    intro hp
    simp [hp, hq] at hf
  exact ne_zero_of_natDegree_gt (show 0 < (leadForm p q).natDegree by rw [formDegree p hq]; omega)

private theorem profileAdd (f g : W.CoordinateRing) : profile (f + g) = profile f + profile g := by
  simp only [profile, map_add, Finsupp.add_apply, leadForm, mul_add]
  exact add_sub_add_comm ..

/-- For distinct orders, the larger pole survives addition.

This argument uses natural degrees, so it also covers zero summands before making a valuation. -/
private theorem sumOrder (f g : W.CoordinateRing) :
    min (orderAtO W f) (orderAtO W g) ≤ orderAtO W (f + g) ∧
    (orderAtO W f ≠ orderAtO W g →
      orderAtO W (f + g) = min (orderAtO W f) (orderAtO W g)) := by
  have hf := profileOrder f
  have hg := profileOrder g
  have hs := profileOrder (f + g)
  rw [profileAdd] at hs
  constructor
  · have := natDegree_add_le (profile f) (profile g)
    omega
  intro h
  rcases lt_or_gt_of_ne (show (profile f).natDegree ≠ (profile g).natDegree by omega) with l | l
  · rw [natDegree_add_eq_right_of_natDegree_lt l] at hs
    omega
  · rw [natDegree_add_eq_left_of_natDegree_lt l] at hs
    omega

/-- Use the degree bound for the odd case and the square for the even case. -/
private theorem normZero (f : W.CoordinateRing) : Algebra.norm F[X] f = 0 ↔ f = 0 := by
  constructor
  · obtain ⟨p, q, rfl⟩ := exists_smul_basis_eq f
    by_cases hq : q = 0
    · rw [hq, normFormula, zero_mul, zero_mul, mul_zero, zero_mul, sub_zero, sub_zero]
      intro h
      by_cases hp : p = 0
      · rw [hp, zero_smul, zero_smul, add_zero]
      have he := leadingCoeff_ne_zero.mpr hp
      have hh := mul_ne_zero he he
      exact (leadingCoeff_ne_zero.mp ((leadingCoeff_mul' hh).symm ▸ hh) h).elim
    intro h
    have hd := normDegree (W := W) p hq
    rw [h, natDegree_zero] at hd
    omega
  rintro rfl
  have h := normFormula (W := W) 0 0
  simpa using h

/-- Use the two nonzero leading coefficients of the norms to control the product. -/
private theorem productOrder {f g : W.CoordinateRing} (hf : f ≠ 0) (hg : g ≠ 0) :
    f * g ≠ 0 ∧ orderAtO W (f * g) = orderAtO W f + orderAtO W g := by
  have h := mul_ne_zero (leadingCoeff_ne_zero.mpr ((normZero f).not.mpr hf))
    (leadingCoeff_ne_zero.mpr ((normZero g).not.mpr hg))
  constructor
  · apply (normZero _).not.mp
    rw [map_mul]
    apply leadingCoeff_ne_zero.mp
    rwa [leadingCoeff_mul' h]
  · rw [orderAtO, map_mul, natDegree_mul' h, Nat.cast_add, neg_add]
    rfl

/-- Translate signed orders into multiplicative values, assigning zero its own value. -/
private noncomputable def coordVal (W : WeierstrassCurve.Affine F) :
    Valuation W.CoordinateRing ℤᵐ⁰ := by
  classical
  refine { toFun := fun f ↦ if f = 0 then 0 else exp (-orderAtO W f)
           map_zero' := ite_eq_left rfl
           map_one' := by simp [orderAtO_one]
           map_mul' := ?_
           map_add_le_max' := ?_ }
  · intro f g
    by_cases hf : f = 0
    · simp [hf]
    by_cases hg : g = 0
    · simp [hg]
    obtain ⟨hne, he⟩ := productOrder hf hg
    rw [ite_eq_right hne, ite_eq_right hf, ite_eq_right hg, he, neg_add, exp_add]
  intro f g
  by_cases hf : f = 0
  · simp [hf]
  by_cases hg : g = 0
  · simp [hg]
  by_cases hs : f + g = 0
  · rw [ite_eq_left hs]
    exact zero_le
  rw [ite_eq_right hs, ite_eq_right hf, ite_eq_right hg, le_max_iff, exp_le_exp, exp_le_exp]
  have := (sumOrder f g).1
  omega

variable {K : Type*} [Field K]

private theorem nonposValue {a : ℤᵐ⁰} (h : a ≤ 1) (ha : a ≠ 0) :
    ∃ n : ℕ, a = exp (-(n : ℤ)) := by
  have he := exp_log ha
  have hl : log a ≤ 0 := exp_le_one_iff.mp (he.trans_le h)
  exact ⟨(-log a).toNat, by rw [Int.toNat_of_nonneg (neg_nonneg.mpr hl), neg_neg, he]⟩

/-- A generator is an element with greatest value in the ideal. -/
private theorem principal (v : Valuation K ℤᵐ⁰) : IsPrincipalIdealRing v.valuationSubring := by
  classical
  constructor
  intro I
  have largest : ∃ a ∈ I, ∀ b ∈ I, v (b : K) ≤ v (a : K) := by
    by_cases h : ∃ n : ℕ, ∃ a ∈ I, v (a : K) = exp (-(n : ℤ))
    · obtain ⟨a, ha, he⟩ := Nat.find_spec h
      refine ⟨a, ha, fun b hb ↦ ?_⟩
      rcases eq_or_ne (v (b : K)) 0 with e | e
      · rw [e]; exact zero_le
      obtain ⟨m, hm⟩ := nonposValue b.property e
      rw [he, hm, exp_le_exp, neg_le_neg_iff, Nat.cast_le]
      exact Nat.find_min' h ⟨b, hb, hm⟩
    refine ⟨0, I.zero_mem, fun b hb ↦ ?_⟩
    rcases eq_or_ne (v (b : K)) 0 with e | e
    · rw [e]; exact zero_le
    obtain ⟨m, hm⟩ := nonposValue b.property e
    exact (h ⟨m, b, hb, hm⟩).elim
  obtain ⟨a, ha, h⟩ := largest
  refine ⟨a, ?_⟩
  rw [Ideal.submodule_span_eq]
  exact le_antisymm (fun b hb ↦ Ideal.mem_span_singleton.mpr
    ((Valuation.valuationSubring.integers v).dvd_of_le (h b hb)))
    ((Ideal.span_singleton_le_iff_mem _).mpr ha)

/-- The strict bound defining the maximal ideal is the weak bound for divisibility by `t`.

The step from `exp (-1)` to one has no intermediate value in this group. -/
private theorem localRing (v : Valuation K ℤᵐ⁰) {t : K} (ht : v t = exp (-1 : ℤ)) :
    IsDiscreteValuationRing v.valuationSubring ∧
    ∃ h : t ∈ v.valuationSubring, v t = exp (-1 : ℤ) ∧
      IsLocalRing.maximalIdeal v.valuationSubring = Ideal.span {⟨t, h⟩} := by
  have ht' : t ∈ v.valuationSubring := by rw [v.mem_valuationSubring_iff, ht, exp_le_one_iff]; omega
  let a : v.valuationSubring := ⟨t, ht'⟩
  have he : IsLocalRing.maximalIdeal v.valuationSubring = Ideal.span {a} := by
    ext b
    rw [Valuation.mem_maximalIdeal_iff K v, Ideal.mem_span_singleton,
      (Valuation.valuationSubring.integers v).dvd_iff_le]
    change v (b : K) < 1 ↔ v (b : K) ≤ v t
    rw [ht]
    rcases eq_or_ne (v (b : K)) 0 with h | h
    · rw [h]; exact iff_of_true zero_lt_one zero_le
    rw [← exp_log h, exp_lt_one_iff, exp_le_exp]
    omega
  have := principal v
  refine ⟨{ not_a_field' := ?_ }, ht', ht, he⟩
  rw [he, Ne, Ideal.span_singleton_eq_bot]
  intro h
  have h0 : t = 0 := congrArg Subtype.val h
  exact exp_ne_zero (ht.symm.trans (h0 ▸ v.map_zero))

/-- Lift constants to the valuation ring, then reduce them to the residue field. -/
private theorem residueIso (v : Valuation K ℤᵐ⁰) (i : F →+* K)
    (hc : ∀ c : F, v (i c) ≤ 1)
    (reduce : ∀ z : K, z ∈ v.valuationSubring → ∃ c : F, v (z - i c) < 1) :
    Nonempty (IsLocalRing.ResidueField v.valuationSubring ≃+* F) := by
  let j : F →+* v.valuationSubring := i.codRestrict v.valuationSubring hc
  let r := IsLocalRing.residue v.valuationSubring
  have inj : Function.Injective (r.comp j) := by
    intro a b e
    apply sub_eq_zero.mp
    apply (map_eq_zero (r.comp j)).mp
    rw [map_sub, e, sub_self]
  refine ⟨(RingEquiv.ofBijective (r.comp j) ⟨inj, ?_⟩).symm⟩
  intro z
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective z
  obtain ⟨c, he⟩ := reduce a a.property
  use c
  change r (j c) = r a
  rw [eq_comm, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
    Valuation.mem_maximalIdeal_iff K v]
  exact he

private theorem profileSub (f g : W.CoordinateRing) : profile (f - g) = profile f - profile g := by
  rw [eq_sub_iff_add_eq, ← profileAdd, sub_add_cancel]

/-- Nonzero coordinate functions have a nonzero leading coefficient, even at degree zero. -/
private theorem leadNe {f : W.CoordinateRing} (hf : f ≠ 0) : leadCoeffO f ≠ 0 :=
  leadingCoeff_ne_zero.mpr (profileNe hf)

/-- Multiplication of the signed representatives is exact at the common top degree. -/
private theorem topProduct {f g : W.CoordinateRing} (hf : leadCoeffO f ≠ 0)
    (hg : leadCoeffO g ≠ 0) : leadCoeffO (f * g) = leadCoeffO f * leadCoeffO g := by
  obtain ⟨p, q, rfl⟩ := exists_smul_basis_eq f
  obtain ⟨r, s, rfl⟩ := exists_smul_basis_eq g
  rw [leadCoeffO_smul_basis] at hf hg
  have h := mul_ne_zero hf hg
  rw [smul_basis_mul, leadCoeffO_smul_basis, leadCoeffO_smul_basis, leadCoeffO_smul_basis,
    leadForm_mul, ← leadingCoeff_mul' h]
  by_cases hq : q = 0
  · rw [hq, zero_mul, map_zero, zero_mul, add_zero]
  by_cases hs : s = 0
  · rw [hs, mul_zero, map_zero, zero_mul, add_zero]
  apply leadingCoeff_add_of_degree_lt'
  apply degree_lt_degree
  rw [natDegree_mul' h, formDegree p hq, formDegree r hs]
  refine natDegree_mul_le.trans_lt ?_
  rw [natDegree_expand]
  have h1 := natDegree_mul_le (p := q) (q := s)
  have h2 := natDegree_lowerTerms (W := W)
  omega

private theorem leadPower (a : W.CoordinateRing) (ha : leadCoeffO a = 1) (n : ℕ) :
    leadCoeffO (a ^ n) = 1 := by
  induction n with
  | zero => rw [pow_zero, ← map_one (algebraMap F _), leadCoeffO_algebraMap]
  | succ n ih =>
    rw [pow_succ, topProduct (ih ▸ one_ne_zero) (ha ▸ one_ne_zero), ih, ha, one_mul]

/-- A power with leading coefficient one cannot vanish, including the zeroth power. -/
private theorem powerNe (a : W.CoordinateRing) (ha : leadCoeffO a = 1) (n : ℕ) : a ^ n ≠ 0 := by
  intro h
  have hl := leadPower a ha n
  rw [h, ← map_zero (algebraMap F W.CoordinateRing), leadCoeffO_algebraMap] at hl
  exact zero_ne_one hl

/-- The even monomial representing `x` is monic. -/
private theorem leadX (W : WeierstrassCurve.Affine F) : leadCoeffO (XClass W 0) = 1 := by
  have h : XClass W 0 = (X : F[X]) • (1 : W.CoordinateRing) + (0 : F[X]) • mk W X := by
    rw [XClass, map_zero, sub_zero, zero_smul, add_zero, smul, mul_one]
  rw [h, leadCoeffO_smul_basis, leadForm, expand_X, map_zero, mul_zero, sub_zero,
    leadingCoeff_X_pow]

/-- The minus sign in the odd part makes `-y`, not `y`, the monic choice. -/
private theorem leadNegY (W : WeierstrassCurve.Affine F) : leadCoeffO (-YClass W 0) = 1 := by
  have h : -YClass W 0 = (0 : F[X]) • (1 : W.CoordinateRing) + (-1 : F[X]) • mk W X := by
    rw [yZero, zero_smul, zero_add, neg_smul, one_smul]
  rw [h, leadCoeffO_smul_basis, leadForm, map_zero, map_neg, map_one, mul_neg, mul_one,
    sub_neg_eq_add, zero_add, leadingCoeff_X_pow]

section

variable {i : W.CoordinateRing →+* K} {v : Valuation K ℤᵐ⁰}
variable (hv : ∀ f : W.CoordinateRing, f ≠ 0 → v (i f) = exp (-orderAtO W f))
include hv

private theorem valConst {c : F} (hc : c ≠ 0) :
    v (i (algebraMap F W.CoordinateRing c)) = 1 := by
  have ho := (basisOrder W (C c) 0).2.1 rfl
  rw [zero_smul, add_zero, Algebra.smul_def, mul_one, natDegree_C, Nat.cast_zero, mul_zero] at ho
  rw [hv _ ((map_ne_zero (algebraMap F W.CoordinateRing)).mpr hc), ← exp_zero (M := ℤ)]
  exact congrArg exp ho

private theorem valX : v (i (XClass W 0)) = exp (2 : ℤ) := by
  have h := powerNe _ (leadX W) 1
  rw [pow_one] at h
  have e := (basisOrder W X 0).2.1 rfl
  rw [zero_smul, add_zero, smul, mul_one, natDegree_X, Nat.cast_one, mul_one] at e
  rw [hv _ h, XClass, map_zero, sub_zero, e]

private theorem valY : v (i (YClass W 0)) = exp (3 : ℤ) := by
  have h := powerNe _ (leadNegY W) 1
  rw [pow_one, neg_ne_zero] at h
  have e := (basisOrder W 0 1).2.2.1 one_ne_zero
  rw [zero_smul, zero_add, one_smul, natDegree_zero, natDegree_one, Nat.cast_zero, mul_zero,
    zero_add, max_eq_right (by decide)] at e
  rw [hv _ h, e]

/-- Equal values and equal leading coefficients force a strict drop on subtraction. -/
private theorem cancelValue {f g : W.CoordinateRing} (hf : f ≠ 0) (hg : g ≠ 0)
    (he : v (i f) = v (i g)) (hl : leadCoeffO f = leadCoeffO g) :
    v (i (f - g)) < v (i g) := by
  rw [hv _ hf, hv _ hg, profileOrder, profileOrder, exp_inj, Nat.cast_inj] at he
  rw [hv _ hg, profileOrder]
  by_cases hz : f - g = 0
  · rw [hz, map_zero, map_zero]; exact exp_pos
  have hd : (profile f).degree = (profile g).degree := by
    rw [degree_eq_natDegree (profileNe hf), degree_eq_natDegree (profileNe hg), he]
  have h := degree_sub_lt_right hd (profileNe hg) hl
  rw [← profileSub, degree_eq_natDegree (profileNe hz), degree_eq_natDegree (profileNe hg),
    Nat.cast_lt] at h
  rw [hv _ hz, profileOrder, exp_lt_exp, Nat.cast_lt]
  exact h

/-- Read the residue of a quotient from the ratio of its leading coefficients. -/
private theorem ratio {f g : W.CoordinateRing} {c : F} (hf : f ≠ 0) (hg : g ≠ 0)
    (he : v (i f) = v (i g)) (hl : leadCoeffO f = c * leadCoeffO g) :
    v (i f / i g - i (algebraMap F W.CoordinateRing c)) < 1 := by
  have hc : c ≠ 0 := fun h ↦ leadNe hf (by rw [hl, h, zero_mul])
  have hcg := (productOrder ((map_ne_zero (algebraMap F W.CoordinateRing)).mpr hc) hg).1
  have ec : v (i (algebraMap F W.CoordinateRing c * g)) = v (i g) := by
    rw [map_mul, map_mul, valConst hv hc, one_mul]
  have h := cancelValue hv hf hcg (he.trans ec.symm) (by
    rw [topProduct (by rwa [leadCoeffO_algebraMap]) (leadNe hg), leadCoeffO_algebraMap, hl])
  rw [ec, map_sub, map_mul] at h
  have hp : 0 < v (i g) := by rw [hv _ hg]; exact exp_pos
  rw [div_sub' (v.ne_zero_iff.mp hp.ne'), v.map_div, div_lt_one₀ hp, mul_comm (i g)]
  exact h

/-- For pole degree `n`, compare `f x^n` and `(-y)^n` at their common pole degree `3n`. -/
private theorem normalizeValue {f : W.CoordinateRing} (hf : f ≠ 0) :
    v (i f * (-i (XClass W 0) / i (YClass W 0)) ^ (-orderAtO W f) -
      i (algebraMap F W.CoordinateRing (leadCoeffO f))) < 1 := by
  let n := (profile f).natDegree
  have hn : -orderAtO W f = (n : ℤ) := profileOrder f
  have hx := powerNe _ (leadX W) n
  have hy := powerNe _ (leadNegY W) n
  have he : v (i (f * XClass W 0 ^ n)) = v (i ((-YClass W 0) ^ n)) := by
    rw [map_mul, map_mul, hv _ hf, hn, map_pow, map_pow, map_pow, map_pow, map_neg,
      v.map_neg, valX hv, valY hv, ← exp_nsmul, ← exp_nsmul, ← exp_add, exp_inj,
      nsmul_eq_mul, nsmul_eq_mul]
    omega
  have h := ratio hv (productOrder hf hx).1 hy he
    (c := leadCoeffO f) (by
      rw [topProduct (leadNe hf) (leadNe hx), leadPower _ (leadX W), leadPower _ (leadNegY W)])
  rw [map_mul, map_pow, map_pow, map_neg, mul_div_assoc, ← div_pow, div_neg, ← neg_div] at h
  rw [hn, zpow_natCast]
  exact h

/-- Divide the integral normalization by its nonzero residue to obtain a principal unit. -/
private theorem factorValue {f : W.CoordinateRing} (hf : f ≠ 0) :
    ∃ u : K, v (u - 1) < 1 ∧ i f = i (algebraMap F W.CoordinateRing (leadCoeffO f)) *
      (-i (XClass W 0) / i (YClass W 0)) ^ orderAtO W f * u := by
  let t := -i (XClass W 0) / i (YClass W 0)
  let c := i (algebraMap F W.CoordinateRing (leadCoeffO f))
  have hc : v c = 1 := valConst hv (leadNe hf)
  have hc0 : c ≠ 0 := v.ne_zero_iff.mp (hc ▸ one_ne_zero)
  have ht : t ≠ 0 := by
    apply v.ne_zero_iff.mp
    unfold t
    rw [v.map_div, v.map_neg, valX hv, valY hv, ← exp_sub]
    exact exp_ne_zero
  refine ⟨i f * t ^ (-orderAtO W f) / c, ?_, ?_⟩
  · rw [div_sub_one hc0, v.map_div, hc, div_one]
    exact normalizeValue hv hf
  change i f = c * t ^ orderAtO W f * _
  rw [mul_comm c, mul_assoc, mul_div_cancel₀ _ hc0, mul_left_comm, ← zpow_add₀ ht,
    add_neg_cancel, zpow_zero, mul_one]

end

/-- Every element of the valuation ring reduces to a constant modulo the maximal ideal. -/
private theorem reduction [Algebra W.CoordinateRing K] [IsFractionRing W.CoordinateRing K]
    {v : Valuation K ℤᵐ⁰} (hv : ∀ f : W.CoordinateRing, f ≠ 0 →
      v (algebraMap W.CoordinateRing K f) = exp (-orderAtO W f))
    (z : K) (hz : z ∈ v.valuationSubring) :
    ∃ c : F, v (z - algebraMap W.CoordinateRing K (algebraMap F W.CoordinateRing c)) < 1 := by
  rcases lt_or_eq_of_le ((v.mem_valuationSubring_iff z).mp hz) with h | h
  · exact ⟨0, by rw [map_zero, map_zero, sub_zero]; exact h⟩
  obtain ⟨f, g, hg, rfl⟩ := IsFractionRing.div_surjective W.CoordinateRing z
  have hg' := nonZeroDivisors.ne_zero hg
  have hf : f ≠ 0 := by
    intro e
    simp [e] at h
  have hn : v (algebraMap W.CoordinateRing K g) ≠ 0 := by rw [hv _ hg']; exact exp_ne_zero
  rw [v.map_div, div_eq_iff hn, one_mul] at h
  exact ⟨leadCoeffO f / leadCoeffO g, ratio hv hf hg' h (div_mul_cancel₀ _ (leadNe hg')).symm⟩

/-- A pole at `x` separates the values of the monomials with nonzero coefficient.

The support restriction makes triviality on nonzero constants sufficient. -/
private theorem polyValue (w : Valuation K ℤᵐ⁰) (j : F[X] →+* K)
    (hc : ∀ c : F, c ≠ 0 → w (j (C c)) = 1) (hx : 1 < w (j X))
    {p : F[X]} (hp : p ≠ 0) : w (j p) = w (j X) ^ p.natDegree := by
  have hj := natDegree_mem_support_of_ne_zero hp
  have term (k : ℕ) (hk : k ∈ p.support) :
      w (j (C (p.coeff k) * X ^ k)) = w (j X) ^ k := by
    rw [map_mul, map_mul, hc _ (mem_support_iff.mp hk), one_mul, map_pow, map_pow]
  conv_lhs => rw [p.as_sum_support_C_mul_X_pow, map_sum]
  refine (w.map_sum_eq_of_lt hj ?_).trans (term _ hj)
  intro k hk
  rw [Finset.mem_sdiff, Finset.mem_singleton] at hk
  rw [term k hk.1, term _ hj]
  exact pow_lt_pow_right₀ hx (lt_of_le_of_ne (le_natDegree_of_mem_supp _ hk.1) hk.2)

/-- In `y^2 + b y = a`, the cubic size of `a` forces `y` to have larger value than `x`. -/
private theorem yValue (w : Valuation K ℤᵐ⁰) {a b x y : K} (hx : 1 < w x)
    (ha : w a = w x ^ 3) (hb : w b ≤ w x) (he : y ^ 2 + b * y = a) :
    w y ^ 2 = w x ^ 3 := by
  have hy : w x < w y := by
    by_contra! h
    have hle := w.map_add (y ^ 2) (b * y)
    rw [he, ha, map_pow, map_mul] at hle
    apply (pow_lt_pow_right₀ hx (show 2 < 3 by decide)).not_ge
    refine hle.trans (max_le ?_ ?_) <;> rw [sq]
    · rw [sq]; exact mul_le_mul' h h
    · exact mul_le_mul' hb h
  have hlt : w (b * y) < w (y ^ 2) := by
    rw [map_mul, map_pow, sq]
    exact mul_lt_mul_of_pos_right (hb.trans_lt hy) (zero_lt_one.trans (hx.trans hy))
  have h := w.map_add_eq_of_lt_left hlt
  rw [he, ha, map_pow] at h
  exact h.symm

/-- Extract the common positive scale as `log y - log x`, without taking any field roots. -/
private theorem weights {x y : ℤᵐ⁰} (hx : 1 < x) (he : y ^ 2 = x ^ 3) :
    ∃ m : ℕ, m ≠ 0 ∧ x = exp (2 : ℤ) ^ m ∧ y = exp (3 : ℤ) ^ m := by
  have nx := (zero_lt_one.trans hx).ne'
  have ny : y ≠ 0 := by
    intro h
    exact pow_ne_zero 3 nx (by rw [← he, h, zero_pow two_ne_zero])
  have hpos : 0 < log x := by rwa [lt_log_iff_exp_lt nx, exp_zero]
  have h := congrArg WithZero.log he
  rw [log_pow, log_pow, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.cast_ofNat] at h
  refine ⟨(log y - log x).toNat, by omega, ?_, ?_⟩
  · rw [← exp_nsmul, nsmul_eq_mul]
    exact (exp_log nx).symm.trans (congrArg exp (by omega))
  · rw [← exp_nsmul, nsmul_eq_mul]
    exact (exp_log ny).symm.trans (congrArg exp (by omega))

section

variable (i : W.CoordinateRing →+* K) (w : Valuation K ℤᵐ⁰)
variable (hc : ∀ c : F, c ≠ 0 → w (i (algebraMap F W.CoordinateRing c)) = 1)
variable (hx : 1 < w (i (XClass W 0)))
include hc hx

private theorem xPoly {p : F[X]} (hp : p ≠ 0) :
    w (i (algebraMap F[X] W.CoordinateRing p)) = w (i (XClass W 0)) ^ p.natDegree := by
  rw [XClass, map_zero, sub_zero] at hx ⊢
  exact polyValue w (i.comp (algebraMap F[X] W.CoordinateRing)) hc hx hp

/-- Apply the weight comparison to the quadratic relation in the coordinate ring.

Its right side is monic cubic, while the coefficient of `y` can even vanish identically. -/
private theorem curveWeights : ∃ m : ℕ, m ≠ 0 ∧
    w (i (XClass W 0)) = exp (2 : ℤ) ^ m ∧ w (i (YClass W 0)) = exp (3 : ℤ) ^ m := by
  let a := X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆
  let b := C W.a₁ * X + C W.a₃
  let j := algebraMap F[X] W.CoordinateRing
  have da : a.natDegree = 3 := by
    unfold a
    rw [← one_mul (X ^ 3), ← C_1]
    exact natDegree_cubic one_ne_zero
  have ha : w (i (j a)) = w (i (XClass W 0)) ^ 3 := by
    rw [xPoly i w hc hx (ne_zero_of_natDegree_gt (show 0 < a.natDegree by omega)), da]
  have hb : w (i (j b)) ≤ w (i (XClass W 0)) := by
    by_cases h : b = 0
    · rw [h, map_zero, map_zero, map_zero]; exact zero_le
    rw [xPoly i w hc hx h]
    exact (pow_right_mono₀ hx.le (show b.natDegree ≤ 1 from natDegree_linear_le)).trans
      (pow_one _).le
  apply weights hx
  apply yValue w hx ha hb
  rw [← map_pow, ← map_mul, ← map_add, yZero, sq]
  apply congrArg i
  have eq := smul_basis_mul_Y (W' := W) 0 1
  rw [zero_smul, zero_add, one_smul, one_mul, one_mul, zero_sub, neg_smul,
    Algebra.smul_def, mul_one, Algebra.smul_def] at eq
  exact eq_add_neg_iff_add_eq.mp eq

/-- Extend the weights of the two generators to every nonzero coordinate function. -/
private theorem scaleBasis {m : ℕ} (hm : m ≠ 0)
    (ex : w (i (XClass W 0)) = exp (2 : ℤ) ^ m)
    (ey : w (i (YClass W 0)) = exp (3 : ℤ) ^ m) {f : W.CoordinateRing} (hf : f ≠ 0) :
    w (i f) = exp (-orderAtO W f) ^ m := by
  have ep (p : F[X]) (hp : p ≠ 0) : w (i (algebraMap F[X] W.CoordinateRing p)) =
      exp (2 * (p.natDegree : ℤ)) ^ m := by
    rw [xPoly i w hc hx hp, ex, ← pow_mul, mul_comm m, pow_mul, ← exp_nsmul, nsmul_eq_mul,
      mul_comm (p.natDegree : ℤ)]
  obtain ⟨p, q, rfl⟩ := exists_smul_basis_eq f
  rw [← yZero] at hf ⊢
  obtain ⟨_, hz, hd, _⟩ := basisOrder W p q
  by_cases hq : q = 0
  · have hp : p ≠ 0 := by intro h; simp [h, hq] at hf
    rw [hz hq, hq, zero_smul, add_zero, Algebra.smul_def, mul_one, ep p hp]
  rw [hd hq, map_add]
  have eq : w (i (q • YClass W 0)) = exp (2 * (q.natDegree : ℤ) + 3) ^ m := by
    rw [Algebra.smul_def, map_mul, map_mul, ep q hq, ey, exp_add, mul_pow]
  by_cases hp : p = 0
  · rw [hp, zero_smul, map_zero, zero_add, eq, natDegree_zero, max_eq_right (by omega)]
  rw [Algebra.smul_def, mul_one]
  have hne : w (i (algebraMap F[X] W.CoordinateRing p)) ≠ w (i (q • YClass W 0)) := by
    rw [ep p hp, eq, Ne, pow_left_inj₀ zero_le zero_le hm, exp_inj]
    omega
  rw [w.map_add_of_distinct_val hne, ep p hp, eq]
  have mono : Monotone fun n : ℤ ↦ exp n ^ m :=
    fun _ _ h ↦ pow_le_pow_left₀ zero_le (exp_le_exp.mpr h) _
  exact mono.map_max.symm

end

/-- Every valuation in the specified class is a positive power of the constructed one.

This does not change the valuation ring, and either normalization forces the power to be one. -/
private theorem uniquePlace [Algebra W.CoordinateRing K] [IsFractionRing W.CoordinateRing K]
    -- The reference valuation agrees with `orderAtO` on the coordinate ring.
    {v : Valuation K ℤᵐ⁰} (hv : ∀ f : W.CoordinateRing, f ≠ 0 →
      v (algebraMap W.CoordinateRing K f) = exp (-orderAtO W f))
    (w : Valuation K ℤᵐ⁰)
    -- Every nonzero base-field scalar has value `1`.
    (hc : ∀ c : F, c ≠ 0 → w (algebraMap W.CoordinateRing K (algebraMap F W.CoordinateRing c)) = 1)
    -- The coordinate `x` has a pole.
    (hx : 1 < w (algebraMap W.CoordinateRing K (XClass W 0))) :
    -- Both valuations share the same valuation ring and agree once normalized.
    w.valuationSubring = v.valuationSubring ∧
      (w (algebraMap W.CoordinateRing K (XClass W 0)) = exp (2 : ℤ) → w = v) ∧
      (w (-algebraMap W.CoordinateRing K (XClass W 0) /
        algebraMap W.CoordinateRing K (YClass W 0)) = exp (-1 : ℤ) → w = v) := by
  let i := algebraMap W.CoordinateRing K
  obtain ⟨m, hm, ex, ey⟩ := curveWeights i w hc hx
  have sc (f : W.CoordinateRing) : w (i f) = v (i f) ^ m := by
    by_cases h : f = 0
    · rw [h, map_zero, map_zero, map_zero, zero_pow hm]
    rw [hv _ h, scaleBasis i w hc hx hm ex ey h]
  have all (z : K) : w z = v z ^ m := by
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective W.CoordinateRing z
    rw [w.map_div, v.map_div, sc, sc, div_pow]
  have same (h : m = 1) : w = v := by
    ext z
    rw [all, h, pow_one]
  refine ⟨?_, fun e ↦ same ?_, fun e ↦ same ?_⟩
  · ext z
    rw [w.mem_valuationSubring_iff, v.mem_valuationSubring_iff, all,
      pow_le_one_iff_of_nonneg zero_le hm]
  · rw [ex, ← exp_nsmul, nsmul_eq_mul, exp_inj] at e
    omega
  · rw [w.map_div, w.map_neg, ex, ey, ← div_pow, ← exp_sub, ← exp_nsmul, nsmul_eq_mul,
      exp_inj] at e
    omega

/-- The uniformizer `-x / y` at the point at infinity in the function field. -/
@[expose] noncomputable def uniformizerAtO (W : WeierstrassCurve.Affine F) (K : Type*) [Field K]
    [Algebra W.CoordinateRing K] [IsFractionRing W.CoordinateRing K] : K :=
  -algebraMap W.CoordinateRing K (XClass W 0) /
    algebraMap W.CoordinateRing K (YClass W 0)

/-- The normalized discrete valuation at the point at infinity on the function field. -/
noncomputable def valuationAtO (W : WeierstrassCurve.Affine F) (K : Type*) [Field K]
    [Algebra W.CoordinateRing K] [IsFractionRing W.CoordinateRing K] : Valuation K ℤᵐ⁰ :=
  (coordVal W).extendToLocalization
    (show nonZeroDivisors W.CoordinateRing ≤ (coordVal W).supp.primeCompl by
      intro s h
      change coordVal W s ≠ 0
      simp [coordVal, nonZeroDivisors.ne_zero h])
    K

/-- On nonzero coordinate-ring elements, the valuation at infinity equals `exp (-order)`. -/
theorem valuationAtO_algebraMap (W : WeierstrassCurve.Affine F) (K : Type*) [Field K]
    [Algebra W.CoordinateRing K] [IsFractionRing W.CoordinateRing K]
    {f : W.CoordinateRing}
    -- The element is nonzero.
    (hf : f ≠ 0) :
    -- Its value is the exponential of minus its order at infinity.
    valuationAtO W K (algebraMap W.CoordinateRing K f) = exp (-orderAtO W f) := by
  classical
  simp only [valuationAtO, Valuation.extendToLocalization_apply_map_apply, coordVal]
  simp [hf]

/-- The order of a sum is at least the minimum of the orders of its summands. -/
theorem min_le_orderAtO_add (W : WeierstrassCurve.Affine F) (f g : W.CoordinateRing) :
    -- The order of the sum is at least the smaller of the two orders.
    min (orderAtO W f) (orderAtO W g) ≤ orderAtO W (f + g) :=
  (sumOrder f g).1

/-- When two elements have distinct orders, their sum has the smaller order. -/
theorem orderAtO_add_eq_min (W : WeierstrassCurve.Affine F) {f g : W.CoordinateRing}
    -- The two summands have different orders at infinity.
    (hne : orderAtO W f ≠ orderAtO W g) :
    -- Their sum has the smaller of the two orders.
    orderAtO W (f + g) = min (orderAtO W f) (orderAtO W g) :=
  (sumOrder f g).2 hne

/-- The uniformizer `-x / y` has value `exp (-1)` under the valuation at infinity. -/
theorem valuationAtO_uniformizer (W : WeierstrassCurve.Affine F) (K : Type*) [Field K]
    [Algebra W.CoordinateRing K] [IsFractionRing W.CoordinateRing K] :
    -- The uniformizer has value `exp (-1)`, corresponding to order `1`.
    valuationAtO W K (uniformizerAtO W K) = exp (-1 : ℤ) := by
  have hv : ∀ f : W.CoordinateRing, f ≠ 0 →
      valuationAtO W K (algebraMap W.CoordinateRing K f) = exp (-orderAtO W f) :=
    fun f hf => valuationAtO_algebraMap W K hf
  unfold uniformizerAtO
  rw [(valuationAtO W K).map_div, (valuationAtO W K).map_neg, valX hv, valY hv, ← exp_sub]
  rfl

/-- The valuation ring at infinity is a discrete valuation ring. -/
theorem isDiscreteValuationRing_valuationAtO (W : WeierstrassCurve.Affine F) (K : Type*) [Field K]
    [Algebra W.CoordinateRing K] [IsFractionRing W.CoordinateRing K] :
    -- The valuation subring of the valuation at infinity is a discrete valuation ring.
    IsDiscreteValuationRing (valuationAtO W K).valuationSubring :=
  (localRing (valuationAtO W K) (valuationAtO_uniformizer W K)).1

/-- The maximal ideal of the valuation ring at infinity is generated by `-x / y`. -/
theorem maximalIdeal_valuationAtO (W : WeierstrassCurve.Affine F) (K : Type*) [Field K]
    [Algebra W.CoordinateRing K] [IsFractionRing W.CoordinateRing K] :
    -- The uniformizer lies in the valuation ring and generates its maximal ideal.
    ∃ ht : uniformizerAtO W K ∈ (valuationAtO W K).valuationSubring,
      IsLocalRing.maximalIdeal (valuationAtO W K).valuationSubring =
        Ideal.span {⟨uniformizerAtO W K, ht⟩} := by
  obtain ⟨ht, _, hgen⟩ := (localRing (valuationAtO W K) (valuationAtO_uniformizer W K)).2
  exact ⟨ht, hgen⟩

/-- The residue field of the valuation ring at infinity is isomorphic to the base field `F`. -/
theorem residueFieldEquiv_valuationAtO (W : WeierstrassCurve.Affine F) (K : Type*) [Field K]
    [Algebra W.CoordinateRing K] [IsFractionRing W.CoordinateRing K] :
    -- The residue field is ring-isomorphic to `F`.
    Nonempty (IsLocalRing.ResidueField (valuationAtO W K).valuationSubring ≃+* F) := by
  have hv : ∀ f : W.CoordinateRing, f ≠ 0 →
      valuationAtO W K (algebraMap W.CoordinateRing K f) = exp (-orderAtO W f) :=
    fun f hf => valuationAtO_algebraMap W K hf
  apply residueIso (valuationAtO W K)
    ((algebraMap W.CoordinateRing K).comp (algebraMap F W.CoordinateRing))
  · intro c
    rcases eq_or_ne c 0 with rfl | h
    · rw [map_zero, map_zero]; exact zero_le
    exact (valConst hv h).le
  · exact reduction hv

/-- Every nonzero element factors through its leading coefficient and uniformizer power. -/
theorem exists_leadCoeffO_factor (W : WeierstrassCurve.Affine F) (K : Type*) [Field K]
    [Algebra W.CoordinateRing K] [IsFractionRing W.CoordinateRing K]
    {f : W.CoordinateRing}
    -- The element is nonzero.
    (hf : f ≠ 0) :
    -- A unit congruent to `1` modulo the maximal ideal gives the leading-term factorization.
    ∃ u : K, valuationAtO W K (u - 1) < 1 ∧
      algebraMap W.CoordinateRing K f =
        algebraMap W.CoordinateRing K (algebraMap F W.CoordinateRing (leadCoeffO f)) *
          uniformizerAtO W K ^ orderAtO W f * u := by
  have hv : ∀ g : W.CoordinateRing, g ≠ 0 →
      valuationAtO W K (algebraMap W.CoordinateRing K g) = exp (-orderAtO W g) :=
    fun g hg => valuationAtO_algebraMap W K hg
  exact factorValue hv hf

/-- Any valuation trivial on `F` with a pole at `x` has the same valuation ring as at infinity. -/
theorem valuationSubring_eq_of_pole_at_x (W : WeierstrassCurve.Affine F) (K : Type*) [Field K]
    [Algebra W.CoordinateRing K] [IsFractionRing W.CoordinateRing K]
    (v : Valuation K ℤᵐ⁰)
    -- Every nonzero scalar in `F` has value `1`.
    (hF : ∀ c : F, c ≠ 0 → v (algebraMap W.CoordinateRing K (algebraMap F W.CoordinateRing c)) = 1)
    -- The coordinate `x` has a pole, i.e., value strictly greater than `1`.
    (hx : 1 < v (algebraMap W.CoordinateRing K (XClass W 0))) :
    -- The valuation shares the valuation ring at infinity.
    v.valuationSubring = (valuationAtO W K).valuationSubring := by
  have hv : ∀ g : W.CoordinateRing, g ≠ 0 →
      valuationAtO W K (algebraMap W.CoordinateRing K g) = exp (-orderAtO W g) :=
    fun g hg => valuationAtO_algebraMap W K hg
  exact (uniquePlace hv v hF hx).1

/-- Any valuation trivial on `F` with a pole at `x` and uniformizer value `exp (-1)` is unique. -/
theorem eq_valuationAtO_of_uniformizer (W : WeierstrassCurve.Affine F) (K : Type*) [Field K]
    [Algebra W.CoordinateRing K] [IsFractionRing W.CoordinateRing K]
    (v : Valuation K ℤᵐ⁰)
    -- Every nonzero scalar in `F` has value `1`.
    (hF : ∀ c : F, c ≠ 0 → v (algebraMap W.CoordinateRing K (algebraMap F W.CoordinateRing c)) = 1)
    -- The coordinate `x` has a pole, i.e., value strictly greater than `1`.
    (hx : 1 < v (algebraMap W.CoordinateRing K (XClass W 0)))
    -- The valuation is normalized so the uniformizer `-x / y` has value `exp (-1)`.
    (ht : v (uniformizerAtO W K) = exp (-1 : ℤ)) :
    -- The valuation equals the normalized valuation at infinity.
    v = valuationAtO W K := by
  have hv : ∀ g : W.CoordinateRing, g ≠ 0 →
      valuationAtO W K (algebraMap W.CoordinateRing K g) = exp (-orderAtO W g) :=
    fun g hg => valuationAtO_algebraMap W K hg
  exact (uniquePlace hv v hF hx).2.2 ht

end EthLib.Cryptography.Miller
