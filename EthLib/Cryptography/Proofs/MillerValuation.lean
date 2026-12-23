module

public import EthLib.Cryptography.Proofs.MillerOrder
public import EthLib.Cryptography.Proofs.MillerUnique
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Valuation.Discrete.Basic

/-!
# Proofs: the normalized discrete valuation at `O` on a Weierstrass curve

EthLib's order at `O` extends to a normalized discrete valuation of the function field.

It is the only `ℤᵐ⁰` valuation trivial on `F` with a pole at `x` and `exp (-1)` at `-x / y`.

The order at `O` has these properties ([Silverman][silverman], IV.1), so it is this valuation.

Its valuation ring is a discrete valuation ring with uniformizer `-x / y` and residue field `F`.

[silverman]: https://doi.org/10.1007/978-0-387-09494-6
-/

public section

namespace EthLib.Cryptography.Miller

open Polynomial WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing WithZero
open scoped WithZero nonZeroDivisors

variable {F : Type*} [Field F] {W : WeierstrassCurve.Affine F}

/-- The class used in the divisor formulas agrees with the second basis vector. -/
private theorem yClass_zero (W : WeierstrassCurve.Affine F) : YClass W 0 = mk W X := by
  rw [YClass, map_zero, sub_zero]

/-- The determinant in the basis `1, y` separates a square, a cubic term and a cross term. -/
private theorem norm_basis (p q : F[X]) :
    Algebra.norm F[X] (p • (1 : W.CoordinateRing) + q • mk W X) =
      p * p - q * q * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) -
        p * q * (C W.a₁ * X + C W.a₃) := by
  rw [norm_smul_basis]
  ring

private theorem natDegree_mul_self (p : F[X]) : (p * p).natDegree = 2 * p.natDegree := by
  rw [← sq, natDegree_pow]

private theorem natDegree_norm_smul_one (p : F[X]) :
    (Algebra.norm F[X] (p • (1 : W.CoordinateRing) + (0 : F[X]) • mk W X)).natDegree =
      2 * p.natDegree := by
  rw [norm_basis, zero_mul, zero_mul, mul_zero, zero_mul, sub_zero, sub_zero, natDegree_mul_self]

/-- The mixed term is strictly below the larger of the two pure terms.

The latter have different degrees, even if `p` is zero. -/
private theorem natDegree_norm_basis (p : F[X]) {q : F[X]} (hq : q ≠ 0) :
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
    rw [natDegree_mul' (mul_ne_zero (by rwa [leadingCoeff_mul' hqq]) ha), natDegree_mul_self, da]
  have d : (p * p - q * q * a).natDegree = max (2 * p.natDegree) (2 * q.natDegree + 3) := by
    have hp := natDegree_mul_self p
    rcases lt_or_gt_of_ne (show (p * p).natDegree ≠ (q * q * a).natDegree by omega) with l | l
    · rw [natDegree_sub_eq_right_of_natDegree_lt l]; omega
    · rw [natDegree_sub_eq_left_of_natDegree_lt l]; omega
  rw [norm_basis, natDegree_sub_eq_left_of_natDegree_lt, d]
  rw [d]
  refine natDegree_mul_le.trans_lt ?_
  have h1 := natDegree_mul_le (p := p) (q := q)
  have h2 : (C W.a₁ * X + C W.a₃).natDegree ≤ 1 := natDegree_linear_le
  omega

/-- The even part `p(T^2)` and the odd part `T^3 q(T^2)` cannot cancel at the top degree.

No order on the field, nor any restriction on its characteristic, enters this comparison. -/
private theorem natDegree_leadForm (p : F[X]) {q : F[X]} (hq : q ≠ 0) :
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

/-- Recover the pole degree from the two basis coordinates.

For `q = 0` the odd part is absent, not a term of degree three. -/
private theorem orderAtO_basis (W : WeierstrassCurve.Affine F) (p q : F[X]) :
    let o := orderAtO W (p • (1 : W.CoordinateRing) + q • YClass W 0)
    let a := 2 * (p.natDegree : ℤ)
    let b := 2 * (q.natDegree : ℤ) + 3
    (-o) = ((leadForm p q).natDegree : ℤ) ∧ (q = 0 → -o = a) ∧ (q ≠ 0 → -o = max a b) := by
  dsimp only
  rw [orderAtO, yClass_zero]
  by_cases hq : q = 0
  · subst q
    rw [natDegree_norm_smul_one, leadForm, map_zero, mul_zero, sub_zero, natDegree_expand]
    simp only [ne_eq, not_true_eq_false, false_implies, true_implies, and_true, neg_neg,
      Nat.cast_mul, Nat.cast_ofNat]
    exact mul_comm ..
  rw [natDegree_norm_basis p hq, natDegree_leadForm p hq]
  simp only [hq, ne_eq, not_false_eq_true, false_implies, true_implies, true_and, neg_neg]
  omega

/-- The additive polynomial representative of a coordinate function.

Its leading coefficient is the one at `O`, but multiplication need not preserve its lower terms. -/
private noncomputable def leadPoly (f : W.CoordinateRing) : F[X] :=
  leadForm ((CoordinateRing.basis W).repr f 0) ((CoordinateRing.basis W).repr f 1)

/-- The two definitions of pole degree agree even on the zero element. -/
private theorem natDegree_leadPoly (f : W.CoordinateRing) :
    -orderAtO W f = ((leadPoly f).natDegree : ℤ) := by
  obtain ⟨p, q, rfl⟩ := exists_smul_basis_eq f
  rw [leadPoly, (repr_smul_basis p q).1, (repr_smul_basis p q).2, ← (orderAtO_basis W p q).1,
    yClass_zero]

/-- The odd coefficients detect a nonzero second coordinate; otherwise expansion is injective. -/
private theorem leadPoly_ne_zero {f : W.CoordinateRing} (hf : f ≠ 0) : leadPoly f ≠ 0 := by
  obtain ⟨p, q, rfl⟩ := exists_smul_basis_eq f
  rw [leadPoly, (repr_smul_basis p q).1, (repr_smul_basis p q).2]
  by_cases hq : q = 0
  · rw [hq, leadForm, map_zero, mul_zero, sub_zero, expand_ne_zero two_pos]
    intro hp
    simp [hp, hq] at hf
  exact ne_zero_of_natDegree_gt
    (show 0 < (leadForm p q).natDegree by rw [natDegree_leadForm p hq]; omega)

private theorem leadPoly_add (f g : W.CoordinateRing) :
    leadPoly (f + g) = leadPoly f + leadPoly g := by
  simp only [leadPoly, map_add, Finsupp.add_apply, leadForm, mul_add]
  exact add_sub_add_comm ..

/-- The order of a sum is at least the smaller order, and equals it when the orders differ.

This argument uses natural degrees, so it also covers zero summands before making a valuation. -/
private theorem orderAtO_add_bounds (f g : W.CoordinateRing) :
    min (orderAtO W f) (orderAtO W g) ≤ orderAtO W (f + g) ∧
    (orderAtO W f ≠ orderAtO W g →
      orderAtO W (f + g) = min (orderAtO W f) (orderAtO W g)) := by
  have hf := natDegree_leadPoly f
  have hg := natDegree_leadPoly g
  have hs := natDegree_leadPoly (f + g)
  rw [leadPoly_add] at hs
  constructor
  · have := natDegree_add_le (leadPoly f) (leadPoly g)
    omega
  intro h
  rcases lt_or_gt_of_ne (show (leadPoly f).natDegree ≠ (leadPoly g).natDegree by omega) with l | l
  · rw [natDegree_add_eq_right_of_natDegree_lt l] at hs
    omega
  · rw [natDegree_add_eq_left_of_natDegree_lt l] at hs
    omega

/-- Translate signed orders into multiplicative values, assigning zero its own value. -/
private noncomputable def coordValuation (W : WeierstrassCurve.Affine F) :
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
    rw [ite_eq_right (mul_ne_zero hf hg), ite_eq_right hf, ite_eq_right hg, orderAtO_mul hf hg,
      neg_add, exp_add]
  intro f g
  by_cases hf : f = 0
  · simp [hf]
  by_cases hg : g = 0
  · simp [hg]
  by_cases hs : f + g = 0
  · rw [ite_eq_left hs]
    exact zero_le
  rw [ite_eq_right hs, ite_eq_right hf, ite_eq_right hg, le_max_iff, exp_le_exp, exp_le_exp]
  have := (orderAtO_add_bounds f g).1
  omega

variable {K : Type*} [Field K]

/-- The strict bound defining the maximal ideal is the weak bound for divisibility by `t`.

The step from `exp (-1)` to `1` has no intermediate value in this group. -/
private theorem maximalIdeal_of_val (v : Valuation K ℤᵐ⁰) {t : K} (ht : v t = exp (-1 : ℤ)) :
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
  have h0 : v t ≠ 0 := by rw [ht]; exact exp_ne_zero
  -- A value other than `1` makes the value group nontrivial, and every subgroup of `ℤ` is cyclic.
  have : Nontrivial v.valueGroup := by
    refine ⟨⟨⟨Units.mk0 (v t) h0, MonoidWithZeroHom.mem_valueGroup _ ⟨t, rfl⟩⟩, 1, ?_⟩⟩
    intro h
    have h1 := congrArg (fun u : v.valueGroup ↦ ((u : ℤᵐ⁰ˣ) : ℤᵐ⁰)) h
    simp only [Units.val_mk0, OneMemClass.coe_one, Units.val_one] at h1
    rw [ht] at h1
    exact absurd h1 (by decide)
  exact ⟨inferInstance, ht', ht, he⟩

/-- Constants fill the residue field bijectively if each integral element reduces to a constant. -/
private theorem bijective_residue_of_reduce (v : Valuation K ℤᵐ⁰) (i : F →+* K)
    (hc : ∀ c : F, i c ∈ v.valuationSubring)
    (reduce : ∀ z : K, z ∈ v.valuationSubring → ∃ c : F, v (z - i c) < 1) :
    Function.Bijective fun c : F ↦ IsLocalRing.residue v.valuationSubring ⟨i c, hc c⟩ := by
  let j : F →+* v.valuationSubring := i.codRestrict v.valuationSubring hc
  let r := IsLocalRing.residue v.valuationSubring
  have inj : Function.Injective (r.comp j) := by
    intro a b e
    apply sub_eq_zero.mp
    apply (map_eq_zero (r.comp j)).mp
    rw [map_sub, e, sub_self]
  refine ⟨inj, ?_⟩
  intro z
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective z
  obtain ⟨c, he⟩ := reduce a a.property
  use c
  change r (j c) = r a
  rw [eq_comm, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
    Valuation.mem_maximalIdeal_iff K v]
  exact he

private theorem leadPoly_sub (f g : W.CoordinateRing) :
    leadPoly (f - g) = leadPoly f - leadPoly g := by
  rw [eq_sub_iff_add_eq, ← leadPoly_add, sub_add_cancel]

/-- Nonzero coordinate functions have a nonzero leading coefficient, even at degree zero. -/
private theorem leadCoeffO_ne_zero {f : W.CoordinateRing} (hf : f ≠ 0) : leadCoeffO f ≠ 0 :=
  leadingCoeff_ne_zero.mpr (leadPoly_ne_zero hf)

private theorem leadCoeffO_pow_one (a : W.CoordinateRing) (ha : leadCoeffO a = 1) (n : ℕ) :
    leadCoeffO (a ^ n) = 1 := by
  induction n with
  | zero => rw [pow_zero, ← map_one (algebraMap F _), leadCoeffO_algebraMap]
  | succ n ih =>
    rw [pow_succ, leadCoeffO_mul, ih, ha, one_mul]

/-- The even monomial representing `x` is monic. -/
private theorem leadCoeffO_XClass_zero (W : WeierstrassCurve.Affine F) :
    leadCoeffO (XClass W 0) = 1 := by
  have h : XClass W 0 = (X : F[X]) • (1 : W.CoordinateRing) + (0 : F[X]) • mk W X := by
    rw [XClass, map_zero, sub_zero, zero_smul, add_zero, smul, mul_one]
  rw [h, leadCoeffO_smul_basis, leadForm, expand_X, map_zero, mul_zero, sub_zero,
    leadingCoeff_X_pow]

/-- The minus sign in the odd part makes `-y`, not `y`, the monic choice. -/
private theorem leadCoeffO_neg_YClass_zero (W : WeierstrassCurve.Affine F) :
    leadCoeffO (-YClass W 0) = 1 := by
  have h : -YClass W 0 = (0 : F[X]) • (1 : W.CoordinateRing) + (-1 : F[X]) • mk W X := by
    rw [yClass_zero, zero_smul, zero_add, neg_smul, one_smul]
  rw [h, leadCoeffO_smul_basis, leadForm, map_zero, map_neg, map_one, mul_neg, mul_one,
    sub_neg_eq_add, zero_add, leadingCoeff_X_pow]

section

variable {i : W.CoordinateRing →+* K} {v : Valuation K ℤᵐ⁰}
variable (hv : ∀ f : W.CoordinateRing, f ≠ 0 → v (i f) = exp (-orderAtO W f))
include hv

private theorem val_algebraMap_const {c : F} (hc : c ≠ 0) :
    v (i (algebraMap F W.CoordinateRing c)) = 1 := by
  have ho := (orderAtO_basis W (C c) 0).2.1 rfl
  rw [zero_smul, add_zero, Algebra.smul_def, mul_one, natDegree_C, Nat.cast_zero, mul_zero] at ho
  rw [hv _ ((map_ne_zero (algebraMap F W.CoordinateRing)).mpr hc), ← exp_zero (M := ℤ)]
  exact congrArg exp ho

private theorem val_XClass_zero : v (i (XClass W 0)) = exp (2 : ℤ) := by
  rw [hv _ (XClass_ne_zero 0), orderAtO_XClass, neg_neg]

private theorem val_YClass_zero : v (i (YClass W 0)) = exp (3 : ℤ) := by
  rw [hv _ (YClass_ne_zero 0), orderAtO_YClass (by rw [degree_zero]; exact bot_le), neg_neg]

/-- Equal values and equal leading coefficients force a strict drop on subtraction. -/
private theorem val_sub_lt_of_lead_eq {f g : W.CoordinateRing} (hf : f ≠ 0) (hg : g ≠ 0)
    (he : v (i f) = v (i g)) (hl : leadCoeffO f = leadCoeffO g) :
    v (i (f - g)) < v (i g) := by
  rw [hv _ hf, hv _ hg, natDegree_leadPoly, natDegree_leadPoly, exp_inj, Nat.cast_inj] at he
  rw [hv _ hg, natDegree_leadPoly]
  by_cases hz : f - g = 0
  · rw [hz, map_zero, map_zero]; exact exp_pos
  have hd : (leadPoly f).degree = (leadPoly g).degree := by
    rw [degree_eq_natDegree (leadPoly_ne_zero hf), degree_eq_natDegree (leadPoly_ne_zero hg), he]
  have h := degree_sub_lt_right hd (leadPoly_ne_zero hg) hl
  rw [← leadPoly_sub, degree_eq_natDegree (leadPoly_ne_zero hz),
    degree_eq_natDegree (leadPoly_ne_zero hg),
    Nat.cast_lt] at h
  rw [hv _ hz, natDegree_leadPoly, exp_lt_exp, Nat.cast_lt]
  exact h

/-- Read the residue of a quotient from the ratio of its leading coefficients. -/
private theorem val_div_sub_lt_one {f g : W.CoordinateRing} {c : F} (hf : f ≠ 0) (hg : g ≠ 0)
    (he : v (i f) = v (i g)) (hl : leadCoeffO f = c * leadCoeffO g) :
    v (i f / i g - i (algebraMap F W.CoordinateRing c)) < 1 := by
  have hc : c ≠ 0 := fun h ↦ leadCoeffO_ne_zero hf (by rw [hl, h, zero_mul])
  have hcg := mul_ne_zero ((map_ne_zero (algebraMap F W.CoordinateRing)).mpr hc) hg
  have ec : v (i (algebraMap F W.CoordinateRing c * g)) = v (i g) := by
    rw [map_mul, map_mul, val_algebraMap_const hv hc, one_mul]
  have h := val_sub_lt_of_lead_eq hv hf hcg (he.trans ec.symm) (by
    rw [leadCoeffO_mul, leadCoeffO_algebraMap, hl])
  rw [ec, map_sub, map_mul] at h
  have hp : 0 < v (i g) := by rw [hv _ hg]; exact exp_pos
  rw [div_sub' (v.ne_zero_iff.mp hp.ne'), v.map_div, div_lt_one₀ hp, mul_comm (i g)]
  exact h

/-- For pole degree `n`, compare `f x^n` and `(-y)^n` at their common pole degree `3n`. -/
private theorem val_normalized_sub_lt_one {f : W.CoordinateRing} (hf : f ≠ 0) :
    v (i f * (-i (XClass W 0) / i (YClass W 0)) ^ (-orderAtO W f) -
      i (algebraMap F W.CoordinateRing (leadCoeffO f))) < 1 := by
  let n := (leadPoly f).natDegree
  have hn : -orderAtO W f = (n : ℤ) := natDegree_leadPoly f
  have hx := pow_ne_zero n (XClass_ne_zero (W' := W) 0)
  have hy := pow_ne_zero n (neg_ne_zero.mpr (YClass_ne_zero (W' := W) 0))
  have he : v (i (f * XClass W 0 ^ n)) = v (i ((-YClass W 0) ^ n)) := by
    rw [map_mul, map_mul, hv _ hf, hn, map_pow, map_pow, map_pow, map_pow, map_neg,
      v.map_neg, val_XClass_zero hv, val_YClass_zero hv, ← exp_nsmul, ← exp_nsmul, ← exp_add,
      exp_inj,
      nsmul_eq_mul, nsmul_eq_mul]
    omega
  have h := val_div_sub_lt_one hv (mul_ne_zero hf hx) hy he
    (c := leadCoeffO f) (by
      rw [leadCoeffO_mul, leadCoeffO_pow_one _ (leadCoeffO_XClass_zero W),
        leadCoeffO_pow_one _ (leadCoeffO_neg_YClass_zero W)])
  rw [map_mul, map_pow, map_pow, map_neg, mul_div_assoc, ← div_pow, div_neg, ← neg_div] at h
  rw [hn, zpow_natCast]
  exact h

/-- Divide the integral normalization by its nonzero residue to obtain a principal unit. -/
private theorem exists_factor_of_val {f : W.CoordinateRing} (hf : f ≠ 0) :
    ∃ u : K, v (u - 1) < 1 ∧ i f = i (algebraMap F W.CoordinateRing (leadCoeffO f)) *
      (-i (XClass W 0) / i (YClass W 0)) ^ orderAtO W f * u := by
  let t := -i (XClass W 0) / i (YClass W 0)
  let c := i (algebraMap F W.CoordinateRing (leadCoeffO f))
  have hc : v c = 1 := val_algebraMap_const hv (leadCoeffO_ne_zero hf)
  have hc0 : c ≠ 0 := v.ne_zero_iff.mp (hc ▸ one_ne_zero)
  have ht : t ≠ 0 := by
    apply v.ne_zero_iff.mp
    unfold t
    rw [v.map_div, v.map_neg, val_XClass_zero hv, val_YClass_zero hv, ← exp_sub]
    exact exp_ne_zero
  refine ⟨i f * t ^ (-orderAtO W f) / c, ?_, ?_⟩
  · rw [div_sub_one hc0, v.map_div, hc, div_one]
    exact val_normalized_sub_lt_one hv hf
  change i f = c * t ^ orderAtO W f * _
  rw [mul_comm c, mul_assoc, mul_div_cancel₀ _ hc0, mul_left_comm, ← zpow_add₀ ht,
    add_neg_cancel, zpow_zero, mul_one]

end

/-- Every element of the valuation ring reduces to a constant modulo the maximal ideal. -/
private theorem exists_const_sub_lt_one [Algebra W.CoordinateRing K]
    [IsFractionRing W.CoordinateRing K]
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
  exact ⟨leadCoeffO f / leadCoeffO g,
    val_div_sub_lt_one hv hf hg' h (div_mul_cancel₀ _ (leadCoeffO_ne_zero hg')).symm⟩

/-- A pole at `x` separates the values of the monomials with nonzero coefficient.

The support restriction makes triviality on nonzero constants sufficient. -/
private theorem val_poly_eq_pow (w : Valuation K ℤᵐ⁰) (j : F[X] →+* K)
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

/-- In `y^2 + b y = a`, with `a` of the value of `x^3` and `b` at most `x`, `y^2` has that value. -/
private theorem val_y_sq_eq (w : Valuation K ℤᵐ⁰) {a b x y : K} (hx : 1 < w x)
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
private theorem exists_curve_exponent {x y : ℤᵐ⁰} (hx : 1 < x) (he : y ^ 2 = x ^ 3) :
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

private theorem val_algebraMap_poly {p : F[X]} (hp : p ≠ 0) :
    w (i (algebraMap F[X] W.CoordinateRing p)) = w (i (XClass W 0)) ^ p.natDegree := by
  rw [XClass, map_zero, sub_zero] at hx ⊢
  exact val_poly_eq_pow w (i.comp (algebraMap F[X] W.CoordinateRing)) hc hx hp

/-- Apply the value comparison to the quadratic relation in the coordinate ring.

Its right side is monic cubic, while the coefficient of `y` can even vanish identically. -/
private theorem exists_exponent_XY : ∃ m : ℕ, m ≠ 0 ∧
    w (i (XClass W 0)) = exp (2 : ℤ) ^ m ∧ w (i (YClass W 0)) = exp (3 : ℤ) ^ m := by
  let a := X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆
  let b := C W.a₁ * X + C W.a₃
  let j := algebraMap F[X] W.CoordinateRing
  have da : a.natDegree = 3 := by
    unfold a
    rw [← one_mul (X ^ 3), ← C_1]
    exact natDegree_cubic one_ne_zero
  have ha : w (i (j a)) = w (i (XClass W 0)) ^ 3 := by
    rw [val_algebraMap_poly i w hc hx (ne_zero_of_natDegree_gt (show 0 < a.natDegree by omega)), da]
  have hb : w (i (j b)) ≤ w (i (XClass W 0)) := by
    by_cases h : b = 0
    · rw [h, map_zero, map_zero, map_zero]; exact zero_le
    rw [val_algebraMap_poly i w hc hx h]
    exact (pow_right_mono₀ hx.le (show b.natDegree ≤ 1 from natDegree_linear_le)).trans
      (pow_one _).le
  apply exists_curve_exponent hx
  apply val_y_sq_eq w hx ha hb
  rw [← map_pow, ← map_mul, ← map_add, yClass_zero, sq]
  apply congrArg i
  have eq := smul_basis_mul_Y (W' := W) 0 1
  rw [zero_smul, zero_add, one_smul, one_mul, one_mul, zero_sub, neg_smul,
    Algebra.smul_def, mul_one, Algebra.smul_def] at eq
  exact eq_add_neg_iff_add_eq.mp eq

/-- Extend the values of the two generators to every nonzero coordinate function. -/
private theorem val_eq_pow_of_exponent {m : ℕ} (hm : m ≠ 0)
    (ex : w (i (XClass W 0)) = exp (2 : ℤ) ^ m)
    (ey : w (i (YClass W 0)) = exp (3 : ℤ) ^ m) {f : W.CoordinateRing} (hf : f ≠ 0) :
    w (i f) = exp (-orderAtO W f) ^ m := by
  have ep (p : F[X]) (hp : p ≠ 0) : w (i (algebraMap F[X] W.CoordinateRing p)) =
      exp (2 * (p.natDegree : ℤ)) ^ m := by
    rw [val_algebraMap_poly i w hc hx hp, ex, ← pow_mul, mul_comm m, pow_mul, ← exp_nsmul,
      nsmul_eq_mul,
      mul_comm (p.natDegree : ℤ)]
  obtain ⟨p, q, rfl⟩ := exists_smul_basis_eq f
  rw [← yClass_zero] at hf ⊢
  obtain ⟨_, hz, hd⟩ := orderAtO_basis W p q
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

/-- A valuation trivial on `F` with a pole at `x` is a positive power of any order extension. -/
private theorem exists_pow_of_pole [Algebra W.CoordinateRing K] [IsFractionRing W.CoordinateRing K]
    -- The reference valuation is `exp (-order at O)` on each nonzero coordinate function.
    {v : Valuation K ℤᵐ⁰} (hv : ∀ f : W.CoordinateRing, f ≠ 0 →
      v (algebraMap W.CoordinateRing K f) = exp (-orderAtO W f))
    (w : Valuation K ℤᵐ⁰)
    -- Every nonzero base-field scalar has value `1`.
    (hc : ∀ c : F, c ≠ 0 → w (algebraMap W.CoordinateRing K (algebraMap F W.CoordinateRing c)) = 1)
    -- The coordinate `x` has a pole.
    (hx : 1 < w (algebraMap W.CoordinateRing K (XClass W 0))) :
    -- Some positive power of the reference valuation is `w`.
    ∃ m : ℕ, m ≠ 0 ∧ ∀ z : K, w z = v z ^ m := by
  let i := algebraMap W.CoordinateRing K
  obtain ⟨m, hm, ex, ey⟩ := exists_exponent_XY i w hc hx
  have sc (f : W.CoordinateRing) : w (i f) = v (i f) ^ m := by
    by_cases h : f = 0
    · rw [h, map_zero, map_zero, map_zero, zero_pow hm]
    rw [hv _ h, val_eq_pow_of_exponent i w hc hx hm ex ey h]
  refine ⟨m, hm, fun z ↦ ?_⟩
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective W.CoordinateRing z
  rw [w.map_div, v.map_div, sc, sc, div_pow]

/-- The uniformizer `-x / y` at `O` in the function field. -/
@[expose] noncomputable def uniformizerAtO (W : WeierstrassCurve.Affine F) (K : Type*) [Field K]
    [Algebra W.CoordinateRing K] [IsFractionRing W.CoordinateRing K] : K :=
  -algebraMap W.CoordinateRing K (XClass W 0) /
    algebraMap W.CoordinateRing K (YClass W 0)

/-- The normalized discrete valuation at `O` on the function field. -/
noncomputable def valuationAtO (W : WeierstrassCurve.Affine F) (K : Type*) [Field K]
    [Algebra W.CoordinateRing K] [IsFractionRing W.CoordinateRing K] : Valuation K ℤᵐ⁰ :=
  (coordValuation W).extendToLocalization
    (show nonZeroDivisors W.CoordinateRing ≤ (coordValuation W).supp.primeCompl by
      intro s h
      change coordValuation W s ≠ 0
      simp [coordValuation, nonZeroDivisors.ne_zero h])
    K

/-- On nonzero coordinate-ring elements, the valuation at `O` equals `exp (-order)`. -/
theorem valuationAtO_algebraMap (W : WeierstrassCurve.Affine F) (K : Type*) [Field K]
    [Algebra W.CoordinateRing K] [IsFractionRing W.CoordinateRing K]
    {f : W.CoordinateRing}
    -- The element is nonzero.
    (hf : f ≠ 0) :
    -- Its value is the exponential of minus its order at infinity.
    valuationAtO W K (algebraMap W.CoordinateRing K f) = exp (-orderAtO W f) := by
  classical
  simp only [valuationAtO, Valuation.extendToLocalization_apply_map_apply, coordValuation]
  simp [hf]

/-- The order of a sum is at least the minimum of the orders of its summands.

Zero has the order `0` here, not infinity, and the bound still holds. -/
theorem min_le_orderAtO_add (W : WeierstrassCurve.Affine F) (f g : W.CoordinateRing) :
    -- The order of the sum is at least the smaller of the two orders.
    min (orderAtO W f) (orderAtO W g) ≤ orderAtO W (f + g) :=
  (orderAtO_add_bounds f g).1

/-- When two elements have distinct orders, their sum has the smaller order. -/
theorem orderAtO_add_eq_min (W : WeierstrassCurve.Affine F) {f g : W.CoordinateRing}
    -- The two summands have different orders at infinity.
    (hne : orderAtO W f ≠ orderAtO W g) :
    -- Their sum has the smaller of the two orders.
    orderAtO W (f + g) = min (orderAtO W f) (orderAtO W g) :=
  (orderAtO_add_bounds f g).2 hne

/-- The uniformizer `-x / y` has value `exp (-1)` under the valuation at `O`. -/
theorem valuationAtO_uniformizer (W : WeierstrassCurve.Affine F) (K : Type*) [Field K]
    [Algebra W.CoordinateRing K] [IsFractionRing W.CoordinateRing K] :
    -- The uniformizer has value `exp (-1)`, corresponding to order `1`.
    valuationAtO W K (uniformizerAtO W K) = exp (-1 : ℤ) := by
  unfold uniformizerAtO
  rw [(valuationAtO W K).map_div, (valuationAtO W K).map_neg,
    val_XClass_zero (fun _ hf ↦ valuationAtO_algebraMap W K hf),
    val_YClass_zero (fun _ hf ↦ valuationAtO_algebraMap W K hf), ← exp_sub]
  rfl

/-- The valuation ring at `O` is a discrete valuation ring. -/
theorem isDiscreteValuationRing_valuationAtO (W : WeierstrassCurve.Affine F) (K : Type*) [Field K]
    [Algebra W.CoordinateRing K] [IsFractionRing W.CoordinateRing K] :
    -- Its valuation ring is a discrete valuation ring.
    IsDiscreteValuationRing (valuationAtO W K).valuationSubring :=
  (maximalIdeal_of_val (valuationAtO W K) (valuationAtO_uniformizer W K)).1

/-- The maximal ideal of the valuation ring at `O` is generated by `-x / y`. -/
theorem maximalIdeal_valuationAtO (W : WeierstrassCurve.Affine F) (K : Type*) [Field K]
    [Algebra W.CoordinateRing K] [IsFractionRing W.CoordinateRing K] :
    -- The uniformizer lies in the valuation ring and generates its maximal ideal.
    ∃ ht : uniformizerAtO W K ∈ (valuationAtO W K).valuationSubring,
      IsLocalRing.maximalIdeal (valuationAtO W K).valuationSubring =
        Ideal.span {⟨uniformizerAtO W K, ht⟩} := by
  obtain ⟨ht, _, hgen⟩ := (maximalIdeal_of_val (valuationAtO W K) (valuationAtO_uniformizer W K)).2
  exact ⟨ht, hgen⟩

/-- A constant of `F` lies in the valuation ring at `O`. -/
theorem algebraMap_mem_valuationAtO (W : WeierstrassCurve.Affine F) (K : Type*) [Field K]
    [Algebra W.CoordinateRing K] [IsFractionRing W.CoordinateRing K] (c : F) :
    -- The image of `c` lies in the valuation ring at `O`.
    algebraMap W.CoordinateRing K (algebraMap F W.CoordinateRing c) ∈
      (valuationAtO W K).valuationSubring := by
  rw [Valuation.mem_valuationSubring_iff]
  rcases eq_or_ne c 0 with rfl | h
  · rw [map_zero, map_zero, map_zero]
    exact zero_le
  exact (val_algebraMap_const (fun _ hf ↦ valuationAtO_algebraMap W K hf) h).le

/-- The constants of `F` map bijectively onto the residue field at `O`. -/
theorem bijective_residue_valuationAtO (W : WeierstrassCurve.Affine F) (K : Type*) [Field K]
    [Algebra W.CoordinateRing K] [IsFractionRing W.CoordinateRing K] :
    -- The map sends `c` to the residue class of `c`.
    Function.Bijective fun c : F ↦ IsLocalRing.residue (valuationAtO W K).valuationSubring
      ⟨algebraMap W.CoordinateRing K (algebraMap F W.CoordinateRing c),
        algebraMap_mem_valuationAtO W K c⟩ :=
  bijective_residue_of_reduce (valuationAtO W K)
    ((algebraMap W.CoordinateRing K).comp (algebraMap F _)) (algebraMap_mem_valuationAtO W K)
    (exists_const_sub_lt_one fun _ hf ↦ valuationAtO_algebraMap W K hf)

/-- A nonzero element is its leading coefficient, times a uniformizer power and a principal unit. -/
theorem exists_leadCoeffO_factor (W : WeierstrassCurve.Affine F) (K : Type*) [Field K]
    [Algebra W.CoordinateRing K] [IsFractionRing W.CoordinateRing K]
    {f : W.CoordinateRing}
    -- The element is nonzero.
    (hf : f ≠ 0) :
    -- A unit congruent to `1` modulo the maximal ideal gives the leading-term factorization.
    ∃ u : K, valuationAtO W K (u - 1) < 1 ∧
      algebraMap W.CoordinateRing K f =
        algebraMap W.CoordinateRing K (algebraMap F W.CoordinateRing (leadCoeffO f)) *
          uniformizerAtO W K ^ orderAtO W f * u :=
  exists_factor_of_val (fun _ hg ↦ valuationAtO_algebraMap W K hg) hf

/-- A `ℤᵐ⁰` valuation trivial on `F` with a pole at `x` is a positive power of the one at `O`. -/
theorem exists_pow_valuationAtO_of_pole (W : WeierstrassCurve.Affine F) (K : Type*) [Field K]
    [Algebra W.CoordinateRing K] [IsFractionRing W.CoordinateRing K]
    (v : Valuation K ℤᵐ⁰)
    -- Every nonzero scalar in `F` has value `1`.
    (hF : ∀ c : F, c ≠ 0 → v (algebraMap W.CoordinateRing K (algebraMap F W.CoordinateRing c)) = 1)
    -- The coordinate `x` has a pole: its value is greater than `1`.
    (hx : 1 < v (algebraMap W.CoordinateRing K (XClass W 0))) :
    -- `v` is the `m`-th power of the valuation at `O`, for some `m ≥ 1`.
    ∃ m : ℕ, m ≠ 0 ∧ ∀ z : K, v z = valuationAtO W K z ^ m :=
  exists_pow_of_pole (fun _ hg ↦ valuationAtO_algebraMap W K hg) v hF hx

/-- Only the valuation at `O` is trivial on `F`, with a pole at `x` and `exp (-1)` at `-x / y`. -/
theorem eq_valuationAtO_iff (W : WeierstrassCurve.Affine F) (K : Type*) [Field K]
    [Algebra W.CoordinateRing K] [IsFractionRing W.CoordinateRing K]
    (v : Valuation K ℤᵐ⁰) :
    -- The valuation is the valuation at `O`, exactly when:
    v = valuationAtO W K ↔
      -- every nonzero scalar in `F` has value `1`,
      (∀ c : F, c ≠ 0 → v (algebraMap W.CoordinateRing K (algebraMap F W.CoordinateRing c)) = 1) ∧
      -- the coordinate `x` has a pole: its value is greater than `1`,
      1 < v (algebraMap W.CoordinateRing K (XClass W 0)) ∧
      -- and the uniformizer `-x / y` has value `exp (-1)`.
      v (uniformizerAtO W K) = exp (-1 : ℤ) := by
  have hv : ∀ f : W.CoordinateRing, f ≠ 0 →
      valuationAtO W K (algebraMap W.CoordinateRing K f) = exp (-orderAtO W f) :=
    fun _ hf ↦ valuationAtO_algebraMap W K hf
  constructor
  · rintro rfl
    refine ⟨fun c hc ↦ val_algebraMap_const hv hc, ?_, valuationAtO_uniformizer W K⟩
    rw [val_XClass_zero hv]
    decide
  rintro ⟨hF, hx, ht⟩
  obtain ⟨m, _, hm⟩ := exists_pow_valuationAtO_of_pole W K v hF hx
  rw [hm, valuationAtO_uniformizer, ← exp_nsmul, nsmul_eq_mul, exp_inj] at ht
  have h1 : m = 1 := by omega
  ext z
  rw [hm, h1, pow_one]

end EthLib.Cryptography.Miller
