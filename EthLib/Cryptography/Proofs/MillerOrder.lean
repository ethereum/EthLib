module

public import EthLib.Cryptography.Proofs.MillerLines
import Mathlib.RingTheory.Norm.Basic

/-!
# Proofs: the coefficient at `O` of the divisor of Miller's function

With EthLib's order at `O`, a line gets the coefficient of `O` in its divisor.

So the lines of `f_{s,Q}` have together the coefficient of `O` in equation (7) of Miller (2004).

This order is minus the degree of the norm over `F[X]`.

It is the order at `O`, from the orders of `x` and `y` there.

These are `-2` and `-3` by [Silverman][silverman], Chapter III.

On any Weierstrass curve, it extends to a normalized valuation of the function field.

Among discrete valuations, only it is trivial on `F`, with a pole at `x` and order `1` at `-x / y`.

[silverman]: https://doi.org/10.1007/978-0-387-09494-6
-/

@[expose] public section

namespace EthLib.Cryptography.Miller

open Polynomial WeierstrassCurve WeierstrassCurve.Affine

open scoped Polynomial.Bivariate

variable {F : Type*} [Field F] {W : WeierstrassCurve.Affine F}

variable (W) in
/-- EthLib's order at `O` of an element of the coordinate ring: minus the degree of its norm.

For a nonzero element, it is the order at `O`.

The norm of `p + q Y` has the larger of the degrees of `p^2` and `q^2 X^3`.

At `O`, `x` and `y` have the orders `-2` and `-3`, so `p + q Y` has minus that degree. -/
noncomputable def orderAtO (f : W.CoordinateRing) : ℤ :=
  -((Algebra.norm F[X] f).natDegree : ℤ)

/-- The order adds over a product of nonzero elements. -/
theorem orderAtO_mul {f g : W.CoordinateRing}
    -- Both elements are nonzero.
    (hf : f ≠ 0) (hg : g ≠ 0) :
    orderAtO W (f * g) = orderAtO W f + orderAtO W g := by
  have nf : Algebra.norm F[X] f ≠ 0 :=
    (Algebra.norm_ne_zero_iff_of_basis (CoordinateRing.basis W)).mpr hf
  have ng : Algebra.norm F[X] g ≠ 0 :=
    (Algebra.norm_ne_zero_iff_of_basis (CoordinateRing.basis W)).mpr hg
  simp only [orderAtO, map_mul, natDegree_mul nf ng]
  push_cast
  ring

/-- The element `1` has the order `0`. -/
theorem orderAtO_one : orderAtO W 1 = 0 := by
  simp [orderAtO]

/-- The norm of an element of `F[X]` is its square, since the basis `1, Y` has two elements. -/
private theorem norm_algebraMap (p : F[X]) :
    Algebra.norm F[X] (algebraMap F[X] W.CoordinateRing p) = p ^ 2 := by
  rw [Algebra.norm_algebraMap_of_basis (CoordinateRing.basis W), Fintype.card_fin]

/-- The order of `-f` is that of `f`. -/
theorem orderAtO_neg (f : W.CoordinateRing) : orderAtO W (-f) = orderAtO W f := by
  have h : -f = algebraMap F[X] W.CoordinateRing (-1) * f := by
    rw [map_neg, map_one, neg_one_mul]
  rw [orderAtO, orderAtO, h, map_mul, norm_algebraMap]
  simp

/-- The class of `X - x` has the order `-2`. -/
theorem orderAtO_XClass (x : F) : orderAtO W (CoordinateRing.XClass W x) = -2 := by
  have h : CoordinateRing.XClass W x = algebraMap F[X] W.CoordinateRing (X - C x) := rfl
  rw [orderAtO, h, norm_algebraMap, natDegree_pow, natDegree_X_sub_C]
  rfl

/-- The class of `Y - y(X)`, for `y` of degree at most 1, has the order `-3`. -/
theorem orderAtO_YClass {y : F[X]}
    -- `y` has degree at most 1.
    (hy : y.degree ≤ 1) : orderAtO W (CoordinateRing.YClass W y) = -3 := by
  have h : CoordinateRing.YClass W y =
      (-y) • (1 : W.CoordinateRing) + (1 : F[X]) • CoordinateRing.mk W Y := by
    rw [CoordinateRing.smul, CoordinateRing.smul, mul_one, C_1, map_one, one_mul,
      CoordinateRing.YClass, map_sub, C_neg, map_neg, neg_add_eq_sub]
  have hd := CoordinateRing.degree_norm_smul_basis (W' := W) (-y) 1
  rw [degree_neg, degree_one, ← h] at hd
  have three : max (2 • y.degree) (2 • (0 : WithBot ℕ) + 3) = 3 := by
    have h2 : 2 • y.degree ≤ 2 := by
      rcases eq_or_ne y 0 with rfl | hy0
      · simp
      · rw [degree_eq_natDegree hy0] at hy ⊢
        have : y.natDegree ≤ 1 := by exact_mod_cast hy
        rw [← Nat.cast_ofNat (R := WithBot ℕ) (n := 2), ← Nat.cast_smul_eq_nsmul ℕ,
          nsmul_eq_mul, ← Nat.cast_mul]
        exact_mod_cast (show 2 * y.natDegree ≤ 2 by omega)
    rw [max_eq_right (h2.trans (by decide))]
    rfl
  rw [three] at hd
  rw [orderAtO, natDegree_eq_of_degree_eq_some hd]
  rfl

/-- A line `y = m (x - x₁) + y₁` has degree at most 1. -/
private theorem degree_linePolynomial_le (x y m : F) : (linePolynomial x y m).degree ≤ 1 := by
  unfold linePolynomial
  compute_degree

variable [DecidableEq F]

/-- Each line of the loop has as order at `O` the coefficient that its divisor gives there.

It is `-2` for a vertical and `-3` for a line through two affine points that are not opposite.

It is `0` for the pair `(O, O)`. -/
theorem orderAtO_lineElem (T S : W.Point) : orderAtO W (lineElem W T S) = lineDivisor W T S 0 := by
  cases T with
  | zero =>
    cases S with
    | zero => simp [lineElem, lineDivisor, orderAtO_one, ← Affine.Point.zero_def]
    | some x y h =>
      simp [lineElem, lineDivisor, orderAtO_XClass, ← Affine.Point.zero_def,
        Affine.Point.neg_some]
  | some x₁ y₁ h₁ =>
    cases S with
    | zero =>
      simp [lineElem, lineDivisor, orderAtO_XClass, ← Affine.Point.zero_def,
        Affine.Point.neg_some]
    | some x₂ y₂ h₂ =>
      simp only [lineElem]
      split_ifs with hxy
      · rw [orderAtO_XClass, lineDivisor, Affine.Point.add_of_Y_eq hxy.1 hxy.2]
        simp
      · rw [orderAtO_neg, orderAtO_YClass (degree_linePolynomial_le _ _ _), lineDivisor,
          Affine.Point.add_some hxy]
        simp [Affine.Point.neg_some]

/-- A product of lines has at `O` the multiplicity that the sum of their divisors gives there. -/
theorem orderAtO_linesElem (M : Multiset (W.Point × W.Point)) :
    orderAtO W (linesElem W M) = linesDivisor W M 0 := by
  induction M using Multiset.induction_on with
  | empty => simp [linesElem, linesDivisor, orderAtO_one]
  | cons l M ih =>
    have hM := linesElem_ne_zero (W := W) M
    rw [linesElem, Multiset.map_cons, Multiset.prod_cons, ← linesElem,
      orderAtO_mul (lineElem_ne_zero l.1 l.2) hM, orderAtO_lineElem, ih, ← Finsupp.add_apply]
    simp only [linesDivisor, Multiset.map_cons, Multiset.sum_cons]

/-- The lines of `f_{s,Q}` have together as order at `O` the coefficient of `O` in its divisor.

The divisor is `s (Q) - (s Q) - (s - 1) (O)`.

So the coefficient is `-(s - 1)` in `ℤ` when neither `Q` nor `s Q` is `O`.

It is `-s` when `s Q` is `O` but `Q` is not, as for `s` the order of `Q`.

It is `0` when `Q` is `O`, and at `s = 0`.

This is the part at `O` of Lemma 2, equation (7), of Miller (2004), Section 4.1. -/
theorem orderAtO_lines (s : ℕ) (Q : W.Point) :
    orderAtO W (linesElem W (lines W s Q).1) - orderAtO W (linesElem W (lines W s Q).2) =
      millerDivisor W s Q 0 := by
  rw [orderAtO_linesElem, orderAtO_linesElem, ← Finsupp.sub_apply, linesDivisor_lines]

end EthLib.Cryptography.Miller
