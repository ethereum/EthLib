module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.AddSubMap

/-!
# Proofs: the u-only ladder on a Montgomery curve

It proves the two formulas of the ladder of [RFC 7748 §5][rfc].

A pair `(X : Z)` stands for the u-coordinate `X / Z` of a point, and `(1 : 0)` for infinity.

Each formula holds for every point, the point at infinity and the points of order 2 included.

Both hold on each curve `B v^2 = u^3 + A u^2 + u`, and the curve itself is the case `B = 1`.

[rfc]: https://www.rfc-editor.org/rfc/rfc7748#section-5
-/

@[expose] public section

namespace EthLib.Cryptography.MontgomeryCurve

open WeierstrassCurve WeierstrassCurve.Affine

variable {F : Type*} [Field F]

/-- The curve `v^2 = u^3 + A u^2 + u`, as a Weierstrass curve with `a_2 = A` and `a_4 = 1`.

So Mathlib's group law applies to its points as they are, with no change of coordinates. -/
def curve (A : F) : WeierstrassCurve.Affine F :=
  { a₁ := 0, a₂ := A, a₃ := 0, a₄ := 1, a₆ := 0 }

/-- The equation of the curve. -/
theorem equation_iff (A u v : F) : (curve A).Equation u v ↔ v * v = u * u * u + A * u * u + u := by
  rw [Affine.equation_iff]
  simp only [curve]
  constructor <;> intro h <;> linear_combination h

/-- The discriminant of the curve is `16 (A^2 - 4)`. -/
theorem discriminant_eq (A : F) : (curve A).Δ = 16 * (A ^ 2 - 4) := by
  simp only [WeierstrassCurve.Δ, b₂, b₄, b₆, b₈, curve]
  ring

/-- The u-coordinate of a point, and `0` at infinity, as RFC 7748 §5 returns it. -/
def uCoord {A : F} : (curve A).Point → F
  | .zero => 0
  | .some u _ _ => u

/-- `(X : Z)` is a nonzero multiple of `(u : 1)` for the point `(u, v)`.

At infinity, it is a nonzero multiple of `(1 : 0)`. -/
def Represents {A : F} (X Z : F) (Q : (curve A).Point) : Prop :=
  ∃ t : F, t ≠ 0 ∧ X = t * Q.xRep 0 ∧ Z = t * Q.xRep 1

/-- The doubling of the ladder, with `a24 = (A - 2) / 4`, RFC 7748 §5. -/
def double (a24 X Z : F) : F × F :=
  let aa := (X + Z) * (X + Z)
  let bb := (X - Z) * (X - Z)
  let e := aa - bb
  (aa * bb, e * (aa + a24 * e))

/-- The differential addition of the ladder, where `u` is the u-coordinate of the difference.

It is the RFC 7748 §5 step, with `(X2 : Z2)` and `(X3 : Z3)` the two points. -/
def diffAdd (u X2 Z2 X3 Z3 : F) : F × F :=
  let a := X2 + Z2
  let b := X2 - Z2
  let c := X3 + Z3
  let d := X3 - Z3
  let da := d * a
  let cb := c * b
  ((da + cb) * (da + cb), u * ((da - cb) * (da - cb)))

variable {A : F}

/-- A pair of a point gives its u-coordinate as `X / Z`, and `0` at infinity, where `Z = 0`. -/
theorem Represents.uCoord_eq {X Z : F} {Q : (curve A).Point} (h : Represents X Z Q) :
    uCoord Q = X * Z⁻¹ := by
  obtain ⟨t, ht, rfl, rfl⟩ := h
  cases Q with
  | zero => simp [uCoord, Point.xRep]
  | some u v hv => simp [uCoord, Point.xRep, mul_right_comm t u, ht]

/-! ## The twists of the curve

The curve `B v^2 = u^3 + A u^2 + u` has the same two formulas, since they do not read `B`.

The curve itself is the case `B = 1`.
-/

/-- The curve `B v^2 = u^3 + A u^2 + u`, as a Weierstrass curve in `x = B u` and `y = B^2 v`.

Its coefficients are `a_2 = A B` and `a_4 = B^2`, so Mathlib's group law applies to its points.

The change of coordinates needs `B ≠ 0`.

At `B = 0` the curve is `y^2 = x^3`, which is singular. -/
def twist (A B : F) : WeierstrassCurve.Affine F :=
  { a₁ := 0, a₂ := A * B, a₃ := 0, a₄ := B ^ 2, a₆ := 0 }

/-- The curve is its twist by `1`. -/
theorem curve_eq_twist (A : F) : curve A = twist A 1 := by
  simp [curve, twist]

/-- The equation of a twist, in the coordinates `u = x / B` and `v = y / B^2`. -/
theorem twist_equation_iff {B : F} (hB : B ≠ 0) (u v : F) :
    (twist A B).Equation (B * u) (B ^ 2 * v) ↔ B * (v * v) = u * u * u + A * u * u + u := by
  rw [Affine.equation_iff]
  simp only [twist]
  constructor <;> intro h
  · have h3 : B ^ 3 ≠ 0 := pow_ne_zero 3 hB
    apply mul_left_cancel₀ h3
    linear_combination h
  · linear_combination B ^ 3 * h

/-- The discriminant of a twist is `16 B^6 (A^2 - 4)`. -/
theorem twist_discriminant_eq (A B : F) : (twist A B).Δ = 16 * B ^ 6 * (A ^ 2 - 4) := by
  simp only [WeierstrassCurve.Δ, b₂, b₄, b₆, b₈, twist]
  ring

/-- The u-coordinate `x / B` of a point, in the coordinates of the twist by `B`.

It is `0` at infinity.

It takes any curve, since the curve equals its twist by `1` but not by definition.

The value is a u-coordinate only on the twist by `B`, with `B ≠ 0`. -/
def twistUCoord (B : F) {W : WeierstrassCurve.Affine F} : W.Point → F
  | .zero => 0
  | .some x _ _ => x / B

/-- A point and its negation share their u-coordinate. -/
theorem twistUCoord_neg (B : F) {W : WeierstrassCurve.Affine F} (P : W.Point) :
    twistUCoord B (-P) = twistUCoord B P := by
  cases P <;> rfl

/-- `(X : Z)` is a nonzero multiple of `(x : B)` for the point `(x, y)` of the twist by `B`.

At infinity, it is a nonzero multiple of `(1 : 0)`.

It takes any curve, since the curve equals its twist by `1` but not by definition.

The pair is a projective u-coordinate only on the twist by `B`, with `B ≠ 0`. -/
def TwistRepresents (B : F) {W : WeierstrassCurve.Affine F} (X Z : F) (Q : W.Point) : Prop :=
  ∃ t : F, t ≠ 0 ∧ X = t * Q.xRep 0 ∧ Z = t * (B * Q.xRep 1)

/-- On the curve, the u-coordinate read in the twist by `1` is the usual u-coordinate. -/
theorem twistUCoord_one (Q : (curve A).Point) : twistUCoord 1 Q = uCoord Q := by
  cases Q <;> simp [twistUCoord, uCoord]

/-- On the curve, a pair of the twist by `1` is a pair of the curve. -/
theorem twistRepresents_one_iff {X Z : F} {Q : (curve A).Point} :
    TwistRepresents 1 X Z Q ↔ Represents X Z Q := by
  simp [TwistRepresents, Represents]

variable {B : F}

/-- A pair of a point of a twist gives its u-coordinate as `X / Z`, and `0` at infinity. -/
theorem TwistRepresents.twistUCoord_eq {W : WeierstrassCurve.Affine F} {X Z : F} {Q : W.Point}
    (hB : B ≠ 0) (h : TwistRepresents B X Z Q) : twistUCoord B Q = X * Z⁻¹ := by
  obtain ⟨t, ht, rfl, rfl⟩ := h
  cases Q with
  | zero => simp [twistUCoord, Point.xRep]
  | some x y hxy =>
    simp only [twistUCoord, Point.xRep, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    field_simp

/-- The addition-and-subtraction map of a twist, written out. -/
private lemma addSubMap_twist (v : Fin 3 → F) :
    (addSubMap (twist A B) · |>.eval v) =
      ![(v 0 - B ^ 2 * v 2) ^ 2, 2 * v 1 * (v 0 + B ^ 2 * v 2) + 4 * A * B * v 0 * v 2,
        v 1 ^ 2 - 4 * v 0 * v 2] := by
  ext i : 1
  fin_cases i <;> simp [addSubMap, b₂, b₄, b₆, b₈, twist] <;> ring

variable [DecidableEq F]

/-- The doubling of a pair of a point `Q` of a twist is a pair of `Q + Q`.

The curve is given up to an equality, so that the curve itself is a case. -/
private theorem twistRepresents_double {W : WeierstrassCurve.Affine F} (hW : W = twist A B)
    {a24 X Z : F} {Q : W.Point} (ha24 : 4 * a24 = A - 2) (h : TwistRepresents B X Z Q) :
    TwistRepresents B (double a24 X Z).1 (double a24 X Z).2 (Q + Q) := by
  subst hW
  obtain ⟨s, hs, rfl, rfl⟩ := h
  obtain ⟨t, ht, hm⟩ := Point.sym2x_add_sub_eq_addSubMap_sym2x Q Q
  rw [sub_self, addSubMap_twist] at hm
  have h0 := congrFun hm 0
  have h1 := congrFun hm 1
  simp [Point.sym2x_eq] at h0 h1
  refine ⟨s ^ 4 * t, by simp [hs, ht], ?_, ?_⟩
  · simp only [MontgomeryCurve.double]
    linear_combination (-s ^ 4) * h0
  · simp only [MontgomeryCurve.double]
    linear_combination (-s ^ 4 * B) * h1 +
      4 * s ^ 4 * B ^ 2 * Q.xRep 0 ^ 2 * Q.xRep 1 ^ 2 * ha24

/-- The differential addition of pairs of points `Q` and `R` of a twist is a pair of `Q + R`.

The curve is given up to an equality, so that the curve itself is a case. -/
private theorem twistRepresents_diffAdd {W : WeierstrassCurve.Affine F} (hW : W = twist A B)
    {u X2 Z2 X3 Z3 : F} {Q R : W.Point} (h2 : (2 : F) ≠ 0) (hB : B ≠ 0)
    (hQ : TwistRepresents B X2 Z2 Q) (hR : TwistRepresents B X3 Z3 R)
    (hd : twistUCoord B (R - Q) = u) (hu : u ≠ 0) :
    TwistRepresents B (diffAdd u X2 Z2 X3 Z3).1 (diffAdd u X2 Z2 X3 Z3).2 (Q + R) := by
  subst hW
  obtain ⟨s2, hs2, rfl, rfl⟩ := hQ
  obtain ⟨s3, hs3, rfl, rfl⟩ := hR
  obtain ⟨t, ht, hm⟩ := Point.sym2x_add_sub_eq_addSubMap_sym2x R Q
  rw [addSubMap_twist, add_comm R Q] at hm
  generalize R - Q = D at hm hd
  cases D with
  | zero => exact absurd hd.symm (by simpa [twistUCoord] using hu)
  | some x y hxy =>
    -- The difference has the coordinate `x = u B`.
    obtain rfl : x = u * B := by
      rw [← hd, twistUCoord, div_mul_cancel₀ x hB]
    have h0 := congrFun hm 0
    have h2' := congrFun hm 2
    simp [Point.sym2x_eq] at h0 h2'
    refine ⟨4 * s2 ^ 2 * s3 ^ 2 * t * (u * B), ?_, ?_, ?_⟩
    · have h4 : (4 : F) ≠ 0 := by
        rw [show (4 : F) = 2 * 2 by norm_num]
        exact mul_ne_zero h2 h2
      simp [h4, hs2, hs3, ht, hu, hB]
    · simp only [MontgomeryCurve.diffAdd]
      linear_combination (-4 * s2 ^ 2 * s3 ^ 2) * h0
    · simp only [MontgomeryCurve.diffAdd]
      linear_combination (-4 * s2 ^ 2 * s3 ^ 2 * u * B ^ 2) * h2'

/-- A point of a twist whose u-coordinate is `0` has a double that is zero.

The curve is given up to an equality, so that the curve itself is a case. -/
private theorem two_nsmul_eq_zero_of_eq_twist {W : WeierstrassCurve.Affine F} (hW : W = twist A B)
    (hB : B ≠ 0) {Q : W.Point} (h : twistUCoord B Q = 0) : 2 • Q = 0 := by
  subst hW
  cases Q with
  | zero => exact nsmul_zero 2
  | some x y hxy =>
    -- The point is `(0, 0)`, which is its own negation.
    obtain rfl : x = 0 := by simpa [twistUCoord, hB] using h
    obtain rfl : y = 0 := by simpa [Affine.equation_iff, twist] using hxy.1
    rw [two_smul]
    exact Point.add_self_of_Y_eq (by simp [negY, twist])

/-- A point of a twist whose u-coordinate is `0` has a double that is zero, when `B ≠ 0`.

It is the point at infinity or the point `(0, 0)`. -/
theorem two_nsmul_eq_zero_of_twistUCoord_eq_zero (hB : B ≠ 0) {Q : (twist A B).Point}
    (h : twistUCoord B Q = 0) : 2 • Q = 0 :=
  two_nsmul_eq_zero_of_eq_twist rfl hB h

/-- A point of the curve whose u-coordinate is `0` has a double that is zero.

It is the point at infinity or the point `(0, 0)`. -/
theorem two_nsmul_eq_zero_of_uCoord_eq_zero {Q : (curve A).Point} (h : uCoord Q = 0) :
    2 • Q = 0 :=
  two_nsmul_eq_zero_of_eq_twist (curve_eq_twist A) one_ne_zero ((twistUCoord_one Q).trans h)

/-- The doubling of a pair of a point `Q` of a twist is a pair of `Q + Q`. -/
theorem TwistRepresents.double {a24 X Z : F} {Q : (twist A B).Point}
    (ha24 : 4 * a24 = A - 2) (h : TwistRepresents B X Z Q) :
    TwistRepresents B (double a24 X Z).1 (double a24 X Z).2 (Q + Q) :=
  twistRepresents_double rfl ha24 h

/-- The differential addition of pairs of points `Q` and `R` of a twist is a pair of `Q + R`.

It needs the u-coordinate `u` of `R - Q`, with `u ≠ 0`, and a field in which `2 ≠ 0`.

It takes `B ≠ 0`, as on a twist; at `B = 0` every u-coordinate reads as `0`. -/
theorem TwistRepresents.diffAdd {u X2 Z2 X3 Z3 : F} {Q R : (twist A B).Point} (h2 : (2 : F) ≠ 0)
    (hB : B ≠ 0) (hQ : TwistRepresents B X2 Z2 Q) (hR : TwistRepresents B X3 Z3 R)
    (hd : twistUCoord B (R - Q) = u) (hu : u ≠ 0) :
    TwistRepresents B (diffAdd u X2 Z2 X3 Z3).1 (diffAdd u X2 Z2 X3 Z3).2 (Q + R) :=
  twistRepresents_diffAdd rfl h2 hB hQ hR hd hu

/-- The doubling of a pair of `Q` is a pair of `Q + Q`. -/
theorem Represents.double {a24 X Z : F} {Q : (curve A).Point}
    (ha24 : 4 * a24 = A - 2) (h : Represents X Z Q) :
    Represents (double a24 X Z).1 (double a24 X Z).2 (Q + Q) :=
  twistRepresents_one_iff.mp
    (twistRepresents_double (curve_eq_twist A) ha24 (twistRepresents_one_iff.mpr h))

/-- The differential addition of pairs of `Q` and `R` is a pair of `Q + R`.

It needs the u-coordinate `u` of `R - Q`, with `u ≠ 0`, and a field in which `2 ≠ 0`. -/
theorem Represents.diffAdd {u X2 Z2 X3 Z3 : F} {Q R : (curve A).Point} (h2 : (2 : F) ≠ 0)
    (hQ : Represents X2 Z2 Q) (hR : Represents X3 Z3 R) (hd : uCoord (R - Q) = u) (hu : u ≠ 0) :
    Represents (diffAdd u X2 Z2 X3 Z3).1 (diffAdd u X2 Z2 X3 Z3).2 (Q + R) :=
  twistRepresents_one_iff.mp
    (twistRepresents_diffAdd (curve_eq_twist A) h2 one_ne_zero (twistRepresents_one_iff.mpr hQ)
      (twistRepresents_one_iff.mpr hR) ((twistUCoord_one _).trans hd) hu)

/-! ## The u-coordinate of a double -/

omit [DecidableEq F] in
/-- The doubling of the ladder on `(u : 1)`, with `a24 = (A - 2) / 4`.

It is `((u^2 - 1)^2 : 4 u (u^2 + A u + 1))`. -/
private theorem double_one (h4 : (4 : F) ≠ 0) (u : F) :
    double ((A - 2) / 4) u 1 = ((u ^ 2 - 1) ^ 2, 4 * u * (u ^ 2 + A * u + 1)) := by
  simp only [MontgomeryCurve.double, Prod.mk.injEq]
  constructor
  · ring
  · field_simp
    ring

omit [DecidableEq F] in
/-- A point of a twist other than infinity has the pair `(u : 1)` of its u-coordinate `u`.

It takes any Weierstrass curve, as the pair relation does. -/
theorem twistRepresents_twistUCoord {W : WeierstrassCurve.Affine F} (hB : B ≠ 0) {Q : W.Point}
    (hQ : Q ≠ 0) : TwistRepresents B (twistUCoord B Q) 1 Q := by
  cases Q with
  | zero => exact absurd rfl hQ
  | some x y h =>
    refine ⟨B⁻¹, inv_ne_zero hB, ?_, ?_⟩
    · simp [twistUCoord, Point.xRep, div_eq_inv_mul]
    · simp [Point.xRep, hB]

omit [DecidableEq F] in
/-- A pair of a point has the second entry `0` exactly at the point at infinity.

It takes `B ≠ 0`. -/
theorem TwistRepresents.eq_zero_iff {W : WeierstrassCurve.Affine F} {X Z : F} {Q : W.Point}
    (hB : B ≠ 0) (h : TwistRepresents B X Z Q) : Q = 0 ↔ Z = 0 := by
  obtain ⟨t, ht, -, rfl⟩ := h
  cases Q with
  | zero =>
    show (0 : W.Point) = 0 ↔ _
    simp [Point.xRep]
  | some x y hxy => simp [Point.xRep, ht, hB]

/-- The double of a point of a twist other than infinity has the pair of the doubling formula. -/
private theorem twistRepresents_two_nsmul {W : WeierstrassCurve.Affine F} (hW : W = twist A B)
    (h4 : (4 : F) ≠ 0) (hB : B ≠ 0) {Q : W.Point} (hQ : Q ≠ 0) :
    TwistRepresents B ((twistUCoord B Q ^ 2 - 1) ^ 2)
      (4 * twistUCoord B Q * (twistUCoord B Q ^ 2 + A * twistUCoord B Q + 1)) (2 • Q) := by
  have ha24 : 4 * ((A - 2) / 4) = A - 2 := mul_div_cancel₀ _ h4
  have rep := twistRepresents_double hW ha24 (twistRepresents_twistUCoord hB hQ)
  rwa [← two_nsmul, double_one h4] at rep

/-- The u-coordinate of the double of a point of a twist, on a curve given up to an equality. -/
private theorem twistUCoord_two_nsmul_of_eq {W : WeierstrassCurve.Affine F} (hW : W = twist A B)
    (h4 : (4 : F) ≠ 0) (hB : B ≠ 0) (Q : W.Point) :
    twistUCoord B (2 • Q) = (twistUCoord B Q ^ 2 - 1) ^ 2 /
      (4 * twistUCoord B Q * (twistUCoord B Q ^ 2 + A * twistUCoord B Q + 1)) := by
  subst hW
  by_cases hQ : Q = 0
  · subst hQ
    simp [twistUCoord]
  rw [(twistRepresents_two_nsmul rfl h4 hB hQ).twistUCoord_eq hB, div_eq_mul_inv]

/-- A double that is zero, on a twist given up to an equality. -/
private theorem two_nsmul_eq_zero_iff_of_eq {W : WeierstrassCurve.Affine F} (hW : W = twist A B)
    (h4 : (4 : F) ≠ 0) (hB : B ≠ 0) (hA : ∀ u : F, u ^ 2 + A * u + 1 ≠ 0) (Q : W.Point) :
    2 • Q = 0 ↔ twistUCoord B Q = 0 := by
  refine ⟨fun h2 => ?_, two_nsmul_eq_zero_of_eq_twist hW hB⟩
  subst hW
  by_contra hu
  have hQ : Q ≠ 0 := by
    rintro rfl
    exact hu (by simp [twistUCoord])
  rw [(twistRepresents_two_nsmul rfl h4 hB hQ).eq_zero_iff hB] at h2
  exact mul_ne_zero (mul_ne_zero h4 hu) (hA _) h2

/-- The u-coordinate of the double of a point `Q` of a twist, with `u` the u-coordinate of `Q`.

It is `(u^2 - 1)^2 / (4 u (u^2 + A u + 1))`, read as `0` where the divisor is `0`.

There the double is the point at infinity, whose u-coordinate is `0`.

It needs `4 ≠ 0` in the field and `B ≠ 0`. -/
theorem twistUCoord_two_nsmul (h4 : (4 : F) ≠ 0) (hB : B ≠ 0) (Q : (twist A B).Point) :
    twistUCoord B (2 • Q) = (twistUCoord B Q ^ 2 - 1) ^ 2 /
      (4 * twistUCoord B Q * (twistUCoord B Q ^ 2 + A * twistUCoord B Q + 1)) :=
  twistUCoord_two_nsmul_of_eq rfl h4 hB Q

/-- The u-coordinate of the double of a point `Q` of the curve, with `u` the u-coordinate of `Q`.

It is `(u^2 - 1)^2 / (4 u (u^2 + A u + 1))`, read as `0` where the divisor is `0`.

There the double is the point at infinity, whose u-coordinate is `0`.

It needs `4 ≠ 0` in the field. -/
theorem uCoord_two_nsmul (h4 : (4 : F) ≠ 0) (Q : (curve A).Point) :
    uCoord (2 • Q) =
      (uCoord Q ^ 2 - 1) ^ 2 / (4 * uCoord Q * (uCoord Q ^ 2 + A * uCoord Q + 1)) := by
  simpa only [twistUCoord_one] using twistUCoord_two_nsmul_of_eq (curve_eq_twist A) h4 one_ne_zero Q

/-- A point of a twist has a double that is zero exactly when its u-coordinate is `0`.

It assumes that `u^2 + A u + 1` has no root, as when `A^2 - 4` is not a square and `4 ≠ 0`.

It needs `4 ≠ 0` in the field and `B ≠ 0`. -/
theorem two_nsmul_eq_zero_iff_twistUCoord_eq_zero (h4 : (4 : F) ≠ 0) (hB : B ≠ 0)
    -- `u^2 + A u + 1` has no root.
    (hA : ∀ u : F, u ^ 2 + A * u + 1 ≠ 0) (Q : (twist A B).Point) :
    2 • Q = 0 ↔ twistUCoord B Q = 0 :=
  two_nsmul_eq_zero_iff_of_eq rfl h4 hB hA Q

/-- A point of the curve has a double that is zero exactly when its u-coordinate is `0`.

It assumes that `u^2 + A u + 1` has no root, as when `A^2 - 4` is not a square and `4 ≠ 0`.

It needs `4 ≠ 0` in the field. -/
theorem two_nsmul_eq_zero_iff_uCoord_eq_zero (h4 : (4 : F) ≠ 0)
    -- `u^2 + A u + 1` has no root.
    (hA : ∀ u : F, u ^ 2 + A * u + 1 ≠ 0) (Q : (curve A).Point) :
    2 • Q = 0 ↔ uCoord Q = 0 := by
  rw [← twistUCoord_one]
  exact two_nsmul_eq_zero_iff_of_eq (curve_eq_twist A) h4 one_ne_zero hA Q

end EthLib.Cryptography.MontgomeryCurve
