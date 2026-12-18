module

public import EthLib.Cryptography.Proofs.Bls.HashToCurve
public import EthLib.Cryptography.Proofs.Bls.G2Validity
public import EthLib.Cryptography.Proofs.Bls.HashToCurveMap
public import EthLib.Cryptography.Proofs.Models.Rfc9380Iso

/-!
# Proofs: the 3-isogeny sends `E'` to the twist

Source: RFC 9380 §8.8.2 and Appendix E.3.

The isogeny as written is the model of Appendix E.3 over `Fp2`, with the 13 constants as printed.

Both denominators vanish only at `x = -6 + 6 * I`, and no point of `E'` has that abscissa.

So the isogeny sends every point of `E'` to a valid affine point of the twist.
-/

@[expose] public section

namespace EthLib.Cryptography.Bls.HashToCurve

open EthLib.Cryptography.Bls
open EthLib.Cryptography.Models

set_option maxRecDepth 8000

/-! ## The isogeny as written -/

namespace Affine

/-- The 3-isogeny of [RFC 9380 Appendix E.3][iso], as written: affine, with two inversions.

It is the reference for the isogeny of the specification, which computes the same point.

[iso]: https://www.rfc-editor.org/rfc/rfc9380#appendix-E.3
-/
def isoMapG2 {F : Type} [BaseField F] (xp yp : Fp2 F) : G2 F :=
  -- The powers `x'^2` and `x'^3`, shared by the four polynomials.
  let xp2 := xp * xp
  let xp3 := xp2 * xp
  -- `x_num = k_(1,3) * x'^3 + k_(1,2) * x'^2 + k_(1,1) * x' + k_(1,0)`.
  let xNum := k13 * xp3 + k12 * xp2 + k11 * xp + k10
  -- `x_den = x'^2 + k_(2,1) * x' + k_(2,0)`.
  let xDen := xp2 + k21 * xp + k20
  -- `y_num = k_(3,3) * x'^3 + k_(3,2) * x'^2 + k_(3,1) * x' + k_(3,0)`.
  let yNum := k33 * xp3 + k32 * xp2 + k31 * xp + k30
  -- `y_den = x'^3 + k_(4,2) * x'^2 + k_(4,1) * x' + k_(4,0)`.
  let yDen := xp3 + k42 * xp2 + k41 * xp + k40
  -- `x = x_num / x_den` and `y = y' * y_num / y_den`, as the affine point with `Z = 1`.
  if xDen.isZero || yDen.isZero then G2.zero else
      { x := xNum / xDen, y := yp * yNum / yDen, z := Fp2.one }

end Affine

local notation "I" => (Fp2.i : Fp2)

/-! ## The isogeny as written is the model of Appendix E.3 -/

/-- The `p` of RFC 9380 §8.8.2 is zero in `Fp2`. -/
private theorem natCast_p : ((Rfc9380Iso.p : ℕ) : Fp2) = 0 := by
  rw [Fp2.natCast_eq]
  decide_eq_at_model [Rfc9380Iso.p]

/-- The prime of the implementation is the `p` that RFC 9380 §8.8.2 prints. -/
theorem modulus_eq_spec : Fp.modulus = Rfc9380Iso.p := rfl

/-- `Fp2` has the characteristic `p` of RFC 9380 §8.8.2. -/
theorem charP_fp2 : CharP Fp2 Rfc9380Iso.p :=
  (CharP.charP_iff_prime_eq_zero (modulus_eq_spec ▸ Fp.modulus_prime)).mpr natCast_p

attribute [local instance] charP_fp2

/-- The constant `k_(1,0)` is the one that RFC 9380 Appendix E.3 prints. -/
theorem k10_eq_spec : (k10 : Fp2) = Rfc9380Iso.k10 I := by
  decide_eq_at_model [k10, Rfc9380Iso.k10, Rfc9380Iso.element, Fp2.ofNats, Fp2.natCast_eq]

/-- The constant `k_(1,1)` is the one that RFC 9380 Appendix E.3 prints. -/
theorem k11_eq_spec : (k11 : Fp2) = Rfc9380Iso.k11 I := by
  decide_eq_at_model [k11, Rfc9380Iso.k11, Rfc9380Iso.element, Fp2.ofNats, Fp2.natCast_eq]

/-- The constant `k_(1,2)` is the one that RFC 9380 Appendix E.3 prints. -/
theorem k12_eq_spec : (k12 : Fp2) = Rfc9380Iso.k12 I := by
  decide_eq_at_model [k12, Rfc9380Iso.k12, Rfc9380Iso.element, Fp2.ofNats, Fp2.natCast_eq]

/-- The constant `k_(1,3)` is the one that RFC 9380 Appendix E.3 prints. -/
theorem k13_eq_spec : (k13 : Fp2) = Rfc9380Iso.k13 I := by
  decide_eq_at_model [k13, Rfc9380Iso.k13, Rfc9380Iso.element, Fp2.ofNats, Fp2.natCast_eq]

/-- The constant `k_(2,0)` is the one that RFC 9380 Appendix E.3 prints. -/
theorem k20_eq_spec : (k20 : Fp2) = Rfc9380Iso.k20 I := by
  decide_eq_at_model [k20, Rfc9380Iso.k20, Rfc9380Iso.element, Fp2.ofNats, Fp2.natCast_eq]

/-- The constant `k_(2,1)` is the one that RFC 9380 Appendix E.3 prints. -/
theorem k21_eq_spec : (k21 : Fp2) = Rfc9380Iso.k21 I := by
  decide_eq_at_model [k21, Rfc9380Iso.k21, Rfc9380Iso.element, Fp2.ofNats, Fp2.natCast_eq]

/-- The constant `k_(3,0)` is the one that RFC 9380 Appendix E.3 prints. -/
theorem k30_eq_spec : (k30 : Fp2) = Rfc9380Iso.k30 I := by
  decide_eq_at_model [k30, Rfc9380Iso.k30, Rfc9380Iso.element, Fp2.ofNats, Fp2.natCast_eq]

/-- The constant `k_(3,1)` is the one that RFC 9380 Appendix E.3 prints. -/
theorem k31_eq_spec : (k31 : Fp2) = Rfc9380Iso.k31 I := by
  decide_eq_at_model [k31, Rfc9380Iso.k31, Rfc9380Iso.element, Fp2.ofNats, Fp2.natCast_eq]

/-- The constant `k_(3,2)` is the one that RFC 9380 Appendix E.3 prints. -/
theorem k32_eq_spec : (k32 : Fp2) = Rfc9380Iso.k32 I := by
  decide_eq_at_model [k32, Rfc9380Iso.k32, Rfc9380Iso.element, Fp2.ofNats, Fp2.natCast_eq]

/-- The constant `k_(3,3)` is the one that RFC 9380 Appendix E.3 prints. -/
theorem k33_eq_spec : (k33 : Fp2) = Rfc9380Iso.k33 I := by
  decide_eq_at_model [k33, Rfc9380Iso.k33, Rfc9380Iso.element, Fp2.ofNats, Fp2.natCast_eq]

/-- The constant `k_(4,0)` is the one that RFC 9380 Appendix E.3 prints. -/
theorem k40_eq_spec : (k40 : Fp2) = Rfc9380Iso.k40 I := by
  decide_eq_at_model [k40, Rfc9380Iso.k40, Rfc9380Iso.element, Fp2.ofNats, Fp2.natCast_eq]

/-- The constant `k_(4,1)` is the one that RFC 9380 Appendix E.3 prints. -/
theorem k41_eq_spec : (k41 : Fp2) = Rfc9380Iso.k41 I := by
  decide_eq_at_model [k41, Rfc9380Iso.k41, Rfc9380Iso.element, Fp2.ofNats, Fp2.natCast_eq]

/-- The constant `k_(4,2)` is the one that RFC 9380 Appendix E.3 prints. -/
theorem k42_eq_spec : (k42 : Fp2) = Rfc9380Iso.k42 I := by
  decide_eq_at_model [k42, Rfc9380Iso.k42, Rfc9380Iso.element, Fp2.ofNats, Fp2.natCast_eq]

-- The four polynomials of the isogeny as written are those of the model.
private theorem xNum_eq_spec (x : Fp2) :
    k13 * (x * x * x) + k12 * (x * x) + k11 * x + k10 = Rfc9380Iso.xNum I x := by
  rw [k13_eq_spec, k12_eq_spec, k11_eq_spec, k10_eq_spec, Rfc9380Iso.xNum]
  ring

private theorem xDen_eq_spec (x : Fp2) : x * x + k21 * x + k20 = Rfc9380Iso.xDen I x := by
  rw [k21_eq_spec, k20_eq_spec, Rfc9380Iso.xDen]
  ring

private theorem yNum_eq_spec (x : Fp2) :
    k33 * (x * x * x) + k32 * (x * x) + k31 * x + k30 = Rfc9380Iso.yNum I x := by
  rw [k33_eq_spec, k32_eq_spec, k31_eq_spec, k30_eq_spec, Rfc9380Iso.yNum]
  ring

private theorem yDen_eq_spec (x : Fp2) :
    x * x * x + k42 * (x * x) + k41 * x + k40 = Rfc9380Iso.yDen I x := by
  rw [k42_eq_spec, k41_eq_spec, k40_eq_spec, Rfc9380Iso.yDen]
  ring

/-- The point of `G2` that an output of the model stands for.

A missing point is the identity point, and a pair is the affine point with those coordinates. -/
def Affine.pointOfModel : Option (Fp2 × Fp2) → G2
  | none => G2.zero
  | some (a, b) => { x := a, y := b, z := Fp2.one }

/-- The isogeny as written is the map of the model of RFC 9380 Appendix E.3. -/
theorem Affine.isoMapG2_eq_spec (x y : Fp2) :
    Affine.isoMapG2 x y = Affine.pointOfModel (Rfc9380Iso.isoMap I (x, y)) := by
  -- The isogeny as written tests its denominators with a Boolean test for zero.
  have written : Affine.isoMapG2 x y =
      if (Rfc9380Iso.xDen I x).isZero || (Rfc9380Iso.yDen I x).isZero then G2.zero
      else ⟨Rfc9380Iso.xNum I x / Rfc9380Iso.xDen I x,
        y * Rfc9380Iso.yNum I x / Rfc9380Iso.yDen I x, Fp2.one⟩ := by
    unfold Affine.isoMapG2
    dsimp only
    rw [xNum_eq_spec, xDen_eq_spec, yNum_eq_spec, yDen_eq_spec]
  rw [written, Rfc9380Iso.isoMap]
  dsimp only
  -- The two tests agree, since the Boolean test decides equality with zero.
  generalize Rfc9380Iso.xNum I x = xNum
  generalize Rfc9380Iso.xDen I x = xDen
  generalize Rfc9380Iso.yNum I x = yNum
  generalize Rfc9380Iso.yDen I x = yDen
  have test : (xDen.isZero || yDen.isZero) = true ↔ xDen = 0 ∨ yDen = 0 := by
    rw [Bool.or_eq_true, Fp2.isZero_iff, Fp2.isZero_iff]
  split_ifs with isZero zero zero
  · rfl
  · exact absurd (test.mp isZero) zero
  · exact absurd (test.mpr zero) isZero
  · rfl

/-! ## The isogeny sends `E'` to the twist -/

private def xn (x : Fp2) := x ^ 3 + (12 - 12 * I) * x ^ 2 - 24 * I * x + 304 + 304 * I
private def yn (x : Fp2) := -x ^ 3 + (-18 + 18 * I) * x ^ 2 + 264 * I * x + 752 + 752 * I
private def d (x : Fp2) := x + 6 - 6 * I

-- The denominator `x_den` is `d(x)^2`.
private theorem xDen_eq (x : Fp2) : x * x + k21 * x + k20 = (d x) ^ 2 :=
  (xDen_eq_spec x).trans (Rfc9380Iso.xDen_eq Fp2.i_sq x)

-- The denominator `y_den` is `d(x)^3`.
private theorem yDen_eq (x : Fp2) :
    x * x * x + k42 * (x * x) + k41 * x + k40 = (d x) ^ 3 :=
  (yDen_eq_spec x).trans (Rfc9380Iso.yDen_eq Fp2.i_sq x)

-- The denominators `9` and `27` of the constants are not zero in `Fp2`.
private theorem nine_ne_zero : (9 : Fp2) ≠ 0 := by decide_eq_at_model []

private theorem twentySeven_ne_zero : (27 : Fp2) ≠ 0 := by decide_eq_at_model []

private theorem xNum_eq (x : Fp2) :
    k13 * (x * x * x) + k12 * (x * x) + k11 * x + k10 = xn x / 9 := by
  rw [xNum_eq_spec, eq_div_iff nine_ne_zero, mul_comm, Rfc9380Iso.nine_mul_xNum]
  unfold xn
  ring

private theorem yNum_eq (x : Fp2) :
    k33 * (x * x * x) + k32 * (x * x) + k31 * x + k30 = yn x / 27 := by
  rw [yNum_eq_spec, eq_div_iff twentySeven_ne_zero, mul_comm, Rfc9380Iso.twentySeven_mul_yNum]
  unfold yn
  ring

open scoped EthLib.Cryptography.Bls.Fp

/-- `4 + 4*i` has norm `32 = 16 * 2`, so it has no square root in `Fp2`. -/
private theorem pole_not_on_curve (y : Fp2) : y * y ≠ 4 + 4 * I := by
  intro hy
  have hn := congrArg Fp2.norm hy
  rw [Fp2.norm_mul, show Fp2.norm (4 + 4 * I) = Fp.ofNat 32 by
    decide_eq_at_model [Fp2.norm, Fp2.add_c0, Fp2.add_c1, Fp2.mul_c0, Fp2.mul_c1, Fp2.i_c0,
      Fp2.i_c1]] at hn
  have hz := congrArg Fp.toZMod hn
  push_toZMod at hz
  apply Fp.sq_ne_two (Fp.toZMod (Fp2.norm y) / 4)
  have h4 : (4 : ZMod Fp.modulus) ≠ 0 := by decide
  field_simp [h4]
  linear_combination hz

-- The equation of `E'` at a point, with the constants of RFC 9380 §8.8.2 written out.
private theorem curve_spec {x y : Fp2} (h : y * y = swuG x) :
    y ^ 2 = x ^ 3 + 240 * I * x + 1012 * (1 + I) := by
  unfold swuG at h
  rw [Aprime_eq_spec, Bprime_eq_spec] at h
  linear_combination h

-- No point of `E'` is at the pole, since `4 (1 + I)` is not a square.
private theorem ne_pole {x y : Fp2} (h : y * y = swuG x) : x ≠ -6 + 6 * I :=
  Rfc9380Iso.ne_pole_of_not_isSquare Fp2.i_sq
    (fun ⟨r, hr⟩ => pole_not_on_curve r (by rw [← hr]; ring)) (curve_spec h)

private theorem d_ne_zero {x y : Fp2} (h : y * y = swuG x) : d x ≠ 0 := by
  intro hd
  exact ne_pole h (by unfold d at hd; linear_combination hd)

-- Off the pole, the isogeny gives the affine point of its rational map.
private theorem isoMapG2_eq {x y : Fp2} (hd : d x ≠ 0) :
    Affine.isoMapG2 x y =
        { x := xn x / (9 * (d x) ^ 2), y := y * yn x / (27 * (d x) ^ 3), z := Fp2.one } := by
  have h2 : ((d x) ^ 2).isZero = false :=
    Bool.eq_false_iff.mpr fun h => pow_ne_zero 2 hd (Fp2.isZero_iff.mp h)
  have h3 : ((d x) ^ 3).isZero = false :=
    Bool.eq_false_iff.mpr fun h => pow_ne_zero 3 hd (Fp2.isZero_iff.mp h)
  unfold Affine.isoMapG2
  dsimp only
  rw [xDen_eq, yDen_eq, xNum_eq, yNum_eq, h2, h3]
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, G1.mk.injEq]
  exact ⟨by ring, by ring, trivial⟩

/-- The isogeny sends every affine point of `E'` to an affine point of the twist.

Its denominators never vanish on `E'`, so it never returns the identity there.
-/
theorem Affine.isoMapG2_curve_eq {x y : Fp2} (h : y * y = swuG x) :
    ∃ a b, Affine.isoMapG2 x y = { x := a, y := b, z := Fp2.one } ∧
      b * b = a * a * a + G2.bTwist := by
  -- The model sends the point to a point of `y^2 = x^3 + 4 (1 + I)`.
  obtain ⟨a, b, model, curve⟩ := Rfc9380Iso.isoMap_curve Fp2.i_sq (curve_spec h) (ne_pole h)
  refine ⟨a, b, by rw [Affine.isoMapG2_eq_spec, model]; rfl, ?_⟩
  have hb : G2.bTwist = 4 + 4 * I := by decide_eq_at_model [G2.map_bTwist]
  rw [hb]
  linear_combination curve

/-- Mapping a source-curve point produces a nonsingular `G2` point. -/
theorem Affine.isoMapG2_valid {x y : Fp2} (h : y * y = swuG x) :
    G2.Valid (Affine.isoMapG2 x y) := by
  obtain ⟨a, b, he, hc⟩ := Affine.isoMapG2_curve_eq h
  rw [he]
  exact G2.valid_of_affine_equation hc

/-- The isogeny sends every output of the SSWU map to a nonsingular `G2` point. -/
theorem Affine.simpleSwu_isoMapG2_valid {u : Fp2} {p : Fp2 × Fp2}
    (h : Affine.simpleSwu u = .ok p) : G2.Valid (Affine.isoMapG2 p.1 p.2) :=
  Affine.isoMapG2_valid (Affine.simpleSwu_curve_eq h)

/-! ## The isogeny of the specification, in Jacobian coordinates -/

-- The square of an element is its product by itself.
private theorem square_eq_mul' (a : Fp2) : FieldOps.square a = a * a := by
  rw [Cryptography.Fp2.fieldOps_square, Cryptography.Fp2.square_eq Fp.embedding]

-- At `(x t, t, y)`, the Jacobian isogeny is the affine point scaled by `x_den y_den`.
open WeierstrassCurve.Jacobian in
private theorem isoMapG2_jacobian (x t y : Fp2) (ht : t ≠ 0) (h : y * y = swuG x) :
    G2.Valid (isoMapG2 (x * t, t, y)) ∧
      G2.toPoint (isoMapG2 (x * t, t, y)) = G2.toPoint (Affine.isoMapG2 x y) := by
  have hdx := d_ne_zero h
  -- Each homogenized polynomial is the affine one times `t^3`.
  have hB : (x * t * (x * t) + k21 * (x * t * t) + k20 * (t * t)) * t = t ^ 3 * d x ^ 2 := by
    rw [← xDen_eq]; ring
  have hD : x * t * (x * t) * (x * t) + k42 * (x * t * (x * t) * t) + k41 * (x * t * (t * t)) +
      k40 * (t * t * t) = t ^ 3 * d x ^ 3 := by
    rw [← yDen_eq]; ring
  have hA : k13 * (x * t * (x * t) * (x * t)) + k12 * (x * t * (x * t) * t) +
      k11 * (x * t * (t * t)) + k10 * (t * t * t) = t ^ 3 * (xn x / 9) := by
    rw [← xNum_eq]; ring
  have hC : k33 * (x * t * (x * t) * (x * t)) + k32 * (x * t * (x * t) * t) +
      k31 * (x * t * (t * t)) + k30 * (t * t * t) = t ^ 3 * (yn x / 27) := by
    rw [← yNum_eq]; ring
  have hB0 : t ^ 3 * d x ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 3 ht) (pow_ne_zero 2 hdx)
  have hD0 : t ^ 3 * d x ^ 3 ≠ 0 := mul_ne_zero (pow_ne_zero 3 ht) (pow_ne_zero 3 hdx)
  have hBz : (t ^ 3 * d x ^ 2).isZero = false :=
    Bool.eq_false_iff.mpr fun h => hB0 (Fp2.isZero_iff.mp h)
  have hDz : (t ^ 3 * d x ^ 3).isZero = false :=
    Bool.eq_false_iff.mpr fun h => hD0 (Fp2.isZero_iff.mp h)
  simp only [isoMapG2, square_eq_mul', hA, hB, hC, hD, hBz, hDz, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte]
  rw [isoMapG2_eq hdx]
  have hv : G2.Valid ⟨xn x / (9 * (d x) ^ 2), y * yn x / (27 * (d x) ^ 3), Fp2.one⟩ :=
    isoMapG2_eq hdx ▸ Affine.isoMapG2_valid h
  have hu : IsUnit (t ^ 3 * d x ^ 2 * (t ^ 3 * d x ^ 3)) := (mul_ne_zero hB0 hD0).isUnit
  have h9 := nine_ne_zero
  have h27 := twentySeven_ne_zero
  have hr := G2.rep_eq_smul
    (t ^ 3 * (xn x / 9) * (t ^ 3 * d x ^ 2) * (t ^ 3 * d x ^ 3 * (t ^ 3 * d x ^ 3)))
    (y * (t ^ 3 * (yn x / 27)) * (t ^ 3 * d x ^ 3 * (t ^ 3 * d x ^ 3)) *
      (t ^ 3 * d x ^ 2 * (t ^ 3 * d x ^ 2) * (t ^ 3 * d x ^ 2)))
    (t ^ 3 * d x ^ 2 * (t ^ 3 * d x ^ 3)) (xn x / (9 * (d x) ^ 2))
    (y * yn x / (27 * (d x) ^ 3)) (by field_simp) (by field_simp)
  refine ⟨?_, ?_⟩
  · show G2.curve.Nonsingular (G2.rep _)
    rw [hr, nonsingular_smul _ hu]
    exact hv
  · show Point.toAffine G2.curve (G2.rep _) = Point.toAffine G2.curve (G2.rep _)
    rw [hr]
    exact Point.toAffine_of_equiv (smul_equiv _ hu)

/-- At a point `(xn / xd, y)` of `E'`, the Jacobian isogeny gives the point of the affine one. -/
theorem isoMapG2_valid_toPoint {p : Fp2 × Fp2 × Fp2} (hd : p.2.1 ≠ 0)
    (h : p.2.2 * p.2.2 = swuG (p.1 / p.2.1)) :
    G2.Valid (isoMapG2 p) ∧
      G2.toPoint (isoMapG2 p) = G2.toPoint (Affine.isoMapG2 (p.1 / p.2.1) p.2.2) := by
  obtain ⟨n, t, y⟩ := p
  dsimp only at hd h ⊢
  have he := isoMapG2_jacobian (n / t) t y hd h
  rwa [div_mul_cancel₀ n hd] at he

/-- The isogeny sends every output of the SSWU map to a nonsingular `G2` point. -/
theorem simpleSwu_isoMapG2_valid (u : Fp2) : G2.Valid (isoMapG2 (simpleSwu u)) :=
  (isoMapG2_valid_toPoint (simpleSwu_xd_ne_zero u) (simpleSwu_curve_eq u)).1

-- Stated on a variable triple, so that neither the elaborator nor the kernel unfolds the map.
private theorem exists_affine_of {u : Fp2} {p : Fp2 × Fp2 × Fp2}
    (h : Affine.simpleSwu u = .ok (p.1 / p.2.1, p.2.2)) (hd : p.2.1 ≠ 0)
    (hc : p.2.2 * p.2.2 = swuG (p.1 / p.2.1)) :
    ∃ q, Affine.simpleSwu u = .ok q ∧
      G2.toPoint (isoMapG2 p) = G2.toPoint (Affine.isoMapG2 q.1 q.2) :=
  ⟨_, h, (isoMapG2_valid_toPoint hd hc).2⟩

/-- The SSWU map then the isogeny give the point of §6.6.2 and Appendix E.3 as written.

Both points are valid, by the two theorems above. -/
theorem toPoint_isoMapG2_simpleSwu (u : Fp2) :
    ∃ p, Affine.simpleSwu u = .ok p ∧
      G2.toPoint (isoMapG2 (simpleSwu u)) = G2.toPoint (Affine.isoMapG2 p.1 p.2) :=
  exists_affine_of (simpleSwu_eq_affine u) (simpleSwu_xd_ne_zero u) (simpleSwu_curve_eq u)

end EthLib.Cryptography.Bls.HashToCurve
