module

public import EthLib.Cryptography.Proofs.Bls.FinalExponentiation

/-!
# Proofs: the steps of the Miller loop

The Miller loop keeps its point on the twist and multiplies by sparse line values.

A step of the textbook loop multiplies by a line through untwisted points, at the point `P`.

Each step here multiplies by that line times `c w^3`, with `c` in `Fp2`.

The theorems need `T` finite, and `Y ≠ 0` to double or an `x` other than that of `Q` to add.

Then `c` is not zero, and the final exponentiation sends `c w^3` to 1.
-/

@[expose] public section

namespace EthLib.Cryptography.Bls

open TwistFrobenius

/-- The line through `(X, Y)` with slope `m`, at the point `(xp, yp)` of `G1`. -/
noncomputable def lineAt (X Y m : Fp12) (xp yp : Fp) : Fp12 :=
  (fpToFp12 (Fp.toZMod yp) - Y) - m * (fpToFp12 (Fp.toZMod xp) - X)

/-- The untwist of the affine point `(x, y)` of the twist: `(x w^(-2), y w^(-3))`. -/
noncomputable def untwist (x y : Fp2) : Fp12 × Fp12 :=
  (fp2ToFp12 x * w⁻¹ ^ 2, fp2ToFp12 y * w⁻¹ ^ 3)

private theorem lineValue_eq (c0 c2 c3 : Fp2) :
    lineValue c0 c2 c3 = fp2ToFp12 c0 + fp2ToFp12 c2 * w ^ 2 + fp2ToFp12 c3 * w ^ 3 := by
  rw [Fp12.eq_sum (lineValue c0 c2 c3)]
  simp only [lineValue, Fp2.zero_eq_zero, map_zero, zero_mul, add_zero]

/-- The product with a line value is the product with the sparse element it builds. -/
theorem mulLine_eq (f : Fp12) (c0 c2 c3 : Fp2) : f.mulLine c0 c2 c3 = f * lineValue c0 c2 c3 := by
  -- The sum of the two halves of the line is the sparse element of the second product.
  have halves : (⟨c0, c2 + c3, 0⟩ : Fp6) = ⟨c0, c2, 0⟩ + ⟨0, c3, 0⟩ := by
    apply Fp6.ext <;> simp
  apply Fp12.ext <;>
    simp only [Fp12.mulLine, lineValue, Fp12.mul_c0, Fp12.mul_c1, Fp6.mulBy01_eq,
      Fp6.mulBy1_eq, Fp6.mulByV_eq, Fp2.zero_eq_zero, halves]

/-- The inclusion of `ZMod p` into `Fp12` at the image of `a` goes through `Fp2`. -/
private theorem fpToFp12_eq (a : Fp) : fpToFp12 (Fp.toZMod a) = fp2ToFp12 (Fp2.ofFp a) := by
  rw [← fpToFp2_apply]
  rfl

/-- The inclusion of `Fp2` into `Fp12` maps nonzero elements to nonzero elements. -/
theorem TwistFrobenius.fp2ToFp12_ne_zero {a : Fp2} (h : a ≠ 0) : fp2ToFp12 a ≠ 0 :=
  (map_ne_zero fp2ToFp12).mpr h

private theorem two_ne_zero' : (2 : Fp12) ≠ 0 := by
  rw [← map_ofNat fp2ToFp12 2]
  exact fp2ToFp12_ne_zero (by decide_eq_at_model [])

/-- The doubling step multiplies `f` by the tangent at the untwist of `T`, times `c w^3`.

Here `T = (X, Y, Z)` is a finite point with `Y ≠ 0`, and `c = 2 Y Z^3`. -/
theorem doubleLine_eval {T : G2} (hz : T.z ≠ 0) (hy : T.y ≠ 0) (xp yp : Fp) (f : Fp12) :
    let X := (untwist (T.x / T.z ^ 2) (T.y / T.z ^ 3)).1
    let Y := (untwist (T.x / T.z ^ 2) (T.y / T.z ^ 3)).2
    (doubleLine T).2.eval xp yp f =
      f * (fp2ToFp12 (2 * T.y * T.z ^ 3) * w ^ 3 * lineAt X Y (3 * X ^ 2 / (2 * Y)) xp yp) := by
  intro X Y
  have hw := w_ne_zero
  have hz' := fp2ToFp12_ne_zero hz
  have hy' := fp2ToFp12_ne_zero hy
  have h2 := two_ne_zero'
  have hz0 : FieldOps.isZero T.z = false :=
    Bool.eq_false_iff.mpr fun h => hz (Fp2.isZero_iff.mp h)
  simp only [X, Y, doubleLine, hz0, Bool.false_eq_true, ↓reduceIte, G1.doubleFromSquares,
    MillerLine.eval, mulLine_eq, lineValue_eq, untwist, lineAt, Cryptography.Fp2.fieldOps_square,
    Cryptography.Fp2.square_eq Fp.embedding, Cryptography.Fp2.mulFp_eq Fp.embedding, map_mul,
    map_add, map_sub, map_neg, map_div₀, map_pow, map_ofNat]
  rw [fpToFp12_eq xp, fpToFp12_eq yp]
  field_simp
  ring

/-- The addition step multiplies `f` by the line through the untwists of `T` and `Q`. -/
theorem addLine_eval
    -- A point `T` of the twist, in Jacobian coordinates, and an affine point `Q = (xq, yq)`.
    {T : G2} {xq yq : Fp2}
    -- `T` is a finite point.
    (hz : T.z ≠ 0)
    -- `T` and `Q` have different affine `x`.
    (hx : xq * T.z ^ 2 - T.x ≠ 0)
    -- The coordinates `(xp, yp)` at which the line is evaluated, and the accumulator `f`.
    (xp yp : Fp) (f : Fp12) :
    -- `(X, Y)` is the untwist of the affine form of `T`.
    let X := (untwist (T.x / T.z ^ 2) (T.y / T.z ^ 3)).1
    let Y := (untwist (T.x / T.z ^ 2) (T.y / T.z ^ 3)).2
    -- `(X', Y')` is the untwist of `Q`.
    let X' := (untwist xq yq).1
    let Y' := (untwist xq yq).2
    -- The line of the addition step, applied to `f`, multiplies it by the following.
    (addLine T xq yq).2.eval xp yp f =
      -- It is `c w^3` with `c = (xq z^2 - x) z` for `T = (x, y, z)`, times the line.
      f * (fp2ToFp12 ((xq * T.z ^ 2 - T.x) * T.z) * w ^ 3 *
        -- The line goes through both untwists, with the slope of their chord.
        lineAt X Y ((Y' - Y) / (X' - X)) xp yp) := by
  intro X Y X' Y'
  have hw := w_ne_zero
  have hz' := fp2ToFp12_ne_zero hz
  have hx' : fp2ToFp12 T.z ^ 2 * fp2ToFp12 xq - fp2ToFp12 T.x ≠ 0 := by
    simpa only [map_sub, map_mul, map_pow, mul_comm] using fp2ToFp12_ne_zero hx
  have hd : fp2ToFp12 xq * w⁻¹ ^ 2 - fp2ToFp12 (T.x / T.z ^ 2) * w⁻¹ ^ 2 ≠ 0 := by
    rw [← sub_mul, ← map_sub]
    refine mul_ne_zero (fp2ToFp12_ne_zero ?_) (pow_ne_zero _ (inv_ne_zero hw))
    intro h
    apply hx
    rw [sub_eq_zero] at h ⊢
    rw [h, div_mul_cancel₀ _ (pow_ne_zero _ hz)]
  simp only [X, Y, X', Y', addLine, MillerLine.eval, mulLine_eq, lineValue_eq, untwist, lineAt,
    Cryptography.Fp2.fieldOps_square, Cryptography.Fp2.square_eq Fp.embedding,
    Cryptography.Fp2.mulFp_eq Fp.embedding, map_mul, map_sub, map_neg, map_div₀, map_pow] at hd ⊢
  rw [fpToFp12_eq xp, fpToFp12_eq yp]
  field_simp
  ring

end EthLib.Cryptography.Bls
