module

public import EthLib.Cryptography.Proofs.Bls.HashToCurve
public import EthLib.Cryptography.Proofs.Bls.TwistFrobenius
public import EthLib.Cryptography.Proofs.Models.Rfc9380Sswu

/-!
# Proofs: the map of the hash to G2 is the simplified SWU map of RFC 9380

Source: RFC 9380 §4.1, §6.6.2 and §8.8.2.

The map of §6.6.2 as written equals the model over the library's `Fp2`, with the §8.8.2 constants.

It does so for every choice of square root, since `Z` and `g(B' / (Z A'))` meet the side conditions.

The library's `sgn0` is the `sgn0` of §4.1 for `m = 2`, read on the coordinates in `ZMod p`.

With the model of the 3-isogeny of Appendix E.3, the two maps give the point of both models.
-/

@[expose] public section

namespace EthLib.Cryptography.Bls.HashToCurve

open EthLib.Cryptography.Bls
open EthLib.Cryptography.Models

/-! ## The constants of §8.8.2 -/

/-- `Z = -(2 + I)`, RFC 9380 §8.8.2. -/
theorem Z_eq_spec : (Z : Fp2) = -(2 + Fp2.i) := by
  decide_eq_at_model [Z]

/-- `A' = 240 * I`, RFC 9380 §8.8.2. -/
theorem Aprime_eq_spec : (Aprime : Fp2) = 240 * Fp2.i := by
  decide_eq_at_model [Aprime]

/-- `B' = 1012 * (1 + I)`, RFC 9380 §8.8.2. -/
theorem Bprime_eq_spec : (Bprime : Fp2) = 1012 * (1 + Fp2.i) := by
  decide_eq_at_model [Bprime, Fp2.ofNats]

/-- `B' = 1012 * (1 + I)` is not zero, as §6.6.2 asks of `B`. -/
theorem bprime_ne_zero : Bprime ≠ (0 : Fp2) := by
  decide_eq_at_model [Bprime, Fp2.ofNats]

/-! ## The side conditions of §6.6.2 for `E'` -/

/-- The `Z = -(2 + i)` of RFC 9380 §8.8.2 is not a square in `Fp2`, as §6.6.2 requires.

A root `r` of `Z` makes `N(Z)` the square of `N(r)`, and `-N(Z)` is a square in `Fp`.

Then `-1` is a square in `Fp`, which `p ≡ 3 (mod 4)` rules out. -/
theorem Z_not_isSquare : ¬IsSquare (Z : Fp2) := by
  rintro ⟨r, hr⟩
  -- `N(Z)` is `N(r)^2`, and it is not 0, since `Z` is not.
  have hn : Fp2.norm (Z : Fp2) = Fp2.norm r * Fp2.norm r := by rw [hr, Fp2.norm_mul]
  have hZ : Fp2.norm (Z : Fp2) ≠ 0 := fun h =>
    absurd ((Fp2.norm_eq_zero_iff _).mp h) (by decide_eq_at_model [Z])
  have hr0 : Fp.toZMod (Fp2.norm r) ≠ 0 := fun h0 =>
    hZ (by rw [hn, Fp.toZMod.injective (h0.trans Fp.toZMod_zero.symm), mul_zero])
  -- The constant squares to `-N(Z)`, so its quotient by `N(r)` squares to `-1`.
  have hs := congrArg Fp.toZMod (sqrtNegNormZ_sq.trans (by rw [hn]))
  push_toZMod at hs
  apply Cryptography.Fp2.zmod_mul_self_ne_neg_one (by decide)
    (Fp.toZMod sqrtNegNormZ / Fp.toZMod (Fp2.norm r))
  field_simp
  linear_combination hs

/-- `g(B' / (Z A'))` is a square in `Fp2`, the other side condition of RFC 9380 §6.6.2. -/
theorem isSquare_g_exceptional :
    IsSquare (Rfc9380Sswu.g (Aprime : Fp2) Bprime (Bprime / (Z * Aprime))) := by
  obtain ⟨c, hc⟩ := exists_sqrt_swuG_exceptional
  refine ⟨c, ?_⟩
  rw [Fp2.sqrt_mul_self hc, Fp2.div_eq_mul_inverse]
  simp only [swuG, Rfc9380Sswu.g]
  ring

/-! ## The map as written is the model -/

/-- A square root of `Fp2` that the model can use: the library's, and 0 off the squares. -/
private noncomputable def sqrtOrZero (a : Fp2) : Fp2 :=
  (Fp2.sqrt a).getD 0

/-- On a square, the root squares back. -/
private theorem sqrtOrZero_mul_self {a : Fp2} (h : IsSquare a) :
    sqrtOrZero a * sqrtOrZero a = a := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨c, hc⟩ := Fp2.sqrt_complete hb.symm
  simp only [sqrtOrZero, hc, Option.getD_some]
  exact Fp2.sqrt_mul_self hc

/-- The first abscissa of the map as written is the model's `x1`, RFC 9380 §6.6.2 steps 1 to 3. -/
theorem swuX1_eq_spec (u : Fp2) : swuX1 u = Rfc9380Sswu.x1 (Aprime : Fp2) Bprime Z u := by
  unfold swuX1
  dsimp only
  have hd : Z * (u * u) * (Z * (u * u)) + Z * (u * u) = (Z : Fp2) ^ 2 * u ^ 4 + Z * u ^ 2 := by
    ring
  rw [hd]
  unfold Rfc9380Sswu.x1
  dsimp only
  by_cases h : (Z : Fp2) ^ 2 * u ^ 4 + Z * u ^ 2 = 0
  · rw [ite_eq_left (Fp2.isZero_iff.mpr h), ite_eq_left (by rw [h, inv_zero])]
  · rw [ite_eq_right (fun t => h (Fp2.isZero_iff.mp t)), ite_eq_right (inv_ne_zero h),
      Fp2.one_eq_one, ← Fp2.inv_eq_inverse]

/-- The second abscissa is the model's `x2`, RFC 9380 §6.6.2 step 5. -/
theorem swuX2_eq_spec (u : Fp2) : swuX2 u = Rfc9380Sswu.x2 (Aprime : Fp2) Bprime Z u := by
  rw [swuX2, swuX1_eq_spec, Rfc9380Sswu.x2]
  ring

/-- `g` of the map as written is the model's `g`. -/
theorem swuG_eq_spec (x : Fp2) : swuG x = Rfc9380Sswu.g (Aprime : Fp2) Bprime x := by
  rw [swuG, Rfc9380Sswu.g]
  ring

/-- The map of §6.6.2 as written gives the point of the model, with the library's square root. -/
private theorem Affine.simpleSwu_eq_map (u : Fp2) :
    Affine.simpleSwu u = .ok (Rfc9380Sswu.map sqrtOrZero Fp2.sgn0 Aprime Bprime Z u) := by
  simp only [Rfc9380Sswu.map, Rfc9380Sswu.x]
  cases h1 : Fp2.sqrt (swuG (swuX1 u)) with
  | some y =>
    -- `g(x1)` has the root `y`, so both take `x1` and the root `y`.
    have square :
        IsSquare (Rfc9380Sswu.g (Aprime : Fp2) Bprime (Rfc9380Sswu.x1 Aprime Bprime Z u)) :=
      ⟨y, by rw [← swuX1_eq_spec, ← swuG_eq_spec, Fp2.sqrt_mul_self h1]⟩
    rw [affine_of_sqrt_x1 u y h1]
    simp only [square, ↓reduceIte]
    rw [← swuX1_eq_spec, ← swuG_eq_spec, sqrtOrZero, h1, Option.getD_some]
  | none =>
    -- `g(x1)` is not a square, so both take `x2`, whose `g` has a root by completeness.
    have notSquare :
        ¬IsSquare (Rfc9380Sswu.g (Aprime : Fp2) Bprime (Rfc9380Sswu.x1 Aprime Bprime Z u)) := by
      rintro ⟨b, hb⟩
      rw [← swuX1_eq_spec, ← swuG_eq_spec] at hb
      exact Fp2.sqrt_eq_none_iff.mp h1 b hb.symm
    obtain ⟨y, h2⟩ := (simpleSwu_sqrt_complete u).resolve_left (fun ⟨_, h⟩ => by simp [h1] at h)
    rw [affine_of_sqrt_x2 u y h1 h2]
    simp only [notSquare, ↓reduceIte]
    rw [← swuX2_eq_spec, ← swuG_eq_spec, sqrtOrZero, h2, Option.getD_some]

/-- The map of §6.6.2 as written gives the point of the model, for every choice of square root.

The side conditions of §6.6.2 hold for `E'`, so the model's point does not depend on the root. -/
theorem Affine.simpleSwu_eq_map_of_sqrt {sqrt : Fp2 → Fp2}
    (hsqrt : ∀ a, IsSquare a → sqrt a * sqrt a = a) (u : Fp2) :
    Affine.simpleSwu u = .ok (Rfc9380Sswu.map sqrt Fp2.sgn0 Aprime Bprime Z u) := by
  rw [Affine.simpleSwu_eq_map, Rfc9380Sswu.map_eq_of_sqrt (fun _ h => sqrtOrZero_mul_self h) hsqrt
    Fp2.sgn0 (fun _ hy => sgn0_neg_ne hy) Z_not_isSquare isSquare_g_exceptional]

/-- `sgn0` of the library is `sgn0` of RFC 9380 §4.1 for `m = 2`, on the coordinates in `ZMod p`. -/
theorem sgn0_eq_spec (y : Fp2) :
    Fp2.sgn0 y = Rfc9380Sswu.sgn0Fp2 (Fp.toZMod y.c0) (Fp.toZMod y.c1) := by
  have zero : y.c0.isZero = (Fp.toZMod y.c0 == 0) := by
    rw [Bool.eq_iff_iff, Fp.isZero_iff, beq_iff_eq, ← Fp.toZMod_zero]
    exact Fp.toZMod.injective.eq_iff.symm
  simp only [Fp2.sgn0, Rfc9380Sswu.sgn0Fp2, Fp.baseField_sgn0, Fp.baseField_isZero, Fp.val_eq,
    zero]

/-- The map of §6.6.2 as written gives the model's point, for every root.

The model has `sgn0` of §4.1.

Its constants are those of §8.8.2: `A' = 240 * I`, `B' = 1012 * (1 + I)` and `Z = -(2 + I)`. -/
theorem Affine.simpleSwu_eq_map_rfc {sqrt : Fp2 → Fp2}
    (hsqrt : ∀ a, IsSquare a → sqrt a * sqrt a = a) (u : Fp2) :
    Affine.simpleSwu u = .ok (Rfc9380Sswu.map sqrt
      (fun y => Rfc9380Sswu.sgn0Fp2 (Fp.toZMod y.c0) (Fp.toZMod y.c1))
      (240 * Fp2.i) (1012 * (1 + Fp2.i)) (-(2 + Fp2.i)) u) := by
  rw [Affine.simpleSwu_eq_map_of_sqrt hsqrt, ← funext sgn0_eq_spec, Aprime_eq_spec, Bprime_eq_spec,
    Z_eq_spec]

/-- The specification's map of §6.6.2, read in affine coordinates, is the model's point.

The model has `sgn0` of §4.1 and the constants of §8.8.2, and the point holds for every root. -/
theorem simpleSwu_eq_map_rfc {sqrt : Fp2 → Fp2} (hsqrt : ∀ a, IsSquare a → sqrt a * sqrt a = a)
    (u : Fp2) :
    ((simpleSwu u).1 / (simpleSwu u).2.1, (simpleSwu u).2.2) =
      Rfc9380Sswu.map sqrt (fun y => Rfc9380Sswu.sgn0Fp2 (Fp.toZMod y.c0) (Fp.toZMod y.c1))
        (240 * Fp2.i) (1012 * (1 + Fp2.i)) (-(2 + Fp2.i)) u :=
  -- The specification's map gives the point of the map as written, which is the model's.
  Except.ok.inj ((simpleSwu_eq_affine u).symm.trans (Affine.simpleSwu_eq_map_rfc hsqrt u))

/-! ## The two maps of §6.6.3 -/

/-- The specification's map before cofactor clearing gives the point of the models of RFC 9380.

It is the isogeny of Appendix E.3 at the point of the map of §6.6.2, as §6.6.3 composes them.

The point holds for every choice of square root. -/
theorem toPoint_isoMapG2_simpleSwu_eq_spec {sqrt : Fp2 → Fp2}
    (hsqrt : ∀ a, IsSquare a → sqrt a * sqrt a = a) (u : Fp2) :
    G2.toPoint (isoMapG2 (simpleSwu u)) =
      G2.toPoint (Affine.pointOfModel (Rfc9380Iso.isoMap Fp2.i
        (Rfc9380Sswu.map sqrt (fun y => Rfc9380Sswu.sgn0Fp2 (Fp.toZMod y.c0) (Fp.toZMod y.c1))
          (240 * Fp2.i) (1012 * (1 + Fp2.i)) (-(2 + Fp2.i)) u))) := by
  obtain ⟨point, written, eq⟩ := toPoint_isoMapG2_simpleSwu u
  -- The point of the map as written is the point of the model.
  have model := Except.ok.inj (written.symm.trans (Affine.simpleSwu_eq_map_rfc hsqrt u))
  rw [eq, Affine.isoMapG2_eq_spec, ← model]

end EthLib.Cryptography.Bls.HashToCurve
