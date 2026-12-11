module

public import EthLib.Cryptography.Proofs.X25519.SmallOrder
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Proofs: X25519 on the quadratic twist of Curve25519

X25519 accepts every u-coordinate, and only some are u-coordinates of points of Curve25519.

Each of the others is the u-coordinate of a point of the quadratic twist of the curve.

On the twist too, X25519 returns the u-coordinate of the multiple by the clamped scalar.

The curve and its twist are those of [RFC 7748 §4.1][rfc4].

[rfc4]: https://www.rfc-editor.org/rfc/rfc7748#section-4.1
-/

@[expose] public section

namespace EthLib.Cryptography.X25519

open MontgomeryCurve WeierstrassCurve.Affine

/-- The quadratic twist of Curve25519, `2 v^2 = u^3 + 486662 u^2 + u`.

It is a twist because `2` is not a square modulo `p = 2^255 - 19`. -/
abbrev curve25519Twist : WeierstrassCurve.Affine (ZMod modulus) :=
  twist (486662 : ZMod modulus) 2

/-- `2` is not a square modulo `p`, since `p` is 5 modulo 8. -/
theorem not_isSquare_two : ¬IsSquare (2 : ZMod modulus) := by
  rw [ZMod.exists_sq_eq_two_iff (by decide)]
  decide

/-- `2` is not zero modulo `p`. -/
private theorem two_ne_zero' : (2 : ZMod modulus) ≠ 0 :=
  fun zero => not_isSquare_two (by rw [zero]; exact IsSquare.zero)

/-- A u-coordinate at which the right side of the curve equation is a square is on the curve. -/
theorem exists_uCoord_eq_of_isSquare {u : ZMod modulus}
    (square : IsSquare (u * u * u + 486662 * u * u + u)) :
    ∃ P : curve25519.Point, uCoord P = u := by
  obtain ⟨v, eq⟩ := square
  exact ⟨.some u v ((equation_iff_nonsingular_of_Δ_ne_zero
    (by rw [discriminant_eq]; decide)).mp ((equation_iff _ _ _).mpr eq.symm)), rfl⟩

/-- A u-coordinate at which that right side is not a square is on the twist. -/
theorem exists_twistUCoord_eq_of_not_isSquare {u : ZMod modulus}
    (notSquare : ¬IsSquare (u * u * u + 486662 * u * u + u)) :
    ∃ Q : curve25519Twist.Point, twistUCoord 2 Q = u := by
  -- The product of two values that are not squares is a square.
  obtain ⟨w, eq⟩ : IsSquare ((u * u * u + 486662 * u * u + u) * 2) := by
    rw [← quadraticChar_one_iff_isSquare
      (mul_ne_zero (fun zero => notSquare (by rw [zero]; exact IsSquare.zero)) two_ne_zero'),
      map_mul,
      quadraticChar_neg_one_iff_not_isSquare.mpr notSquare,
      quadraticChar_neg_one_iff_not_isSquare.mpr not_isSquare_two]
    rfl
  -- So half of that right side is the square of `w / 2`.
  have half : 2 * (w / 2 * (w / 2)) = u * u * u + 486662 * u * u + u := by
    have two := two_ne_zero'
    field_simp
    linear_combination -eq
  exact ⟨.some (2 * u) (2 ^ 2 * (w / 2)) ((equation_iff_nonsingular_of_Δ_ne_zero
    (by rw [twist_discriminant_eq]; decide)).mp ((twist_equation_iff two_ne_zero' _ _).mpr half)),
    by simp [twistUCoord, two_ne_zero']⟩

/-- X25519 of every input is the u-coordinate of a multiple of a point of the curve or the twist.

The point has the decoded input as its u-coordinate, and the multiple is by the clamped scalar. -/
theorem x25519_eq_curve_or_twist (key u : Key) :
    (∃ P : curve25519.Point, uCoord P = toZMod (decodeUCoordinate u) ∧
        x25519 key u = encodeUCoordinate (toZMod.symm (uCoord (decodeScalar key • P)))) ∨
      ∃ Q : curve25519Twist.Point, twistUCoord 2 Q = toZMod (decodeUCoordinate u) ∧
        x25519 key u =
          encodeUCoordinate (toZMod.symm (twistUCoord 2 (decodeScalar key • Q))) := by
  by_cases zero : toZMod (decodeUCoordinate u) = 0
  · -- The point at infinity has the u-coordinate `0`, and so has each of its multiples.
    refine .inl ⟨0, zero.symm, ?_⟩
    rw [nsmul_zero]
    exact x25519_eq_encodeUCoordinate_zero_of_decodeUCoordinate_eq_zero key u
      ((map_eq_zero_iff _ toZMod.injective).mp zero)
  · by_cases square : IsSquare (toZMod (decodeUCoordinate u) * toZMod (decodeUCoordinate u) *
        toZMod (decodeUCoordinate u) + 486662 * toZMod (decodeUCoordinate u) *
        toZMod (decodeUCoordinate u) + toZMod (decodeUCoordinate u))
    · obtain ⟨P, eq⟩ := exists_uCoord_eq_of_isSquare square
      refine .inl ⟨P, eq, ?_⟩
      rw [← x25519_encodeUCoordinate key P (eq ▸ zero), eq, toZMod.symm_apply_apply,
        x25519_encodeUCoordinate_decodeUCoordinate]
    · obtain ⟨Q, eq⟩ := exists_twistUCoord_eq_of_not_isSquare square
      refine .inr ⟨Q, eq, ?_⟩
      rw [← x25519_encodeUCoordinate_twist two_ne_zero' key Q (eq ▸ zero), eq,
        toZMod.symm_apply_apply, x25519_encodeUCoordinate_decodeUCoordinate]

/-- X25519 of the u-coordinate of a point of the twist whose order divides 8 is 32 zero bytes.

This holds for every key, and for any encoding that decodes to the u-coordinate of the point. -/
theorem x25519_eq_encodeUCoordinate_zero_of_eight_smul_eq_zero_twist (key u : Key)
    (Q : curve25519Twist.Point) (hu : toZMod (decodeUCoordinate u) = twistUCoord 2 Q)
    (h8 : 8 • Q = 0) : x25519 key u = encodeUCoordinate 0 := by
  by_cases hQ : twistUCoord 2 Q = 0
  · -- The input decodes to `0`, and the ladder from `0` ends in `0` for every key.
    exact x25519_eq_encodeUCoordinate_zero_of_decodeUCoordinate_eq_zero key u
      ((map_eq_zero_iff _ toZMod.injective).mp (hu.trans hQ))
  · -- A clamped scalar is a multiple of 8, so it sends the point to the point at infinity.
    rw [← x25519_encodeUCoordinate_decodeUCoordinate,
      ← toZMod.symm_apply_apply (decodeUCoordinate u), hu,
      x25519_encodeUCoordinate_twist two_ne_zero' key Q hQ, decodeScalar_nsmul_eq_zero key h8]
    rfl

end EthLib.Cryptography.X25519
