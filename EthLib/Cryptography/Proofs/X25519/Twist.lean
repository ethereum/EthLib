module

public import EthLib.Cryptography.Proofs.X25519.Ladder
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Proofs: X25519 on the quadratic twist of Curve25519

A value `u` is the u-coordinate of a point of Curve25519 when `u^3 + 486662 u^2 + u` is a square.

When it is not, `u` is the u-coordinate of a point of the quadratic twist of the curve.

So each input of X25519 decodes to the u-coordinate of a point of one of the two curves.

X25519 returns the u-coordinate of the multiple of that point by the clamped scalar.

No theorem shows that `p - 1`, with `p = 2^255 - 19`, is a u-coordinate of the twist.

No theorem counts the points of either curve.

[RFC 7748 §7][rfc7] says that the ladder accepts a point on the twist.

[rfc7]: https://www.rfc-editor.org/rfc/rfc7748#section-7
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
      (mul_ne_zero (fun zero => notSquare (by rw [zero]; exact IsSquare.zero)) zmod_two_ne_zero),
      map_mul,
      quadraticChar_neg_one_iff_not_isSquare.mpr notSquare,
      quadraticChar_neg_one_iff_not_isSquare.mpr not_isSquare_two]
    rfl
  -- So half of that right side is the square of `w / 2`.
  have half : 2 * (w / 2 * (w / 2)) = u * u * u + 486662 * u * u + u := by
    have two := zmod_two_ne_zero
    field_simp
    linear_combination -eq
  exact ⟨.some (2 * u) (2 ^ 2 * (w / 2)) ((equation_iff_nonsingular_of_Δ_ne_zero
    (by rw [twist_discriminant_eq]; decide)).mp
      ((twist_equation_iff zmod_two_ne_zero _ _).mpr half)),
    by simp [twistUCoord, zmod_two_ne_zero]⟩

/-- X25519 of every input is the u-coordinate of a multiple of a point of the curve or the twist.

The point has the decoded input as its u-coordinate, and the multiple is by the clamped scalar. -/
theorem x25519_eq_curve_or_twist (key u : Key) :
    (∃ P : curve25519.Point, uCoord P = toZMod (decodeUCoordinate u) ∧
        x25519 key u = encodeUCoordinate (toZMod.symm (uCoord (decodeScalar key • P)))) ∨
      ∃ Q : curve25519Twist.Point, twistUCoord 2 Q = toZMod (decodeUCoordinate u) ∧
        x25519 key u =
          encodeUCoordinate (toZMod.symm (twistUCoord 2 (decodeScalar key • Q))) := by
  by_cases square : IsSquare (toZMod (decodeUCoordinate u) * toZMod (decodeUCoordinate u) *
      toZMod (decodeUCoordinate u) + 486662 * toZMod (decodeUCoordinate u) *
      toZMod (decodeUCoordinate u) + toZMod (decodeUCoordinate u))
  · obtain ⟨P, eq⟩ := exists_uCoord_eq_of_isSquare square
    exact .inl ⟨P, eq, x25519_eq_encodeUCoordinate_of_decodeUCoordinate_eq key u P eq.symm⟩
  · obtain ⟨Q, eq⟩ := exists_twistUCoord_eq_of_not_isSquare square
    exact .inr ⟨Q, eq,
      x25519_eq_encodeUCoordinate_of_decodeUCoordinate_eq_twist zmod_two_ne_zero key u Q eq.symm⟩

end EthLib.Cryptography.X25519
