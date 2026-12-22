module

public import EthLib.Cryptography.Proofs.X25519.SmallOrder
public import EthLib.Cryptography.Proofs.X25519.Twist

/-!
# Proofs: the points of small order of Curve25519 and of its twist

A point of Curve25519 has order dividing 8 exactly at four u-coordinates.

They are `0`, `1` and the two u-coordinates of the points of order 8.

A point of the quadratic twist has order dividing 8 exactly when its u-coordinate is `0` or `-1`.

The point at infinity reads as the u-coordinate `0`, as the point `(0, 0)` does.

So X25519 returns 32 zero bytes on each input that decodes to one of these five values.

[RFC 7748 §6.1][rfc6] says that the inputs of small order give that output.

Each square below is certified by a root, and each value that is not a square by `2 s^2`.

[rfc6]: https://www.rfc-editor.org/rfc/rfc7748#section-6.1
-/

@[expose] public section

namespace EthLib.Cryptography.X25519

open MontgomeryCurve WeierstrassCurve.Affine

/-- A u-coordinate of Curve25519 whose points have order 8.

Its encoding in little-endian order starts with the bytes `e0 eb 7a 7c`. -/
def orderEightU₁ : ZMod modulus :=
  325606250916557431795983626356110631294008115727848805560023387167927233504

/-- The other u-coordinate of Curve25519 whose points have order 8, the inverse of the first.

Its encoding in little-endian order starts with the bytes `5f 9c 95 bc`. -/
def orderEightU₂ : ZMod modulus :=
  39382357235489614581723060781553021112529911719440698176882885853963445705823

/-! ## Certificates -/

/-- A square root of `A + 2 = 486664`. -/
private def rootAPlusTwo : ZMod modulus :=
  48802004052532134862652268456126542835229456083994414501085850622543968879637

private theorem rootAPlusTwo_mul_self : rootAPlusTwo * rootAPlusTwo = 486664 := by
  decide

private theorem rootAPlusTwo_ne_zero : rootAPlusTwo ≠ 0 := by
  decide

/-- `A - 2 = 486660` is not a square. -/
private theorem not_isSquare_aSubTwo : ¬IsSquare (486660 : ZMod modulus) :=
  not_isSquare_of_eq_two_mul_mul_self
    (s := 6462791156137597447572594603583335521421577028368964513172908776685738745458)
    (by decide) (by decide)

/-- `-(A - 2)` is not a square. -/
private theorem not_isSquare_neg_aSubTwo : ¬IsSquare (-486660 : ZMod modulus) :=
  not_isSquare_of_eq_two_mul_mul_self
    (s := 15503191157750540949731777256370517505374803871840415119925385758227606813316)
    (by decide) (by decide)

/-- `u^2 + A u + 1` has no root, since `A^2 - 4 = (A - 2) (A + 2)` is not a square. -/
theorem sq_add_mul_add_one_ne_zero (u : ZMod modulus) : u ^ 2 + 486662 * u + 1 ≠ 0 := by
  intro h
  -- Else `A - 2 = ((2 u + A) / w)^2`, with `w^2 = A + 2`.
  refine not_isSquare_aSubTwo ⟨(2 * u + 486662) / rootAPlusTwo, ?_⟩
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero rootAPlusTwo_ne_zero rootAPlusTwo_ne_zero)]
  linear_combination 486660 * rootAPlusTwo_mul_self - 4 * h

/-! ## The u-coordinates `-1` and `1` -/

/-- The right side `u^3 + A u^2 + u` of the curve equation is not a square at `u = -1`.

There it is `A - 2 = 486660`. -/
theorem not_isSquare_curveRhs_neg_one :
    ¬IsSquare ((-1 : ZMod modulus) * -1 * -1 + 486662 * -1 * -1 + -1) := by
  rw [show (-1 : ZMod modulus) * -1 * -1 + 486662 * -1 * -1 + -1 = 486660 by ring]
  exact not_isSquare_aSubTwo

/-- `-1`, that is `p - 1`, is the u-coordinate of a point of the quadratic twist. -/
theorem exists_twistUCoord_eq_neg_one : ∃ Q : curve25519Twist.Point, twistUCoord 2 Q = -1 :=
  exists_twistUCoord_eq_of_not_isSquare not_isSquare_curveRhs_neg_one

/-- No point of Curve25519 has the u-coordinate `-1`, that is `p - 1`. -/
theorem uCoord_ne_neg_one (P : curve25519.Point) : uCoord P ≠ -1 := by
  cases P with
  | zero => simp [uCoord]
  | some u v h =>
    rintro rfl
    exact not_isSquare_curveRhs_neg_one ⟨v, ((equation_iff _ _ _).mp h.1).symm⟩

/-- No point of the twist has the u-coordinate `1`, since `2 v^2 = A + 2` is not solvable. -/
private theorem twistUCoord_ne_one (Q : curve25519Twist.Point) : twistUCoord 2 Q ≠ 1 := by
  cases Q with
  | zero => simp [twistUCoord]
  | some x y h =>
    intro hx
    have hx : x = 2 * 1 := by
      simpa [twistUCoord, div_eq_iff zmod_two_ne_zero] using hx
    subst hx
    have eq := (twist_equation_iff zmod_two_ne_zero 1 (y / 2 ^ 2)).mp (by
      rw [mul_div_cancel₀ _ (pow_ne_zero 2 zmod_two_ne_zero)]
      exact h.1)
    have hy : y / 2 ^ 2 ≠ 0 := by
      rintro hy
      rw [hy] at eq
      revert eq
      decide
    -- Then `2 = (w / v)^2`, with `w^2 = A + 2`.
    refine not_isSquare_two ⟨rootAPlusTwo / (y / 2 ^ 2), ?_⟩
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hy hy)]
    linear_combination eq - rootAPlusTwo_mul_self

/-! ## The u-coordinate of a double -/

/-- The u-coordinate of a double is `0` exactly when `u` is `0`, `1` or `-1`. -/
private theorem double_eq_zero_iff (u : ZMod modulus) :
    (u ^ 2 - 1) ^ 2 / (4 * u * (u ^ 2 + 486662 * u + 1)) = 0 ↔ u = 0 ∨ u = 1 ∨ u = -1 := by
  simp [div_eq_zero_iff, zmod_four_ne_zero, sq_add_mul_add_one_ne_zero, sub_eq_zero, or_comm]

/-- The u-coordinate of a double is `c ≠ 0` exactly when `u ≠ 0` and the quotient is exact. -/
private theorem double_eq_iff {c : ZMod modulus} (hc : c ≠ 0) (u : ZMod modulus) :
    (u ^ 2 - 1) ^ 2 / (4 * u * (u ^ 2 + 486662 * u + 1)) = c ↔
      u ≠ 0 ∧ (u ^ 2 - 1) ^ 2 = c * (4 * u * (u ^ 2 + 486662 * u + 1)) := by
  by_cases hu : u = 0
  · subst hu
    simp [hc.symm]
  rw [div_eq_iff (mul_ne_zero (mul_ne_zero zmod_four_ne_zero hu) (sq_add_mul_add_one_ne_zero u))]
  exact ⟨fun h => ⟨hu, h⟩, fun h => h.2⟩

/-- On the curve, a double has the u-coordinate `1` exactly at the two u-coordinates of order 8.

The difference of the two sides is `(u - u₁) (u - u₂) ((u - 1)^2 + 2 w u)`.

Here `u₁` and `u₂` are those two u-coordinates, and `w^2 = A + 2`.

Its last factor has no root. -/
private theorem curveQuartic_iff (u : ZMod modulus) :
    (u ^ 2 - 1) ^ 2 = 1 * (4 * u * (u ^ 2 + 486662 * u + 1)) ↔
      u = orderEightU₁ ∨ u = orderEightU₂ := by
  have sum : orderEightU₁ + orderEightU₂ = 2 + 2 * rootAPlusTwo := by decide
  have prod : orderEightU₁ * orderEightU₂ = 1 := by decide
  -- The second quadratic factor would make `w^2 - 2 w` a square.
  have other : ∀ u : ZMod modulus, (u - 1) ^ 2 + 2 * rootAPlusTwo * u ≠ 0 := by
    intro u h
    refine not_isSquare_of_eq_two_mul_mul_self (c := rootAPlusTwo ^ 2 - 2 * rootAPlusTwo)
      (s := 13510588998977268003521228492518362371280055065109614044954774560637382782607)
      (by decide) (by decide) ⟨u - 1 + rootAPlusTwo, ?_⟩
    linear_combination -h
  have factor : (u ^ 2 - 1) ^ 2 - 1 * (4 * u * (u ^ 2 + 486662 * u + 1)) =
      (u - orderEightU₁) * (u - orderEightU₂) * ((u - 1) ^ 2 + 2 * rootAPlusTwo * u) := by
    linear_combination (4 * u ^ 2) * rootAPlusTwo_mul_self +
      ((u - 1) ^ 2 + 2 * rootAPlusTwo * u) * (u * sum - prod)
  rw [← sub_eq_zero, factor, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  simp [other u]

/-- On the twist, no double has the u-coordinate `-1`.

The sum of the two sides is `(u + 1)^4 + 4 (A - 2) u^2`, with no root as `-(A - 2)` is no square. -/
private theorem twistQuartic_ne (u : ZMod modulus) :
    (u ^ 2 - 1) ^ 2 ≠ -1 * (4 * u * (u ^ 2 + 486662 * u + 1)) := by
  intro h
  by_cases hu : u = 0
  · subst hu
    revert h
    decide
  have h2u : 2 * u ≠ 0 := mul_ne_zero zmod_two_ne_zero hu
  refine not_isSquare_neg_aSubTwo ⟨(u + 1) ^ 2 / (2 * u), ?_⟩
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero h2u h2u)]
  linear_combination -h

/-! ## The points of order dividing 8 -/

/-- On the curve, a double has the u-coordinate `0` exactly when `u` is `0`, `1` or `-1`. -/
private theorem uCoord_two_nsmul_eq_zero_iff (P : curve25519.Point) :
    uCoord (2 • P) = 0 ↔ uCoord P = 0 ∨ uCoord P = 1 ∨ uCoord P = -1 := by
  rw [uCoord_two_nsmul zmod_four_ne_zero, double_eq_zero_iff]

/-- On the twist, a double has the u-coordinate `0` exactly when `u` is `0`, `1` or `-1`. -/
private theorem twistUCoord_two_nsmul_eq_zero_iff (Q : curve25519Twist.Point) :
    twistUCoord (2 : ZMod modulus) (2 • Q) = 0 ↔
      twistUCoord 2 Q = 0 ∨ twistUCoord 2 Q = 1 ∨ twistUCoord 2 Q = -1 := by
  rw [twistUCoord_two_nsmul zmod_four_ne_zero zmod_two_ne_zero, double_eq_zero_iff]

/-- On the curve, a double has the u-coordinate `1` exactly at the two u-coordinates of order 8. -/
private theorem uCoord_two_nsmul_eq_one_iff (P : curve25519.Point) :
    uCoord (2 • P) = 1 ↔ uCoord P = orderEightU₁ ∨ uCoord P = orderEightU₂ := by
  rw [uCoord_two_nsmul zmod_four_ne_zero, double_eq_iff one_ne_zero, curveQuartic_iff]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rcases h with h | h <;> rw [h] <;> decide

/-- A point of Curve25519 has order dividing 8 exactly at four u-coordinates.

They are `0`, `1` and the two u-coordinates of the points of order 8.

The point at infinity reads as `0`, as the point `(0, 0)` does. -/
theorem eight_smul_eq_zero_iff_uCoord_mem (P : curve25519.Point) :
    8 • P = 0 ↔ uCoord P ∈ ({0, 1, orderEightU₁, orderEightU₂} : Set (ZMod modulus)) := by
  rw [show 8 • P = 2 • 2 • 2 • P by simp only [smul_smul]; rfl,
    two_nsmul_eq_zero_iff_uCoord_eq_zero zmod_four_ne_zero sq_add_mul_add_one_ne_zero,
    uCoord_two_nsmul_eq_zero_iff, uCoord_two_nsmul_eq_zero_iff, uCoord_two_nsmul_eq_one_iff]
  simp only [uCoord_ne_neg_one, or_false, Set.mem_insert_iff, Set.mem_singleton_iff, or_assoc]

/-- A point of Curve25519 at either u-coordinate of order 8 has order exactly 8.

Its order divides 8, and its fourfold multiple is not the point at infinity. -/
theorem addOrderOf_eq_eight_of_uCoord_mem {P : curve25519.Point}
    (h : uCoord P ∈ ({orderEightU₁, orderEightU₂} : Set (ZMod modulus))) : addOrderOf P = 8 := by
  have h8 : 2 ^ (2 + 1) • P = 0 := (eight_smul_eq_zero_iff_uCoord_mem P).mpr (by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
    tauto)
  have h4 : ¬2 ^ 2 • P = 0 := by
    rw [show 2 ^ 2 • P = 2 • 2 • P by rw [smul_smul]; rfl,
      two_nsmul_eq_zero_iff_uCoord_eq_zero zmod_four_ne_zero sq_add_mul_add_one_ne_zero,
      (uCoord_two_nsmul_eq_one_iff P).mpr h]
    exact one_ne_zero
  simpa using addOrderOf_eq_prime_pow (p := 2) (hp := ⟨Nat.prime_two⟩) h4 h8

/-- A point of the quadratic twist has order dividing 8 exactly at the u-coordinates `0` and `-1`.

The value `-1` is `p - 1`.

The point at infinity reads as `0`, as the point `(0, 0)` does. -/
theorem eight_smul_eq_zero_iff_twistUCoord_mem (Q : curve25519Twist.Point) :
    8 • Q = 0 ↔ twistUCoord 2 Q ∈ ({0, -1} : Set (ZMod modulus)) := by
  have negOne : twistUCoord (2 : ZMod modulus) (2 • Q) ≠ -1 := by
    rw [twistUCoord_two_nsmul zmod_four_ne_zero zmod_two_ne_zero, Ne,
      double_eq_iff (neg_ne_zero.mpr one_ne_zero)]
    exact fun h => twistQuartic_ne _ h.2
  rw [show 8 • Q = 2 • 2 • 2 • Q by simp only [smul_smul]; rfl,
    two_nsmul_eq_zero_iff_twistUCoord_eq_zero zmod_four_ne_zero zmod_two_ne_zero
      sq_add_mul_add_one_ne_zero,
    twistUCoord_two_nsmul_eq_zero_iff, twistUCoord_two_nsmul_eq_zero_iff]
  simp only [twistUCoord_ne_one, negOne, false_or, or_false, Set.mem_insert_iff,
    Set.mem_singleton_iff]

/-- The quadratic twist has no point of order 8.

A point whose order divides 8 has order dividing 4. -/
theorem four_smul_eq_zero_of_eight_smul_eq_zero_twist {Q : curve25519Twist.Point}
    (h : 8 • Q = 0) : 4 • Q = 0 := by
  have hu := (eight_smul_eq_zero_iff_twistUCoord_mem Q).mp h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
  rw [show 4 • Q = 2 • 2 • Q by rw [smul_smul]; rfl,
    two_nsmul_eq_zero_iff_twistUCoord_eq_zero zmod_four_ne_zero zmod_two_ne_zero
      sq_add_mul_add_one_ne_zero,
    twistUCoord_two_nsmul_eq_zero_iff]
  tauto

/-! ## X25519 of an input of small order -/

/-- X25519 returns 32 zero bytes for every key on inputs that decode to five values.

They are `0`, `1`, `-1` and the two u-coordinates of the points of order 8 of the curve.

The decoding masks bit 255 of the input and reduces the value modulo `p`. -/
theorem x25519_eq_encodeUCoordinate_zero_of_mem (key u : Key)
    (h : toZMod (decodeUCoordinate u) ∈
      ({0, 1, -1, orderEightU₁, orderEightU₂} : Set (ZMod modulus))) :
    x25519 key u = encodeUCoordinate 0 := by
  -- On the curve, a point with that u-coordinate exists when the right side is a square there.
  have curve : ∀ r : ZMod modulus, IsSquare (r * r * r + 486662 * r * r + r) →
      r ∈ ({0, 1, orderEightU₁, orderEightU₂} : Set (ZMod modulus)) →
      toZMod (decodeUCoordinate u) = r → x25519 key u = encodeUCoordinate 0 := by
    intro r square mem hr
    obtain ⟨P, hP⟩ := exists_uCoord_eq_of_isSquare square
    exact x25519_eq_encodeUCoordinate_zero_of_eight_smul_eq_zero key u P (hr.trans hP.symm)
      ((eight_smul_eq_zero_iff_uCoord_mem P).mpr (hP ▸ mem))
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with h | h | h | h | h
  · exact x25519_eq_encodeUCoordinate_zero_of_decodeUCoordinate_eq_zero key u h
  · exact curve 1 ⟨rootAPlusTwo, by decide⟩ (by simp) h
  · obtain ⟨Q, hQ⟩ := exists_twistUCoord_eq_neg_one
    exact x25519_eq_encodeUCoordinate_zero_of_eight_smul_eq_zero_twist zmod_two_ne_zero key u Q
      (h.trans hQ.symm) ((eight_smul_eq_zero_iff_twistUCoord_mem Q).mpr (by simp [hQ]))
  · exact curve orderEightU₁
      ⟨25869741026945134960544184956460972567356779614910045322022475500191642319642, by decide⟩
      (by simp) h
  · exact curve orderEightU₂
      ⟨10506421237558716435988711236408671798265365380393424752549290025458740468278, by decide⟩
      (by simp) h

end EthLib.Cryptography.X25519
