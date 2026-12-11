module

public import EthLib.Cryptography.Proofs.X25519.Ladder

/-!
# Proofs: X25519 of an input of small order

[RFC 7748 §6.1][rfc6] says that X25519 of an input of small order is the all-zero value.

It proves this for every point of Curve25519 whose order divides 8, the cofactor, for every key.

It names the inputs of small order of the curve: `u = 1` and the two u-coordinates of order 8.

These are derived facts about the ladder, not rules of the RFC.

[rfc6]: https://www.rfc-editor.org/rfc/rfc7748#section-6.1
-/

@[expose] public section

namespace EthLib.Cryptography.X25519

open MontgomeryCurve

/-- X25519 of an input of a point whose order divides 8 is 32 zero bytes, for every key.

The input may be any encoding that decodes to the u-coordinate of the point. -/
theorem x25519_eq_encodeUCoordinate_zero_of_eight_smul_eq_zero (key u : Key)
    (P : curve25519.Point) (hu : toZMod (decodeUCoordinate u) = uCoord P) (h8 : 8 • P = 0) :
    x25519 key u = encodeUCoordinate 0 := by
  by_cases hP : uCoord P = 0
  · -- The input decodes to `0`, which the ladder of `0` covers.
    refine x25519_eq_encodeUCoordinate_zero_of_decodeUCoordinate_eq_zero key u ?_
    rw [hP] at hu
    exact toZMod.injective (by rw [hu, map_zero])
  · -- A clamped scalar is a multiple of 8, so it sends the point to the point at infinity.
    have hk : decodeScalar key • P = 0 := by
      obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero (decodeScalar_mod_eight key)
      rw [hm, mul_comm, mul_smul, h8, nsmul_zero]
    have hdecoded : decodeUCoordinate u = toZMod.symm (uCoord P) := by
      rw [← hu, RingEquiv.symm_apply_apply]
    rw [← x25519_encodeUCoordinate_decodeUCoordinate, hdecoded,
      x25519_encodeUCoordinate key P hP, hk]
    rfl

/-- Three doublings of the pair `(u : 1)` of a point give the pair of `8 • P`. -/
private theorem represents_eight_smul {u : ZMod modulus} {P : curve25519.Point}
    (h : Represents u 1 P) :
    let d1 := double 121665 u 1
    let d2 := double 121665 d1.1 d1.2
    let d3 := double 121665 d2.1 d2.2
    Represents d3.1 d3.2 (8 • P) := by
  intro d1 d2 d3
  have two := h.double four_mul_a24
  have four := two.double four_mul_a24
  have eight := four.double four_mul_a24
  convert eight using 1
  simp only [← two_nsmul, ← mul_nsmul]

/-- A point whose pair `(u : 1)` reaches `Z = 0` in three doublings has order dividing 8. -/
private theorem eight_smul_eq_zero_of_double {u : ZMod modulus} {P : curve25519.Point}
    (h : Represents u 1 P)
    (hz : (double 121665 (double 121665 (double 121665 u 1).1 (double 121665 u 1).2).1
      (double 121665 (double 121665 u 1).1 (double 121665 u 1).2).2).2 = 0) :
    8 • P = 0 := by
  have := represents_eight_smul h
  dsimp only at this
  rw [hz] at this
  exact this.eq_zero

/-! ## The inputs of small order of the curve -/

/-- A v-coordinate of the point with `u = 1`. -/
private def oneV : ZMod modulus :=
  48802004052532134862652268456126542835229456083994414501085850622543968879637

/-- The first u-coordinate of a point of order 8 that RFC 7748 §6.1 lists. -/
def smallOrderU₁ : ZMod modulus :=
  325606250916557431795983626356110631294008115727848805560023387167927233504

/-- A v-coordinate of the first point of order 8. -/
private def smallOrderV₁ : ZMod modulus :=
  32026303591712962751241307547882981359278212717910236697706316503764922500307

/-- The second u-coordinate of a point of order 8 that RFC 7748 §6.1 lists. -/
def smallOrderU₂ : ZMod modulus :=
  39382357235489614581723060781553021112529911719440698176882885853963445705823

/-- A v-coordinate of the second point of order 8. -/
private def smallOrderV₂ : ZMod modulus :=
  47389623381099381275796781267935282128369626952426857267179501978497824351671

/-- X25519 of an input that decodes to `1` is 32 zero bytes, for every key.

The point with `u = 1` lies on the curve, and 8 times it is the point at infinity. -/
theorem x25519_eq_encodeUCoordinate_zero_of_decodeUCoordinate_eq_one (key u : Key)
    (hu : decodeUCoordinate u = 1) : x25519 key u = encodeUCoordinate 0 := by
  have on : oneV * oneV = (1 : ZMod modulus) * 1 * 1 + 486662 * 1 * 1 + 1 := by decide
  let P : curve25519.Point := .some 1 oneV (nonsingular_of_mul_self on)
  refine x25519_eq_encodeUCoordinate_zero_of_eight_smul_eq_zero key u P (by rw [hu]; rfl) ?_
  exact eight_smul_eq_zero_of_double (Represents.some _) (by decide)

/-- X25519 of an input that decodes to the first u-coordinate of order 8 is 32 zero bytes.

It holds for every key. -/
theorem x25519_eq_encodeUCoordinate_zero_of_decodeUCoordinate_eq_smallOrderU₁ (key u : Key)
    (hu : toZMod (decodeUCoordinate u) = smallOrderU₁) : x25519 key u = encodeUCoordinate 0 := by
  have on : smallOrderV₁ * smallOrderV₁ =
      smallOrderU₁ * smallOrderU₁ * smallOrderU₁ + 486662 * smallOrderU₁ * smallOrderU₁ +
        smallOrderU₁ := by
    decide
  let P : curve25519.Point := .some smallOrderU₁ smallOrderV₁ (nonsingular_of_mul_self on)
  refine x25519_eq_encodeUCoordinate_zero_of_eight_smul_eq_zero key u P hu ?_
  exact eight_smul_eq_zero_of_double (Represents.some _) (by decide)

/-- X25519 of an input that decodes to the second u-coordinate of order 8 is 32 zero bytes.

It holds for every key. -/
theorem x25519_eq_encodeUCoordinate_zero_of_decodeUCoordinate_eq_smallOrderU₂ (key u : Key)
    (hu : toZMod (decodeUCoordinate u) = smallOrderU₂) : x25519 key u = encodeUCoordinate 0 := by
  have on : smallOrderV₂ * smallOrderV₂ =
      smallOrderU₂ * smallOrderU₂ * smallOrderU₂ + 486662 * smallOrderU₂ * smallOrderU₂ +
        smallOrderU₂ := by
    decide
  let P : curve25519.Point := .some smallOrderU₂ smallOrderV₂ (nonsingular_of_mul_self on)
  refine x25519_eq_encodeUCoordinate_zero_of_eight_smul_eq_zero key u P hu ?_
  exact eight_smul_eq_zero_of_double (Represents.some _) (by decide)

/-! ## The non-canonical encodings of `0` and `1` -/

/-- The bytes of `p` decode to `0`, a non-canonical encoding that RFC 7748 §6.1 lists. -/
theorem decodeUCoordinate_toLE_modulus :
    decodeUCoordinate (Base.ByteOrder.toLE 32 modulus) = 0 := by
  apply Fin.ext
  rw [val_decodeUCoordinate, Base.ByteOrder.ofLE_toLE]
  decide

/-- The bytes of `p + 1` decode to `1`, a non-canonical encoding that RFC 7748 §6.1 lists. -/
theorem decodeUCoordinate_toLE_modulus_add_one :
    decodeUCoordinate (Base.ByteOrder.toLE 32 (modulus + 1)) = 1 := by
  apply Fin.ext
  rw [val_decodeUCoordinate, Base.ByteOrder.ofLE_toLE]
  decide

end EthLib.Cryptography.X25519
