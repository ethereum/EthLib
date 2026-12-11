module

public import EthLib.Cryptography.Proofs.X25519.Ladder

/-!
# Proofs: X25519 of an input of small order

[RFC 7748 §6.1][rfc6] says that X25519 of an input of small order is the all-zero value.

This module proves it for every key and every point of order dividing 8, on the curve or a twist.

No theorem shows that `p - 1`, with `p = 2^255 - 19`, is the u-coordinate of such a point there.

This is a derived fact about the ladder, not a rule of the RFC.

[rfc6]: https://www.rfc-editor.org/rfc/rfc7748#section-6.1
-/

@[expose] public section

namespace EthLib.Cryptography.X25519

open MontgomeryCurve

/-- X25519 of the u-coordinate of a point whose order divides 8 is 32 zero bytes, for every key.

The input may be any encoding that decodes to the u-coordinate of the point. -/
theorem x25519_eq_encodeUCoordinate_zero_of_eight_smul_eq_zero (key u : Key)
    (P : curve25519.Point) (hu : toZMod (decodeUCoordinate u) = uCoord P) (h8 : 8 • P = 0) :
    x25519 key u = encodeUCoordinate 0 := by
  -- A clamped scalar is a multiple of 8, so it sends the point to the point at infinity.
  rw [x25519_eq_encodeUCoordinate_of_decodeUCoordinate_eq key u P hu,
    decodeScalar_nsmul_eq_zero key h8]
  rfl

/-- X25519 of the u-coordinate of a point of a twist whose order divides 8 is 32 zero bytes.

This holds for every key and each `B ≠ 0`, the quadratic twist included.

The input may be any encoding that decodes to the u-coordinate of the point. -/
theorem x25519_eq_encodeUCoordinate_zero_of_eight_smul_eq_zero_twist {B : ZMod modulus}
    (hB : B ≠ 0) (key u : Key) (Q : (twist 486662 B).Point)
    (hu : toZMod (decodeUCoordinate u) = twistUCoord B Q) (h8 : 8 • Q = 0) :
    x25519 key u = encodeUCoordinate 0 := by
  -- A clamped scalar is a multiple of 8, so it sends the point to the point at infinity.
  rw [x25519_eq_encodeUCoordinate_of_decodeUCoordinate_eq_twist hB key u Q hu,
    decodeScalar_nsmul_eq_zero key h8]
  rfl

end EthLib.Cryptography.X25519
