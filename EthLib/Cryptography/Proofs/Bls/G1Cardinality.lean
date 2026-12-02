module

public import EthLib.Cryptography.Proofs.Bls.G1Order
public import EthLib.Cryptography.Proofs.ShortWeierstrass
public import Mathlib.GroupTheory.Index

/-!
# Proofs: an elementary bound on the size of `G1`

The curve `E : y^2 = x^3 + 4` over `ZMod p` has at most `2 p + 1` points.
-/

@[expose] public section

namespace EthLib.Cryptography.Bls.G1

instance : Finite curve.toAffine.Point := ShortWeierstrass.finite_point (a := 0) (b := 4)

/-- Bounds `#E(Fp) <= 2 * p + 1`. -/
theorem card_point_le : Nat.card curve.toAffine.Point ≤ 2 * Fp.modulus + 1 := by
  have h := ShortWeierstrass.natCard_point_le (0 : ZMod Fp.modulus) 4
  rw [Nat.card_zmod] at h
  exact h

end EthLib.Cryptography.Bls.G1
