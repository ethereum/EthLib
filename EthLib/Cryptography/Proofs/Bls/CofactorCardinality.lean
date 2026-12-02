module

public import EthLib.Cryptography.Proofs.Bls.CofactorAlgebra
public import Mathlib.GroupTheory.Index

/-!
# Proofs: Elementary cardinality bound for the `G2` twist curve

The twist `E' : y^2 = x^3 + 4*(1 + i)` over `Fp2` has at most `2 p^2 + 1` points.

The bound makes no appeal to Hasse's theorem.
-/

@[expose] public section

namespace EthLib.Cryptography.Bls.G2

instance : Finite curve.toAffine.Point := ShortWeierstrass.finite_point (a := 0) (b := bTwist)

/-- Elementary upper bound `#E'(Fp2) <= 2 * p^2 + 1`. -/
theorem card_point_le : Nat.card curve.toAffine.Point ≤ 2 * Fp.modulus ^ 2 + 1 := by
  have h := ShortWeierstrass.natCard_point_le (0 : Fp2) bTwist
  rw [Nat.card_eq_fintype_card (α := Fp2), TwistFrobenius.card_fp2] at h
  exact h

end EthLib.Cryptography.Bls.G2
