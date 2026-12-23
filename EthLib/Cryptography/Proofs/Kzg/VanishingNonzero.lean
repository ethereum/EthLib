module

public import EthLib.Cryptography.Proofs.Kzg.Recovery
public import EthLib.Cryptography.Proofs.Kzg.CosetInverse

/-!
# Proofs: the vanishing polynomial has no extra roots

The vanishing polynomial is the product of `(x - z_i)` over its chosen roots `z_i`.

A product in a field is zero only if one factor is.

So it is nonzero at every point outside its chosen roots.
-/

@[expose] public section

namespace EthLib.Cryptography.Kzg
open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography.Kzg.Constants
open scoped EthLib.Cryptography.Bls.Fr

/-- The constructed vanishing polynomial has no roots beyond its input roots. -/
theorem vanishingPolynomialcoeff_eval_ne_zero {zs : Array Fr} {v : PolynomialCoeff}
    (hv : vanishingPolynomialcoeff zs = .ok v) {z : Fr} (hz : z ∉ zs.toList) :
    evalPolyAt v z ≠ 0 := by
  rw [evalPolyAt_vanishingPolynomialcoeff hv]
  intro hzero
  obtain ⟨r, hr, hsub⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp hzero)
  exact hz (sub_eq_zero.mp hsub ▸ hr)

end EthLib.Cryptography.Kzg
