module

public import EthLib.Cryptography.Proofs.Bls.PairingAte
public import EthLib.Cryptography.Proofs.MillerTate

/-!
# Proofs: the BLS12-381 pairing and the reduced Tate pairing are powers of each other

Source: EIP-2537 for the curve.

See [Hess, Smart and Vercauteren][hsv] for the ate pairing against `t(Q, P)`.

The reduced Tate pairing here is `t(Q, P) = f_{r,Q}(P)^((p^12 - 1) / r)`, with the `G2` point first.

It is the order of Hess, Smart and Vercauteren, not the more common `f_{r,P}(Q)^((p^12 - 1) / r)`.

On `G1 × G2`, it is the pairing to a power prime to `r`, so each one gives the other.

[hsv]: https://eprint.iacr.org/2006/110
-/

@[expose] public section

namespace EthLib.Cryptography.Bls

open EthLib.Cryptography.Miller EthLib.Cryptography.Bls.TwistFrobenius

/-- The reduced Tate pairing `t(Q, P)`: Miller's function of `r` and `Q` at `P`, raised to `N`.

Here `N = (p^12 - 1) / r` is the exponent of the final exponentiation. -/
noncomputable def Ate.tateValue (P Q : ambientCurve.Point) : Fp12 :=
  ratioAt (lines ambientCurve Fr.modulus Q) P ^ finalExpExponent

-- The Tate value is the ate value of `|x|` to the power `4 |x|^3 - 2 |x|`: `A(p) / d` modulo `r`.
--
-- The pairing conjugates the ate value, which inverts it, so the exponent becomes `r` minus that.
/-- The exponent `r - (4 |x|^3 - 2 |x|)` that takes the pairing to the reduced Tate pairing. -/
def pairingToTateExponent : ℕ := Fr.modulus - (4 * blsX ^ 3 - 2 * blsX)

/-- The inverse of that exponent modulo `r`; it takes the Tate pairing back to the pairing. -/
def tateToPairingExponent : ℕ :=
  17478625058375396827060104307074263999026229088623836403915450374144244329131

-- The kernel checks the identity of polynomials below; any multiplier that satisfies it works.
--
-- The multiplier `A(t) = sum_i a_i t^i`: `A L = d r` modulo `t^12 - 1`, for the ate polynomial `L`.
private def blsMultiplier : List (ℕ × ℤ) :=
  (List.range 12).map fun j => ((7 * j) % 12, (blsX : ℤ) ^ (11 - j))

-- The factor `d` of that identity.
private def blsFactor : ℤ := ((blsX : ℤ) ^ 6 - 1) * ((blsX : ℤ) ^ 2 + 1)

-- The inverse of `d` modulo `r`.
private def blsUnit : ℤ :=
  34957250116750793652965160338790643891831866468710533478079914729452453145259

private theorem blsCertificate :
    isCertificate12 blsMultiplier Ate.ateCoeffs blsFactor Fr.modulus := by
  unfold isCertificate12
  decide

private theorem blsKill (z : Fp12) (hz : z ≠ 0) : (z ^ finalExpExponent) ^ Fr.modulus = 1 := by
  rw [← finalExponentiation_eq_pow]
  exact finalExponentiation_pow_modulus
    (by rw [finalExponentiation_eq_pow]; exact pow_ne_zero _ hz)

-- The untwist of a valid point of the subgroup of `G2` is a multiple of the untwisted generator.
private theorem g2Hom_mem {Q : G2} (hQ : G2.Valid Q) (hQr : G2.inSubgroup Q = true) :
    g2Hom (G2.toPoint Q) ∈ Ate.g2Subgroup := by
  obtain ⟨n, -, hn⟩ := G2.exists_nsmul_generator_of_modulus_smul_eq_zero
    ((G2.inSubgroup_iff_modulus_smul_eq_zero hQ).mp hQr)
  rw [hn, map_nsmul]
  exact Ate.g2Subgroup.nsmul_mem (AddSubgroup.mem_zmultiples _) n

-- On an `r`-th root of unity `v`, the power `p^6` is the inverse, so it negates each exponent.
private theorem conjPowers {v : Fp12} (hv : v ^ Fr.modulus = 1) :
    v ^ (4 * blsX ^ 3 - 2 * blsX) = (v ^ (Fp.modulus ^ 6)) ^ pairingToTateExponent ∧
      v ^ (Fp.modulus ^ 6) = (v ^ (4 * blsX ^ 3 - 2 * blsX)) ^ tateToPairingExponent := by
  rw [← pow_mul, ← pow_mul]
  exact ⟨pow_eq_pow_of_modEq (by decide +kernel) hv, pow_eq_pow_of_modEq (by decide +kernel) hv⟩

private theorem blsPowerLaws {P : G1} {Q : G2} (hP : G1.Valid P) (hQ : G2.Valid Q)
    (hQr : G2.inSubgroup Q = true) :
    let tate := Ate.tateValue (Ate.g1Hom (G1.toPoint P)) (g2Hom (G2.toPoint Q))
    tate = pairing P Q ^ pairingToTateExponent ∧ pairing P Q = tate ^ tateToPairingExponent := by
  intro tate
  -- At `P = O`, the pairing and the Tate value are both 1.
  by_cases hi : P.isInfinity = true
  · have h0 : Ate.g1Hom (G1.toPoint P) = 0 := by
      rw [(G1.isInfinity_eq_true_iff_toPoint_eq_zero hP).mp hi, map_zero]
    have hpair : pairing P Q = 1 := by
      rw [pairing_eq_one_of_pairFactor (pairFactor_eq_none (by rw [hi, Bool.true_or])),
        Fp12.one_eq_one]
    simp only [tate, Ate.tateValue, h0, ratioAt_zero, one_pow, hpair, and_self]
  have hg := g2Hom_mem hQ hQr
  set R := g2Hom (G2.toPoint Q)
  have ht : Fr.modulus • R = 0 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mp (Ate.addOrderOf_dvd_of_mem hg)
  have horb : Ate.frobenius^[12] R = R := by
    rw [Ate.frobenius_iterate_of_mem hg]
    nth_rewrite 2 [← one_smul ℤ R]
    rw [← sub_eq_zero, ← sub_smul]
    exact addOrderOf_dvd_iff_zsmul_eq_zero.mp
      ((Int.natCast_dvd_natCast.mpr (Ate.addOrderOf_dvd_of_mem hg)).trans
        (show (1 : ℤ) ≡ (-(blsX : ℤ)) ^ 12 [ZMOD Fr.modulus] by decide).dvd)
  have hp := Ate.frobenius_g1Hom (G1.toPoint P)
  have hpg := fun h => Ate.eq_zero_of_frobenius_eq h hp
  have hm := LinesIn.lines hg blsX
  have rel := ratioAt_zpow_eq_lines_zpow primeFrobenius_apply (fun _ h => Ate.frobenius_mem h)
    hp hpg hg hm (Ate.ratioDivisor_lines hg) blsMultiplier blsFactor
    (ateDivisor_sum_eq_of_certificate12 horb ht blsCertificate)
  have hx := hm.ratioAt_ne_zero hpg
  -- The Tate value is the ate value to the power `4 |x|^3 - 2 |x|`.
  --
  -- That power has the inverse `r` minus the inverse of the pairing exponent, modulo `r`.
  obtain ⟨h1, -⟩ := reduced_pow_eq_of_zpow_eq (c := 4 * blsX ^ 3 - 2 * blsX)
    (ci := Fr.modulus - tateToPairingExponent) hx
    ((LinesIn.lines hg Fr.modulus).ratioAt_ne_zero hpg) blsKill rel blsUnit
    (by decide) (by decide) (by decide)
  -- The pairing is the ate value to the power `p^6`, which is `-1` modulo `r`.
  have hpair := Ate.pairing_eq_ateValue hP (by simpa using hi) hQ hQr
  have hroot := blsKill _ hx
  simp only [Ate.ateValue] at hpair
  rw [show tate = _ from h1, hpair]
  exact conjPowers hroot

/-- The exponent from the pairing to the Tate pairing is prime to the group order `r`. -/
theorem coprime_pairingToTateExponent_modulus : Nat.Coprime pairingToTateExponent Fr.modulus := by
  decide

/-- The reduced Tate pairing is the pairing to the power `r - (4 |x|^3 - 2 |x|)`. -/
theorem tate_eq_pairing_pow
    -- A point `P` of `G1` on the curve, with no subgroup check.
    {P : G1} (hP : G1.Valid P)
    -- A valid point `Q` of the subgroup of `G2`.
    {Q : G2} (hQ : G2.Valid Q) (hQr : G2.inSubgroup Q = true) :
    -- The Tate pairing of the untwist of `Q` and `P` is the pairing to that power.
    Ate.tateValue (Ate.g1Hom (G1.toPoint P)) (g2Hom (G2.toPoint Q)) =
      pairing P Q ^ pairingToTateExponent :=
  (blsPowerLaws hP hQ hQr).1

/-- The pairing is the reduced Tate pairing to the inverse power modulo `r`. -/
theorem pairing_eq_tate_pow
    -- A point `P` of `G1` on the curve, with no subgroup check.
    {P : G1} (hP : G1.Valid P)
    -- A valid point `Q` of the subgroup of `G2`.
    {Q : G2} (hQ : G2.Valid Q) (hQr : G2.inSubgroup Q = true) :
    -- The pairing is the Tate pairing of the untwist of `Q` and `P` to the inverse power.
    pairing P Q =
      Ate.tateValue (Ate.g1Hom (G1.toPoint P)) (g2Hom (G2.toPoint Q)) ^ tateToPairingExponent :=
  (blsPowerLaws hP hQ hQr).2

end EthLib.Cryptography.Bls
