module

public import EthLib.Cryptography.Proofs.AltBn128.PairingAte
public import EthLib.Cryptography.Proofs.AltBn128.G2Torsion
public import EthLib.Cryptography.Proofs.AltBn128.Nondegenerate
public import EthLib.Cryptography.Proofs.MillerTate

/-!
# Proofs: the alt_bn128 pairing and the reduced Tate pairing are powers of each other

Source: EIP-197 for the curve.

See [Hess, Smart and Vercauteren][hsv] for the ate pairing against `t(Q, P)`.

The reduced Tate pairing here is `t(Q, P) = f_{r,Q}(P)^((p^12 - 1) / r)`, with the `G2` point first.

It is the order of Hess, Smart and Vercauteren, not the more common `f_{r,P}(Q)^((p^12 - 1) / r)`.

On `G1 × G2`, it is the pairing to a power prime to `r`, so each one gives the other.

[hsv]: https://eprint.iacr.org/2006/110
-/

@[expose] public section

namespace EthLib.Cryptography.AltBn128

open EthLib.Cryptography.Miller

/-- The reduced Tate pairing `t(Q, P)`: Miller's function of `r` and `Q` at `P`, raised to `N`.

Here `N = (p^12 - 1) / r` is the exponent of the final exponentiation. -/
noncomputable def Ate.tateValue (P Q : ambientCurve.Point) : Fp12 :=
  ratioAt (lines ambientCurve Fr.modulus Q) P ^ FINAL_EXPONENT

-- The multiplier and the factor below give this exponent: `A(p) / d` modulo `r`.
/-- The exponent `24 u^3 + 18 u^2 + 6 u + 1` that takes the pairing to the reduced Tate pairing. -/
def pairingToTateExponent : ℕ := 24 * BN_U ^ 3 + 18 * BN_U ^ 2 + 6 * BN_U + 1

/-- The inverse of that exponent modulo `r`; it takes the Tate pairing back to the pairing. -/
def tateToPairingExponent : ℕ :=
  21888242871839275209022642834368543561368262755397566088919001846935119466945

-- The kernel checks the identity of polynomials below; any multiplier that satisfies it works.
--
-- The multiplier `A(t) = sum_i a_i t^i`: `A L = d r` modulo `t^12 - 1`, for the ate polynomial `L`.
private def bnMultiplier : List (ℕ × ℤ) :=
  let u : ℤ := BN_U
  [(0, 2 + 39 * u + 282 * u ^ 2 + 1164 * u ^ 3 + 3132 * u ^ 4 + 5472 * u ^ 5 + 5616 * u ^ 6 +
      2592 * u ^ 7),
   (1, -1 - 11 * u - 66 * u ^ 2 - 258 * u ^ 3 - 612 * u ^ 4 - 792 * u ^ 5 - 432 * u ^ 6),
   (2, -1 - 8 * u - 18 * u ^ 2 + 6 * u ^ 3 + 72 * u ^ 4 + 72 * u ^ 5),
   (3, 2 + 13 * u + 30 * u ^ 2 + 24 * u ^ 3),
   (4, -1 - 3 * u + 12 * u ^ 2 + 66 * u ^ 3 + 108 * u ^ 4 + 72 * u ^ 5),
   (5, -1 - 14 * u - 72 * u ^ 2 - 186 * u ^ 3 - 252 * u ^ 4 - 144 * u ^ 5),
   (6, 2 + 19 * u + 78 * u ^ 2 + 168 * u ^ 3 + 180 * u ^ 4 + 72 * u ^ 5),
   (7, -1 - 11 * u - 42 * u ^ 2 - 66 * u ^ 3 - 36 * u ^ 4),
   (8, -1 - 12 * u - 78 * u ^ 2 - 294 * u ^ 3 - 648 * u ^ 4 - 792 * u ^ 5 - 432 * u ^ 6),
   (9, 2 + 25 * u + 138 * u ^ 2 + 444 * u ^ 3 + 864 * u ^ 4 + 936 * u ^ 5 + 432 * u ^ 6),
   (10, -1 - 11 * u - 60 * u ^ 2 - 174 * u ^ 3 - 252 * u ^ 4 - 144 * u ^ 5),
   (11, -1 - 2 * u + 12 * u ^ 2 + 42 * u ^ 3 + 36 * u ^ 4)]

-- The factor `d` of that identity.
private def bnFactor : ℤ :=
  let u : ℤ := BN_U
  72 * u + 360 * u ^ 2 + 648 * u ^ 3 + 432 * u ^ 4

-- The inverse of `d` modulo `r`.
private def bnUnit : ℤ :=
  14592161914559516815932917406078911019618255840955412807114500177014811606720

private theorem bnCertificate :
    isCertificate12 bnMultiplier Ate.ateCoeffs bnFactor Fr.modulus := by
  unfold isCertificate12
  decide

private theorem bnKill (z : Fp12) (hz : z ≠ 0) : (z ^ FINAL_EXPONENT) ^ Fr.modulus = 1 := by
  rw [← finalExponentiation_eq_pow]
  exact finalExponentiation_pow_modulus
    (by rw [finalExponentiation_eq_pow]; exact pow_ne_zero _ hz)

-- A point of the twist that passes the subgroup check of ECPAIRING untwists into `G2`.
private theorem untwist_mem {Q : Point2} (hq : Q.isOnCurve = true)
    (hQr : Point2.mulNat Fr.modulus Q = .infinity) : untwist Q.toPoint ∈ Ate.g2Subgroup := by
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp ((Point2.nsmul_order_eq_zero_iff _).mp
    ((Point2.mulNat_order_eq_infinity_iff hq).mp hQr))
  rw [← hk, map_zsmul]
  exact AddSubgroup.zsmul_mem _ (AddSubgroup.mem_zmultiples _) k

-- On an `r`-th root of unity, the two exponents cancel.
private theorem invPow {v : Fp12} (hv : v ^ Fr.modulus = 1) :
    v = (v ^ pairingToTateExponent) ^ tateToPairingExponent := by
  rw [← pow_mul]
  conv_lhs => rw [← pow_one v]
  exact pow_eq_pow_of_modEq (by decide +kernel) hv

private theorem bnPowerLaws {P : Point} {Q : Point2} (hp : P.isOnCurve = true)
    (hq : Q.isOnCurve = true) (hQr : Point2.mulNat Fr.modulus Q = .infinity) :
    let tate := Ate.tateValue (Ate.g1Hom P.toPoint) (untwist Q.toPoint)
    tate = pairing P Q ^ pairingToTateExponent ∧ pairing P Q = tate ^ tateToPairingExponent := by
  have hg := untwist_mem hq hQr
  have bridge : pairing P Q = Ate.ateValue (Ate.g1Hom P.toPoint) (untwist Q.toPoint) := by
    cases P with
    | infinity =>
      change (1 : Fp12) = ratioAt (Ate.ateLines (untwist Q.toPoint)) 0 ^ FINAL_EXPONENT
      rw [ratioAt_zero, one_pow]
    | affine x y => exact Ate.pairing_eq_ateValue hp hq hg
  have ht : Fr.modulus • untwist Q.toPoint = 0 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mp (Ate.addOrderOf_dvd_of_mem hg)
  have horb : Ate.frobenius^[12] (untwist Q.toPoint) = untwist Q.toPoint := by
    rw [Ate.frobenius_iterate_of_mem hg, Ate.zsmul_eq_of_modEq hg (b := 1) (by decide), one_smul]
  have hfix := Ate.frobenius_g1Hom P.toPoint
  have hpg : Ate.g1Hom P.toPoint ∈ Ate.g2Subgroup → Ate.g1Hom P.toPoint = 0 :=
    fun h => Ate.eq_zero_of_frobenius_eq h hfix
  have hm := Ate.LinesIn.ateLines hg
  have rel := ratioAt_zpow_eq_lines_zpow Fp12.primeFrobenius_apply (fun _ h => Ate.frobenius_mem h)
    hfix hpg hg hm (Ate.ratioDivisor_ateLines hg) bnMultiplier bnFactor
    (ateDivisor_sum_eq_of_certificate12 horb ht bnCertificate)
  have hx := bnKill _ (hm.ratioAt_ne_zero hpg)
  have h1 := pow_eq_pow_of_zpow_eq (c := pairingToTateExponent) hx
    (bnKill _ ((LinesIn.lines hg Fr.modulus).ratioAt_ne_zero hpg)) rel bnUnit (by decide)
    (by decide)
  intro tate
  rw [bridge]
  refine ⟨h1, ?_⟩
  rw [show tate = _ from h1]
  exact invPow hx

/-- The exponent from the pairing to the Tate pairing is prime to the group order `r`. -/
theorem coprime_pairingToTateExponent_modulus : Nat.Coprime pairingToTateExponent Fr.modulus := by
  decide

/-- The reduced Tate pairing is the pairing to the power `24 u^3 + 18 u^2 + 6 u + 1`. -/
theorem tate_eq_pairing_pow
    -- A point `P` of `G1` on the curve.
    {P : Point} (hp : P.isOnCurve = true)
    -- A point `Q` of `G2`: on the twist, and passing the subgroup check of ECPAIRING.
    {Q : Point2} (hq : Q.isOnCurve = true) (hQr : Point2.mulNat Fr.modulus Q = .infinity) :
    -- The Tate pairing of the untwist of `Q` and `P` is the pairing to that power.
    Ate.tateValue (Ate.g1Hom P.toPoint) (untwist Q.toPoint) = pairing P Q ^ pairingToTateExponent :=
  (bnPowerLaws hp hq hQr).1

/-- The pairing is the reduced Tate pairing to the inverse power modulo `r`. -/
theorem pairing_eq_tate_pow
    -- A point `P` of `G1` on the curve.
    {P : Point} (hp : P.isOnCurve = true)
    -- A point `Q` of `G2`: on the twist, and passing the subgroup check of ECPAIRING.
    {Q : Point2} (hq : Q.isOnCurve = true) (hQr : Point2.mulNat Fr.modulus Q = .infinity) :
    -- The pairing is the Tate pairing of the untwist of `Q` and `P` to the inverse power.
    pairing P Q = Ate.tateValue (Ate.g1Hom P.toPoint) (untwist Q.toPoint) ^ tateToPairingExponent :=
  (bnPowerLaws hp hq hQr).2

end EthLib.Cryptography.AltBn128
