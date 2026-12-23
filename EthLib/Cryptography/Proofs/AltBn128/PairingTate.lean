module

public import EthLib.Cryptography.Proofs.AltBn128.PairingAte
public import EthLib.Cryptography.Proofs.MillerWeil

/-!
# Proofs: exact invertible ate-to-Tate power law for alt_bn128

Source: EIP-197 and Vercauteren, "Optimal pairings" (ePrint 2008/096).

The `alt_bn128` optimal ate and reduced Tate pairings are invertible powers on `G1 × G2`.
-/

@[expose] public section

namespace EthLib.Cryptography.AltBn128

open EthLib.Cryptography.Miller

/-- Exponent relating `alt_bn128` optimal ate to the reduced Tate pairing. -/
def ateToTateExponent : ℕ :=
  2938613980197495895076858233552560042278411335567699396369

/-- Inverse exponent modulo `r` recovering `alt_bn128` optimal ate from the reduced Tate pairing. -/
def tateToAteExponent : ℕ :=
  21888242871839275209022642834368543561368262755397566088919001846935119466945

private def bnMultiplier : List (ℕ × ℤ) :=
  let u : ℤ := 4965661367192848881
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

private def bnFactor : ℤ :=
  let u : ℤ := 4965661367192848881
  72 * u + 360 * u ^ 2 + 648 * u ^ 3 + 432 * u ^ 4

private def bnUnit : ℤ :=
  14592161914559516815932917406078911019618255840955412807114500177014811606720

private theorem bnCertificate :
    isCertificate12 bnMultiplier Ate.ateCoeffs bnFactor Fr.modulus := by
  unfold isCertificate12
  decide

private theorem bnKill (z : Fp12) (hz : z ≠ 0) : (z ^ FINAL_EXPONENT) ^ Fr.modulus = 1 := by
  rw [← pow_mul, show FINAL_EXPONENT * Fr.modulus = Fp.modulus ^ 12 - 1 by decide,
    ← Fp12.card_eq]
  exact FiniteField.pow_card_sub_one_eq_one z hz

private theorem bnPowerLaws {P : Point} {Q : Point2} (hp : P.isOnCurve = true)
    (hq : Q.isOnCurve = true) (hg : untwist Q.toPoint ∈ Ate.g2Subgroup) :
    let tate := ratioAt (lines ambientCurve Fr.modulus (untwist Q.toPoint))
      (Ate.g1Hom P.toPoint) ^ FINAL_EXPONENT
    tate = pairing P Q ^ ateToTateExponent ∧ pairing P Q = tate ^ tateToAteExponent := by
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
  dsimp only
  rw [bridge]
  exact reduced_pow_eq_of_zpow_eq (c := ateToTateExponent) (ci := tateToAteExponent)
    (hm.ratioAt_ne_zero hpg) ((LinesIn.lines hg Fr.modulus).ratioAt_ne_zero hpg)
    bnKill rel bnUnit (by decide) (by decide) (by decide)

/-- The ate-to-Tate exponent is coprime to the `alt_bn128` subgroup order `r`. -/
theorem coprime_ateToTateExponent_modulus : Nat.Coprime ateToTateExponent Fr.modulus := by
  decide

/-- The reduced Tate pairing on `alt_bn128` equals the optimal ate pairing raised to `c`. -/
theorem tate_eq_pairing_pow
    -- On-curve G1 point `P`.
    {P : Point} (hp : P.isOnCurve = true)
    -- On-curve G2 point `Q` whose untwist lies in the `r`-torsion Frobenius eigenspace.
    {Q : Point2} (hq : Q.isOnCurve = true) (hg : untwist Q.toPoint ∈ Ate.g2Subgroup) :
    -- The reduced Tate pairing equals `pairing P Q ^ ateToTateExponent`.
    ratioAt (lines ambientCurve Fr.modulus (untwist Q.toPoint))
        (Ate.g1Hom P.toPoint) ^ FINAL_EXPONENT =
      pairing P Q ^ ateToTateExponent :=
  (bnPowerLaws hp hq hg).1

/-- The `alt_bn128` optimal ate pairing equals the reduced Tate pairing raised to `c⁻¹`. -/
theorem pairing_eq_tate_pow
    -- On-curve G1 point `P`.
    {P : Point} (hp : P.isOnCurve = true)
    -- On-curve G2 point `Q` whose untwist lies in the `r`-torsion Frobenius eigenspace.
    {Q : Point2} (hq : Q.isOnCurve = true) (hg : untwist Q.toPoint ∈ Ate.g2Subgroup) :
    -- The optimal ate pairing equals the reduced Tate pairing raised to `tateToAteExponent`.
    pairing P Q =
      (ratioAt (lines ambientCurve Fr.modulus (untwist Q.toPoint))
        (Ate.g1Hom P.toPoint) ^ FINAL_EXPONENT) ^ tateToAteExponent :=
  (bnPowerLaws hp hq hg).2

end EthLib.Cryptography.AltBn128
