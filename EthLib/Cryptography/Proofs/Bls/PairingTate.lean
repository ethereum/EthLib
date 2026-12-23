module

public import EthLib.Cryptography.Proofs.Bls.PairingAte
public import EthLib.Cryptography.Proofs.MillerWeil

/-!
# Proofs: exact invertible ate-to-Tate power law for BLS12-381

Source: EIP-2537 and Vercauteren, "Optimal pairings" (ePrint 2008/096).

The BLS12-381 optimal ate and reduced Tate pairings are invertible powers on `G1 × G2`.
-/

@[expose] public section

namespace EthLib.Cryptography.Bls

open EthLib.Cryptography.Miller EthLib.Cryptography.Bls.TwistFrobenius

/-- Exponent `4 * |x|^3 - 2 * |x|` relating BLS12-381 `ateValue` to the reduced Tate pairing. -/
def ateToTateExponent : ℕ := 4 * blsX ^ 3 - 2 * blsX

/-- Inverse exponent modulo `r` recovering BLS12-381 `ateValue` from the reduced Tate pairing. -/
def tateToAteExponent : ℕ :=
  34957250116750793652387636201111701838664323411903801418688208325794336855382

private def blsMultiplier : List (ℕ × ℤ) :=
  (List.range 12).map fun j => ((7 * j) % 12, (blsX : ℤ) ^ (11 - j))

private def blsFactor : ℤ := ((blsX : ℤ) ^ 6 - 1) * ((blsX : ℤ) ^ 2 + 1)

private def blsUnit : ℤ :=
  34957250116750793652965160338790643891831866468710533478079914729452453145259

private theorem blsCertificate :
    isCertificate12 blsMultiplier Ate.ateCoeffs blsFactor Fr.modulus := by
  unfold isCertificate12
  decide

private theorem blsKill (z : Fp12) (hz : z ≠ 0) : (z ^ finalExpExponent) ^ Fr.modulus = 1 := by
  rw [← pow_mul, show finalExpExponent * Fr.modulus = Fp.modulus ^ 12 - 1 by decide,
    ← card_fp12]
  exact FiniteField.pow_card_sub_one_eq_one z hz

private theorem blsOrbit {Q : ambientCurve.Point} (hf : Ate.frobenius Q = -(blsX • Q))
    (ht : Fr.modulus • Q = 0) :
    (∀ R ∈ AddSubgroup.zmultiples Q, Ate.frobenius R ∈ AddSubgroup.zmultiples Q) ∧
    (∀ R ∈ AddSubgroup.zmultiples Q, Ate.frobenius R = R → R = 0) ∧
    Ate.frobenius^[12] Q = Q ∧
    ratioDivisor (lines ambientCurve blsX Q) = ateDivisor Ate.frobenius Q Ate.ateCoeffs := by
  have eigen (R : ambientCurve.Point) (hr : R ∈ AddSubgroup.zmultiples Q) :
      Ate.frobenius R = -(blsX • R) := by
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hr
    rw [map_zsmul, hf, zsmul_neg, ← natCast_zsmul, ← natCast_zsmul, smul_comm]
  have iter (i : ℕ) (a : ℤ) (ha : (-(blsX : ℤ)) ^ i ≡ a [ZMOD Fr.modulus]) :
      Ate.frobenius^[i] Q = a • Q := by
    have hpow (j : ℕ) : Ate.frobenius^[j] Q = (-(blsX : ℤ)) ^ j • Q := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Function.iterate_succ_apply', ih, map_zsmul, hf, pow_succ, mul_smul, neg_smul,
          natCast_zsmul]
    rw [hpow, ← sub_eq_zero, ← sub_smul]
    exact addOrderOf_dvd_iff_zsmul_eq_zero.mp
      ((Int.natCast_dvd_natCast.mpr (addOrderOf_dvd_of_nsmul_eq_zero ht)).trans ha.symm.dvd)
  refine ⟨?_, ?_, (iter 12 1 (by decide)).trans (one_smul _ _), ?_⟩
  · intro R hr
    rw [eigen R hr]
    exact (AddSubgroup.zmultiples Q).neg_mem ((AddSubgroup.zmultiples Q).nsmul_mem hr _)
  · intro R hr h
    rw [eigen R hr, neg_eq_iff_eq_neg, ← add_eq_zero_iff_eq_neg', ← succ_nsmul'] at h
    have hd := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero h)
      ((addOrderOf_dvd_of_mem_zmultiples hr).trans (addOrderOf_dvd_of_nsmul_eq_zero ht))
    rw [show Nat.gcd (blsX + 1) Fr.modulus = 1 by decide, Nat.dvd_one] at hd
    exact AddMonoid.addOrderOf_eq_one_iff.mp hd
  · have h7 := iter 7 blsX (by decide)
    rw [natCast_zsmul] at h7
    have hcd : ratioDivisor (lines ambientCurve blsX Q) = millerDivisor ambientCurve blsX Q :=
      linesDivisor_lines blsX Q
    simp only [hcd, millerDivisor, ateDivisor, Ate.ateCoeffs, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, Function.iterate_zero, id_eq, h7, add_zero,
      neg_smul, one_smul, smul_sub, sub_smul]
    abel

private theorem blsPowerLaws (P : G1.curve.toAffine.Point) {Q : ambientCurve.Point}
    (hf : Ate.frobenius Q = -(blsX • Q)) (ht : Fr.modulus • Q = 0) :
    let tate := ratioAt (lines ambientCurve Fr.modulus Q) (Ate.g1Hom P) ^ finalExpExponent
    let ate := Ate.ateValue (Ate.g1Hom P) Q
    tate = ate ^ ateToTateExponent ∧ ate = tate ^ tateToAteExponent ∧
      tate = (ate ^ (Fp.modulus ^ 6)) ^ (Fr.modulus - ateToTateExponent) := by
  obtain ⟨hg, hzero, horb, hd⟩ := blsOrbit hf ht
  have hp := Ate.frobenius_g1Hom P
  have hpg := fun h => hzero _ h hp
  have hq := AddSubgroup.mem_zmultiples Q
  have hm := LinesIn.lines hq blsX
  have rel := ratioAt_zpow_eq_lines_zpow primeFrobenius_apply hg hp hpg hq hm hd
    blsMultiplier blsFactor (ateDivisor_sum_eq_of_certificate12 horb ht blsCertificate)
  have hx := hm.ratioAt_ne_zero hpg
  have hy := (LinesIn.lines hq Fr.modulus).ratioAt_ne_zero hpg
  obtain ⟨h1, h2⟩ := reduced_pow_eq_of_zpow_eq (c := ateToTateExponent) (ci := tateToAteExponent)
    hx hy blsKill rel blsUnit (by decide) (by decide) (by decide)
  refine ⟨h1, h2, h1.trans ?_⟩
  have h := zpow_eq_of_modEq (pow_ne_zero finalExpExponent hx) (blsKill _ hx)
    (a := ateToTateExponent) (b := ((Fp.modulus ^ 6 * (Fr.modulus - ateToTateExponent) : ℕ) : ℤ))
    (by decide)
  rw [zpow_natCast, zpow_natCast, pow_mul] at h
  exact h

/-- The BLS12-381 ate-to-Tate exponent is coprime to `r`. -/
theorem coprime_ateToTateExponent_modulus : Nat.Coprime ateToTateExponent Fr.modulus := by
  decide

/-- The reduced Tate pairing on BLS12-381 equals `ateValue` raised to `4 * |x|^3 - 2 * |x|`. -/
theorem tate_eq_ateValue_pow
    -- Affine G1 point `P`.
    (P : G1.curve.toAffine.Point)
    -- `r`-torsion point `Q` in the `(-|x|)`-eigenspace of Frobenius on the ambient curve.
    {Q : ambientCurve.Point} (hf : Ate.frobenius Q = -(blsX • Q)) (ht : Fr.modulus • Q = 0) :
    -- The reduced Tate pairing equals `ateValue` raised to `ateToTateExponent`.
    ratioAt (lines ambientCurve Fr.modulus Q) (Ate.g1Hom P) ^ finalExpExponent =
      Ate.ateValue (Ate.g1Hom P) Q ^ ateToTateExponent :=
  (blsPowerLaws P hf ht).1

/-- BLS12-381 `ateValue` equals the reduced Tate pairing raised to the inverse exponent. -/
theorem ateValue_eq_tate_pow
    -- Affine G1 point `P`.
    (P : G1.curve.toAffine.Point)
    -- `r`-torsion point `Q` in the `(-|x|)`-eigenspace of Frobenius on the ambient curve.
    {Q : ambientCurve.Point} (hf : Ate.frobenius Q = -(blsX • Q)) (ht : Fr.modulus • Q = 0) :
    -- `ateValue` equals the reduced Tate pairing raised to `tateToAteExponent`.
    Ate.ateValue (Ate.g1Hom P) Q =
      (ratioAt (lines ambientCurve Fr.modulus Q) (Ate.g1Hom P) ^ finalExpExponent) ^
        tateToAteExponent :=
  (blsPowerLaws P hf ht).2.1

/-- The reduced Tate pairing equals the `Fp12`-conjugated `ateValue` raised to `r - c`. -/
theorem tate_eq_ateValue_conj_pow
    -- Affine G1 point `P`.
    (P : G1.curve.toAffine.Point)
    -- `r`-torsion point `Q` in the `(-|x|)`-eigenspace of Frobenius on the ambient curve.
    {Q : ambientCurve.Point} (hf : Ate.frobenius Q = -(blsX • Q)) (ht : Fr.modulus • Q = 0) :
    -- The reduced Tate pairing equals `(ateValue ^ p^6) ^ (r - ateToTateExponent)`.
    ratioAt (lines ambientCurve Fr.modulus Q) (Ate.g1Hom P) ^ finalExpExponent =
      (Ate.ateValue (Ate.g1Hom P) Q ^ (Fp.modulus ^ 6)) ^ (Fr.modulus - ateToTateExponent) :=
  (blsPowerLaws P hf ht).2.2

end EthLib.Cryptography.Bls
