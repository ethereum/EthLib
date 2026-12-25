module

public import EthLib.Cryptography.Bls.Compress
public import EthLib.Cryptography.Proofs.Bls.Compress
public import EthLib.Cryptography.Proofs.Bls.G1Cardinality
public import EthLib.Cryptography.Proofs.Bls.G1Endomorphism
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.ZMod.QuotientGroup
import EthLib.Cryptography.Proofs.Bls.CofactorSpan

/-!
# Proofs: the `G1` generator spans every point of order `r`

The elementary bound `#E(Fp) <= 2 * p + 1` is smaller than `r^2`.

Two independent points of order `r` would make `r^2` divide `#E(Fp)`, by Lagrange's theorem.

So every point of order `r` in `G1` is a multiple of the generator.

So each key that key validation accepts is `[a] g_1` with `a ≠ 0`.

Key validation is the one of draft-04, §2.5.
<https://datatracker.ietf.org/doc/html/draft-irtf-cfrg-bls-signature-04>
-/

@[expose] public section

namespace EthLib.Cryptography.Bls.G1

open WeierstrassCurve.Jacobian

/-- Rules out a rank-2 `r`-torsion subgroup inside `E(Fp)` once `#E(Fp) <= 2 * p + 1` meets Lagrange's theorem. -/
theorem modulus_sq_gt_card_bound : 2 * Fp.modulus + 1 < Fr.modulus ^ 2 := by
  decide +kernel

/-- Independence from `toPoint generator` would force `r^2 | #E(Fp)`, violating `card_point_le`. -/
theorem exists_nsmul_generator_of_modulus_smul_eq_zero {Q : curve.toAffine.Point}
    (hQ : Fr.modulus • Q = 0) :
    ∃ n : Nat, n < Fr.modulus ∧ Q = n • toPoint generator := by
  classical
  by_contra hnot
  have hind : ∀ i : Fin Fr.modulus, Q ≠ i.val • toPoint generator := by
    intro i he
    exact hnot ⟨i.val, i.isLt, he⟩
  -- An independent `r`-torsion point forces `r^2 | #E(Fp)`, contradicting `#E(Fp) <= 2 * p + 1 < r^2`.
  have hd : Fr.modulus ^ 2 ∣ Nat.card curve.toAffine.Point :=
    CofactorSpan.prime_sq_dvd_card_of_independent Fr.modulus_prime
      (toPoint generator) Q modulus_smul_generator hQ toPoint_generator_ne_zero hind
  have hle := Nat.le_of_dvd (Nat.card_pos (α := curve.toAffine.Point)) hd
  have hc := card_point_le
  have hn := modulus_sq_gt_card_bound
  omega

/-- On points of order dividing `r`, `σ` acts as `[-t^2]`, as it does on the generator. -/
theorem sigmaHom_of_modulus_smul_eq_zero {Q : curve.toAffine.Point} (hQ : Fr.modulus • Q = 0) :
    sigmaHom Q = -((blsX * blsX) • Q) := by
  obtain ⟨n, -, rfl⟩ := exists_nsmul_generator_of_modulus_smul_eq_zero hQ
  rw [_root_.map_nsmul, sigmaHom_generator, neg_nsmul, smul_comm]

/-- The subgroup check accepts a valid point exactly when `[r] P = 0`.

For a finite point the check is `σ(P) = [-t^2] P`, which is Scott's criterion. -/
theorem inSubgroup_iff_modulus_smul_eq_zero {P : G1} (hP : Valid P) :
    inSubgroup P = true ↔ Fr.modulus • toPoint P = 0 := by
  rw [inSubgroup]
  by_cases hi : P.isInfinity = true
  · rw [ite_eq_left hi, (isInfinity_eq_true_iff_toPoint_eq_zero hP).mp hi]
    simp
  · have hv := valid_mulNat (valid_mulNat hP blsX) blsX
    rw [ite_eq_right hi, projectiveEq_eq_true_iff_toPoint_eq (valid_sigma hP) (valid_neg hv),
      toPoint_sigma hP, toPoint_neg hv, toPoint_mulNat (valid_mulNat hP blsX),
      toPoint_mulNat hP, smul_smul]
    exact ⟨modulus_smul_eq_zero_of_sigmaHom, sigmaHom_of_modulus_smul_eq_zero⟩

theorem exists_mulNat_generator_of_inSubgroup {P : G1} (hP : Valid P)
    (hsub : inSubgroup P = true) :
    ∃ n : Nat, n < Fr.modulus ∧ toPoint P = toPoint (mulNat generator n) := by
  obtain ⟨n, hn, he⟩ := exists_nsmul_generator_of_modulus_smul_eq_zero
    ((inSubgroup_iff_modulus_smul_eq_zero hP).mp hsub)
  exact ⟨n, hn, he.trans (toPoint_mulNat valid_generator n).symm⟩

theorem exists_mul_generator_of_inSubgroup {P : G1} (hP : Valid P)
    (hsub : inSubgroup P = true) :
    ∃ a : Fr, toPoint P = toPoint (mul generator a) := by
  obtain ⟨n, hn, he⟩ := exists_mulNat_generator_of_inSubgroup hP hsub
  exact ⟨Fr.ofNat n, by rw [he, mul, Fr.val_ofNat_of_lt hn]⟩

/-- Because `g_1` has order `r` and `s.val < r`, `[s] * g_1` vanishes only at `s = 0`. -/
theorem mul_generator_isInfinity_iff (s : Fr) :
    (mul (generator : G1) s).isInfinity = true ↔ s = 0 := by
  rw [isInfinity_eq_true_iff_toPoint_eq_zero (valid_mul valid_generator s),
    toPoint_mul valid_generator, ← addOrderOf_dvd_iff_nsmul_eq_zero,
    addOrderOf_toPoint_generator]
  constructor
  · intro h
    exact Fr.ext (by rw [Fr.val_zero]; exact Nat.eq_zero_of_dvd_of_lt h (Fr.val_lt s))
  · rintro rfl
    rw [Fr.val_zero]
    exact Nat.dvd_zero _

/-- Key validation (BLS signature draft-04, §2.5) rejects `0` and requires membership in `G1`.

So the discrete logarithm `a` is not zero. -/
theorem exists_mul_generator_of_keyValidatePoint {bytes : Vector UInt8 48} {P : G1}
    (h : keyValidatePoint bytes = .ok P) :
    Valid P ∧ ∃ a : Fr, a ≠ 0 ∧ toPoint P = toPoint (mul generator a) := by
  unfold keyValidatePoint at h
  cases hunc : uncompress bytes with
  | error e =>
    rw [hunc] at h
    cases h
  | ok p =>
    rw [hunc] at h
    dsimp only [Bind.bind, Except.bind, pure, Except.pure, throw, Except.error] at h
    by_cases hinf : p.isInfinity = true
    -- `keyValidatePoint` rejects the point at infinity.
    · rw [ite_eq_left hinf] at h
      cases h
    · rw [ite_eq_right hinf] at h
      by_cases hsub : inSubgroup p = true
      · rw [show (!inSubgroup p) = false by simp [hsub]] at h
        cases h
        have hvalid : Valid P := uncompress_valid hunc
        obtain ⟨a, ha⟩ := exists_mul_generator_of_inSubgroup hvalid hsub
        -- Because `P` is not at infinity, `toPoint P ≠ 0`, forcing the discrete logarithm `a ≠ 0`.
        refine ⟨hvalid, a, ?_, ha⟩
        intro ha0
        subst ha0
        have hp0 : toPoint P = 0 := by
          rw [ha, mul, Fr.val_zero, Law.mulNat_zero, toPoint_zero]
        exact hinf ((isInfinity_eq_true_iff_toPoint_eq_zero hvalid).mpr hp0)
      · rw [show (!inSubgroup p) = true by simp [hsub]] at h
        cases h

end EthLib.Cryptography.Bls.G1
