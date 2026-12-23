module

public import EthLib.Cryptography.Proofs.Bls.G1CofactorPoints
public import EthLib.Cryptography.Proofs.Bls.CofactorSpan

/-!
# Proofs: G1 curve order and effective cofactor clearing

Source: RFC 9380 §7 and §8.8.1, where `h_eff = 1 - x = 3 * 11 * 10177 * 859267 * 52437899`.

`h = 0x396c8c005555e1568c00aaab0000aaab` is the cofactor of the [pairing-friendly draft][pfc].

Torsion points give `h | #ker` and `r | #image`, and `#E(Fp) ≤ 2p + 1 < 2hr` allows nothing more.

So the kernel of `[h_eff]` has size `h`, its image has size `r`, and `#E(Fp) = h * r`.

Every point of the `r`-subgroup has `h` preimages under `[h_eff]`, one of them in that subgroup.

[pfc]: https://datatracker.ietf.org/doc/html/draft-irtf-cfrg-pairing-friendly-curves-11#section-4.2.1
-/

@[expose] public section

namespace EthLib.Cryptography.Bls.MapToCurve

open G1 G1Rotation CofactorSpan

/-- The cofactor `h` of `E(Fp)`, from the pairing-friendly curves draft, §4.2.1.

It is `(x - 1)^2 / 3 = 3 * 11^2 * 10177^2 * 859267^2 * 52437899^2`. -/
private def cofactor : Nat :=
  0x396c8c005555e1568c00aaab0000aaab

/-- The multiplication by `h_eff` as a group homomorphism on `E(Fp)`. -/
private noncomputable def clearingHom : curve.toAffine.Point →+ curve.toAffine.Point :=
  H_EFF_G1 • AddMonoidHom.id _

private theorem mem_clearing_ker {q : Nat} {P : curve.toAffine.Point}
    (hdvd : q ∣ H_EFF_G1) (hP : q • P = 0) : P ∈ clearingHom.ker := by
  change H_EFF_G1 • P = 0
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp
    (dvd_trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hP) hdvd)

private theorem prime_sq_dvd_clearing_ker {q : Nat} {P Q : curve.toAffine.Point}
    (hq : q.Prime) (hdvd : q ∣ H_EFF_G1) (hP : q • P = 0) (hQ : q • Q = 0)
    (hne : P ≠ 0) (hind : ∀ i : Fin q, Q ≠ i.val • P) :
    q ^ 2 ∣ Nat.card clearingHom.ker :=
  prime_sq_dvd_card_of_mem hq clearingHom.ker (mem_clearing_ker hdvd hP)
    (mem_clearing_ker hdvd hQ) hP hQ hne hind

private theorem cofactor_dvd_clearing_ker : cofactor ∣ Nat.card clearingHom.ker := by
  have hfact : cofactor = 3 * 11 ^ 2 * 10177 ^ 2 * 859267 ^ 2 * 52437899 ^ 2 := by decide
  rw [hfact]
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_
    (prime_sq_dvd_clearing_ker (by norm_num) (by decide) p52437899_torsion q52437899_torsion
      p52437899_ne_zero q52437899_not_nsmul)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_
    (prime_sq_dvd_clearing_ker (by norm_num) (by decide) p859267_torsion q859267_torsion
      p859267_ne_zero q859267_not_nsmul)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_
    (prime_sq_dvd_clearing_ker (by norm_num) (by decide) p10177_torsion q10177_torsion
      p10177_ne_zero q10177_not_nsmul)
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) ?_
    (prime_sq_dvd_clearing_ker (by norm_num) (by decide) p11_torsion q11_torsion p11_ne_zero
      q11_not_nsmul)
  exact prime_dvd_card_of_mem (by norm_num) clearingHom.ker
    (mem_clearing_ker (by decide) p3_torsion) p3_torsion p3_ne_zero

/-- A scalar inverse of `h_eff` modulo `r` inverts `[h_eff]` on every `r`-torsion point. -/
private theorem exists_inverse_scalar :
    ∃ m : Nat, ∀ P : curve.toAffine.Point,
      Fr.modulus • P = 0 → clearingHom (m • P) = P := by
  obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    (show Nat.Coprime H_EFF_G1 Fr.modulus by decide) Fr.modulus_prime.one_lt
  refine ⟨m, fun P hP => ?_⟩
  change H_EFF_G1 • (m • P) = P
  rw [smul_smul, ← Nat.div_add_mod (H_EFF_G1 * m) Fr.modulus, hm, add_smul,
    mul_comm Fr.modulus, ← smul_smul, hP, nsmul_zero, zero_add, one_smul]

private theorem modulus_dvd_clearing_range : Fr.modulus ∣ Nat.card clearingHom.range := by
  obtain ⟨m, hm⟩ := exists_inverse_scalar
  exact prime_dvd_card_of_mem Fr.modulus_prime clearingHom.range
    ⟨m • toPoint generator, hm _ modulus_smul_generator⟩ modulus_smul_generator
    toPoint_generator_ne_zero

/-- If `h ∣ a`, `r ∣ b` and `0 < a * b < 2 * h * r`, then `a = h` and `b = r`. -/
private theorem eq_of_dvd_of_mul_lt {a b h r : Nat} (ha : h ∣ a) (hb : r ∣ b)
    (hpos : 0 < a * b) (hbound : a * b < h * r * 2) : a = h ∧ b = r := by
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  rw [mul_mul_mul_comm h i r j] at hpos hbound
  have hlt := Nat.lt_of_mul_lt_mul_left hbound
  have hne : i * j ≠ 0 := fun hz => by rw [hz, mul_zero] at hpos; exact Nat.lt_irrefl _ hpos
  have hone : i * j = 1 := by omega
  rw [Nat.eq_one_of_mul_eq_one_left hone, Nat.eq_one_of_mul_eq_one_right hone, mul_one, mul_one]
  exact ⟨rfl, rfl⟩

private theorem clearingHom_cards :
    Nat.card clearingHom.ker = cofactor ∧ Nat.card clearingHom.range = Fr.modulus := by
  apply eq_of_dvd_of_mul_lt cofactor_dvd_clearing_ker modulus_dvd_clearing_range
  · rw [AddSubgroup.card_ker_mul_card_range]
    exact Nat.card_pos
  · rw [AddSubgroup.card_ker_mul_card_range]
    exact lt_of_le_of_lt card_point_le (by decide)

/-- The curve `E(Fp)` of BLS12-381 has exact order `h * r`. -/
theorem _root_.EthLib.Cryptography.Bls.G1.card_point :
    Nat.card curve.toAffine.Point =
      0x396c8c005555e1568c00aaab0000aaab * Fr.modulus := by
  rw [← AddSubgroup.card_ker_mul_card_range clearingHom,
    clearingHom_cards.1, clearingHom_cards.2]
  rfl

/-- Cofactor clearing sends every valid point to the subgroup of order `r`. -/
theorem clearCofactorG1_inSubgroup {P : G1} (hP : Valid P) :
    inSubgroup (clearCofactorG1 P) = true := by
  apply (inSubgroup_iff_modulus_smul_eq_zero (valid_mulNat hP _)).mpr
  rw [toPoint_mulNat hP]
  have hdvd : addOrderOf (clearingHom (toPoint P)) ∣ Fr.modulus := by
    rw [← clearingHom_cards.2]
    exact clearingHom.range.addOrderOf_dvd_natCard ⟨toPoint P, rfl⟩
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp hdvd

/-- Every point of the `r`-subgroup has exactly `h` rational preimages under `[h_eff]`. -/
theorem card_clearCofactorG1_fiber
    -- A valid point in the `r`-subgroup.
    {Q : G1} (hQ : Valid Q) (hsub : inSubgroup Q = true) :
    -- Its fiber under `[h_eff]` on `E(Fp)` has size `h`.
    Nat.card {P : curve.toAffine.Point // H_EFF_G1 • P = toPoint Q} =
      0x396c8c005555e1568c00aaab0000aaab := by
  obtain ⟨m, hm⟩ := exists_inverse_scalar
  have hinv := hm _ ((inSubgroup_iff_modulus_smul_eq_zero hQ).mp hsub)
  rw [← hinv]
  exact (Nat.card_congr (clearingHom.fiberEquivKer (m • toPoint Q))).trans clearingHom_cards.1

/-- Effective cofactor clearing maps the `r`-subgroup onto itself. -/
theorem exists_clearCofactorG1_eq
    -- A valid point in the `r`-subgroup.
    {Q : G1} (hQ : Valid Q) (hsub : inSubgroup Q = true) :
    -- Some valid point in the `r`-subgroup clears to the same affine point.
    ∃ P : G1, Valid P ∧ inSubgroup P = true ∧ toPoint (clearCofactorG1 P) = toPoint Q := by
  obtain ⟨m, hm⟩ := exists_inverse_scalar
  have hord := (inSubgroup_iff_modulus_smul_eq_zero hQ).mp hsub
  have hP := valid_mulNat hQ m
  refine ⟨mulNat Q m, hP, (inSubgroup_iff_modulus_smul_eq_zero hP).mpr ?_, ?_⟩
  · rw [toPoint_mulNat hQ, smul_comm, hord, nsmul_zero]
  · rw [clearCofactorG1, toPoint_mulNat hP, toPoint_mulNat hQ]
    exact hm _ hord

/-- The kernel of `[h_eff]` on `E(Fp)` coincides with the kernel of `[h]`. -/
private theorem clearingHom_eq_zero_iff (P : curve.toAffine.Point) :
    clearingHom P = 0 ↔ cofactor • P = 0 := by
  constructor
  · intro hP
    rw [← clearingHom_cards.1]
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (clearingHom.ker.addOrderOf_dvd_natCard hP)
  · intro hP
    have hr : addOrderOf (clearingHom P) ∣ Fr.modulus := by
      rw [← clearingHom_cards.2]
      exact clearingHom.range.addOrderOf_dvd_natCard ⟨P, rfl⟩
    have hh : addOrderOf (clearingHom P) ∣ cofactor := by
      rw [addOrderOf_dvd_iff_nsmul_eq_zero, ← _root_.map_nsmul, hP, _root_.map_zero]
    have hd := Nat.dvd_gcd hh hr
    rw [show Nat.gcd cofactor Fr.modulus = 1 by decide] at hd
    exact AddMonoid.addOrderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hd)

/-- Effective clearing sends a valid point to infinity exactly when multiplying by `h` does. -/
theorem clearCofactorG1_isInfinity_iff
    -- A valid point on `E(Fp)`.
    {P : G1} (hP : Valid P) :
    -- Effective clearing gives infinity exactly when `[h] P` does.
    (clearCofactorG1 P).isInfinity = true ↔
      (mulNat P 0x396c8c005555e1568c00aaab0000aaab).isInfinity = true := by
  rw [clearCofactorG1, isInfinity_eq_true_iff_toPoint_eq_zero (valid_mulNat hP _),
    isInfinity_eq_true_iff_toPoint_eq_zero (valid_mulNat hP _), toPoint_mulNat hP,
    toPoint_mulNat hP]
  exact clearingHom_eq_zero_iff (toPoint P)

end EthLib.Cryptography.Bls.MapToCurve
