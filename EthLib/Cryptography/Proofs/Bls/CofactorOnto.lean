module

public import EthLib.Cryptography.Proofs.AdmissibleEncoding
public import EthLib.Cryptography.Proofs.Bls.CofactorEffective
public import EthLib.Cryptography.Proofs.Bls.CofactorSubgroupLanding
public import EthLib.Cryptography.Proofs.Bls.G2SubgroupSpan
public import EthLib.Cryptography.Proofs.Bls.Security.Refinement

/-!
# Proofs: the cofactor clearing of `G2` maps the twist onto the multiples of `g2`

RFC 9380 §7 clears the cofactor by multiplying by `h_eff`, given in §8.8.2.

EthLib computes it with the endomorphism of RFC 9380 Appendix G.3, equal to that product.

On the points of the twist, the image of that map is exactly the multiples of `g2`.

So the map is a surjective group homomorphism onto that group.

Such maps are 0-generalized admissible, by the general form of Lemma 13 of [Brier et al.][bcimrt].

[bcimrt]: https://eprint.iacr.org/2009/340
-/

@[expose] public section

namespace EthLib.Cryptography.Bls.HashToCurve

open AdmissibleEncoding Security

/-- **The multiples of `g2` are the points of the twist that `r` sends to zero.** -/
theorem mem_G2Sub_iff {P : G2.curve.toAffine.Point} : P ∈ G2Sub ↔ Fr.modulus • P = 0 := by
  constructor
  · rintro ⟨k, rfl⟩
    rw [smul_comm, G2.modulus_smul_generator, zsmul_zero]
  · intro hP
    obtain ⟨n, -, rfl⟩ := G2.exists_nsmul_generator_of_modulus_smul_eq_zero hP
    exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples _) n

/-- The effective cofactor is coprime to the order `r` of `g2`. -/
theorem hEff_coprime_modulus : Nat.Coprime H_EFF_G2 Fr.modulus := by
  decide +kernel

/-- **The image of the cofactor clearing is the multiples of `g2`.** -/
theorem range_cofactorHom : cofactorHom.range = G2Sub := by
  apply le_antisymm
  -- Every image is sent to zero by `r`.
  · rintro _ ⟨P, rfl⟩
    exact mem_G2Sub_iff.mpr (cofactorHom_modulus_smul P)
  · rintro _ ⟨k, rfl⟩
    -- The cofactor is invertible modulo `r`, so `g2` is the image of `u • g2`.
    obtain ⟨u, -, hu⟩ :=
      Nat.exists_mul_mod_eq_one_of_coprime hEff_coprime_modulus (by decide +kernel)
    have hg : cofactorHom (u • G2.toPoint G2.generator) = G2.toPoint G2.generator := by
      rw [cofactorHom_apply, smul_smul]
      have h := Nat.div_add_mod (H_EFF_G2 * u) Fr.modulus
      rw [hu] at h
      rw [← h, add_smul, mul_smul, smul_comm,
        G2.modulus_smul_generator, nsmul_zero, zero_add, one_smul]
    refine ⟨k • u • G2.toPoint G2.generator, ?_⟩
    rw [map_zsmul, hg]

/-- The cofactor clearing, as a map onto the multiples of `g2`. -/
noncomputable def cofactorOnto : G2.curve.toAffine.Point →+ G2Sub :=
  cofactorHom.codRestrict _ fun P => range_cofactorHom ▸ AddMonoidHom.mem_range.mpr ⟨P, rfl⟩

/-- The cofactor clearing onto the multiples of `g2` is the multiplication by `h_eff`. -/
theorem coe_cofactorOnto (P : G2.curve.toAffine.Point) :
    (cofactorOnto P : G2.curve.toAffine.Point) = H_EFF_G2 • P :=
  cofactorHom_apply P

/-- The cofactor clearing reaches every multiple of `g2`. -/
theorem cofactorOnto_surjective : Function.Surjective cofactorOnto := by
  rintro ⟨y, hy⟩
  obtain ⟨P, hP⟩ := AddMonoidHom.mem_range.mp (range_cofactorHom ▸ hy)
  exact ⟨P, Subtype.ext hP⟩

/-- The points of the twist, as a finite type, used only for their uniform law. -/
noncomputable instance instFintypeTwistPoint : Fintype G2.curve.toAffine.Point := Fintype.ofFinite _

/-- A uniform point of the twist, used only for its law. -/
noncomputable instance instSampleableTypeTwistPoint : SampleableType G2.curve.toAffine.Point :=
  SampleableType.ofFintype _

/-- A uniform multiple of `g2`, used only for its law. -/
noncomputable instance instSampleableTypeG2Sub : SampleableType G2Sub :=
  SampleableType.ofFintype _

/-- **The cofactor clearing is a 0-generalized admissible encoding onto the multiples of `g2`.**

Its sampler draws a uniform preimage, and need not be efficient. -/
theorem isGenAdmissible_cofactorOnto :
    IsGenAdmissible cofactorOnto (uniformPreimageSampler cofactorOnto cofactorOnto_surjective) 0 :=
  isGenAdmissible_addMonoidHom _ cofactorOnto_surjective

end EthLib.Cryptography.Bls.HashToCurve
