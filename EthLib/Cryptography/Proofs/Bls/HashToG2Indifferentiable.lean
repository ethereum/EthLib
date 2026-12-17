module

public import EthLib.Cryptography.Proofs.AdmissibleHash
public import EthLib.Cryptography.Proofs.Bls.CofactorOnto
public import EthLib.Cryptography.Proofs.Bls.HashToFieldUniform
import EthLib.Cryptography.Proofs.Bls.HashToCurveValidity
import EthLib.Cryptography.Proofs.Bls.ExpandMessage

/-!
# Proofs: the hash to `G2` is indifferentiable from a random oracle

After the message expansion, the hash to `G2` of RFC 9380 §8.8.2 composes admissible encodings.

If the sum of the two maps is close to uniform, it is indifferentiable from a random oracle.

That oracle takes its values in the multiples of `g2`, as [RFC 9380 §10.1][rfc] asks.

The composition follows [Brier et al., CRYPTO 2010][bcimrt].

[rfc]: https://www.rfc-editor.org/rfc/rfc9380#section-10.1
[bcimrt]: https://eprint.iacr.org/2009/340
-/

@[expose] public section

namespace EthLib.Cryptography.Bls.HashToCurve

open OracleComp AdmissibleEncoding Indifferentiability Security

/-- Steps 2 to 4 of `hash_to_curve` in RFC 9380 §3: each element mapped to the twist, then the sum.

Each map is the simplified SWU map to `E'`, then the 3-isogeny to the twist. -/
noncomputable def mapToCurveSum (u : Vector (ZMod Fp.modulus × ZMod Fp.modulus) 2) :
    G2.curve.toAffine.Point :=
  G2.toPoint (G2.add (isoMapG2 (simpleSwu (fp2EquivZMod.symm u[0])))
    (isoMapG2 (simpleSwu (fp2EquivZMod.symm u[1]))))

/-- The hash to `G2` after the expansion, from 256 bytes read as two elements of `Fp2`. -/
noncomputable def encodeG2 (u : Vector UInt8 (2 * 2 * 64)) : G2Sub :=
  cofactorOnto (mapToCurveSum (elementsZMod 2 u))

/-- The message expansion returns a vector of 256 bytes on every message and nonempty tag. -/
theorem exists_expandMessageXmd_eq_vector (msg dst : ByteArray) (hdst : dst.size ≠ 0) :
    ∃ u : Vector UInt8 (2 * 2 * 64),
      expandMessageXmd msg dst (2 * 2 * 64) = .ok (ByteArray.mk u.toArray) := by
  obtain ⟨v, hv⟩ := expandMessageXmd_256_ok msg dst hdst
  exact ⟨⟨v.data, size_of_expandMessageXmd_eq_ok hv⟩, hv⟩

/-- **The hash to `G2` is the encoding of the expanded bytes, when the expansion succeeds.** -/
theorem hashToG2_eq_encodeG2 {msg dst : ByteArray} {u : Vector UInt8 (2 * 2 * 64)}
    (hu : expandMessageXmd msg dst (2 * 2 * 64) = .ok (ByteArray.mk u.toArray)) :
    (hashToG2 msg dst).map G2.toPoint = .ok (encodeG2 u : G2.curve.toAffine.Point) := by
  -- The hash returns a point that represents the encoding.
  obtain ⟨P, hP, hPt⟩ :
      ∃ P, hashToG2 msg dst = .ok P ∧ G2.toPoint P = (encodeG2 u : G2.curve.toAffine.Point) := by
    -- The hash to the field reads its two elements from the expanded bytes.
    have hf : (hashToFieldFp2 msg dst 2 : Except BlsError (Vector Fp2 2)) =
        .ok (elementsFromUniform (ByteArray.mk u.toArray) 2) := by
      rw [hashToFieldFp2_eq_map, hu]
      rfl
    refine ⟨_, by rw [hashToG2, hf, Base.ok_bind]; rfl, ?_⟩
    set us : Vector Fp2 2 := elementsFromUniform (ByteArray.mk u.toArray) 2 with hus
    have hv := G2.valid_add (simpleSwu_isoMapG2_valid us[0]) (simpleSwu_isoMapG2_valid us[1])
    rw [toPoint_clearCofactor hv]
    -- Each coordinate goes to `ZMod p` and back.
    have he : ∀ i (hi : i < 2), fp2EquivZMod.symm (elementsZMod 2 u)[i] = us[i] := fun i hi => by
      simp only [elementsZMod, Vector.getElem_map, Equiv.symm_apply_apply, hus]
    simp only [encodeG2, cofactorOnto, AddMonoidHom.codRestrict_apply, mapToCurveSum]
    rw [he 0, he 1]
  rw [hP, ← hPt]
  rfl

/-- **If the sum of the two maps is within `ε` of uniform, the hash to `G2` is indifferentiable.**

With the expansion as a random oracle, it is one onto the multiples of `g2`, to `q (2^-132 + ε)`. -/
theorem indifferentiableRo_encodeG2 {ε : ℝ}
    -- The sum of the two maps sends a uniform pair within `ε` of uniform; EthLib does not prove it.
    (h : discreteTVDist (mapToCurveSum <$> ($ᵗ (Vector (ZMod Fp.modulus × ZMod Fp.modulus) 2)))
      ($ᵗ G2.curve.toAffine.Point) ≤ ε) :
    -- For `q` calls: `2^-132` for reading the field elements, `ε` for the maps, 0 for the cofactor.
    IndifferentiableRo ByteArray encodeG2 (fun q => q * ENNReal.ofReal (2 / 2 ^ 133 + ε)) := by
  -- Reading the two elements: within `2^-132` of uniform, with a uniform preimage as sampler.
  have h₁ := isGenAdmissible_uniformPreimageSampler (elementsZMod_surjective 2)
  have h₁' : IsGenAdmissible (elementsZMod 2) _ (2 / 2 ^ 133) :=
    ⟨h₁.preimage, h₁.close.trans (by exact_mod_cast discreteTVDist_elementsZMod_le 2)⟩
  -- The sum of the two maps, with a uniform preimage as sampler where one exists.
  have h₂ : IsGenAdmissible mapToCurveSum (preimageSampler mapToCurveSum) ε :=
    have h₀ := isGenAdmissible_preimageSampler mapToCurveSum
    ⟨h₀.preimage, h₀.close.trans h⟩
  -- Then the cofactor clearing.
  have h₃ := isGenAdmissible_cofactorOnto.comp (h₂.comp h₁')
  have hε : (0 : ℝ) + (ε + 2 / 2 ^ 133) = 2 / 2 ^ 133 + ε := by ring
  rw [hε] at h₃
  exact h₃.indifferentiableRo

end EthLib.Cryptography.Bls.HashToCurve
