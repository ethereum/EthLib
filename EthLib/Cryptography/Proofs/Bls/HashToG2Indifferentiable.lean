module

public import EthLib.Cryptography.Proofs.AdmissibleHash
public import EthLib.Cryptography.Proofs.Bls.CofactorOnto
public import EthLib.Cryptography.Proofs.Bls.HashToFieldUniform
public import EthLib.Cryptography.Proofs.Bls.HashToCurveValidity
import EthLib.Cryptography.Proofs.Hash.Sha256

/-!
# Proofs: the hash to `G2` is indifferentiable from a random oracle

After the message expansion, the hash to `G2` of RFC 9380 §8.8.2 reads two elements of `Fp2`.

It maps each to the twist, adds the two points and clears the cofactor.

Let the expansion be a random oracle onto 256 bytes, and the sum of the maps `ε`-admissible.

Then the hash is indifferentiable from a random oracle onto the multiples of `g2`.

RFC 9380 §10.1 states this, after [Brier et al., CRYPTO 2010][bcimrt].

[bcimrt]: https://eprint.iacr.org/2009/340
-/

@[expose] public section

namespace EthLib.Cryptography.Bls.HashToCurve

open OracleComp AdmissibleEncoding Indifferentiability Security

/-- The element of `Fp2` with the coordinates `(e_0, e_1)` in `ZMod p`. -/
noncomputable def fp2OfZMod (e : ZMod Fp.modulus × ZMod Fp.modulus) : Fp2 :=
  ⟨Fp.toZMod.symm e.1, Fp.toZMod.symm e.2⟩

/-- Steps 2 to 4 of the hash to `G2`: each element mapped to the twist, then the sum.

Each map is the simplified SWU map to `E'`, then the 3-isogeny to the twist. -/
noncomputable def mapPair (u : Vector (ZMod Fp.modulus × ZMod Fp.modulus) 2) :
    G2.curve.toAffine.Point :=
  G2.toPoint (G2.add (isoMapG2 (simpleSwu (fp2OfZMod u[0])))
    (isoMapG2 (simpleSwu (fp2OfZMod u[1]))))

/-- The hash to `G2` after the expansion, from 256 bytes read as two elements of `Fp2`. -/
noncomputable def encodeG2 (u : Vector UInt8 (2 * 2 * 64)) : G2Sub :=
  cofactorOnto (mapPair (elementsZMod 2 u))

/-- Each step of the expansion loop appends one block of 32 bytes. -/
private theorem size_foldl_bI (b0 dp : ByteArray) (l : List ℕ) (x : ByteArray × ByteArray) :
    (l.foldl (fun b a => (b.1 ++ bI b0 dp b.2 a, bI b0 dp b.2 a)) x).1.size =
      x.1.size + 32 * l.length := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih, ByteArray.size_append, bI, Hash.Sha256.hash_size,
      List.length_cons]
    ring

/-- The message expansion returns as many bytes as it is asked for. -/
theorem size_of_expandMessageXmd_ok {msg dst u : ByteArray} {n : Nat}
    (h : expandMessageXmd msg dst n = .ok u) : u.size = n := by
  unfold expandMessageXmd at h
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    Std.Legacy.Range.size, Hash.Sha256.DIGEST_SIZE_BYTES, pure_bind] at h
  dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  -- The three checks fail with an error; the two choices of tag return the extracted bytes.
  split_ifs at h <;> cases h
  all_goals
    rw [ByteArray.size_extract, size_foldl_bI, ByteArray.size_append, Hash.Sha256.hash_size,
      List.length_range']
    omega

/-- The message expansion returns 256 bytes on every message and nonempty tag. -/
theorem exists_expandMessageXmd_eq_vector (msg dst : ByteArray) (hdst : dst.size ≠ 0) :
    ∃ u : Vector UInt8 (2 * 2 * 64),
      expandMessageXmd msg dst (2 * 2 * 64) = .ok (ByteArray.mk u.toArray) := by
  obtain ⟨v, hv⟩ := expandMessageXmd_256_ok msg dst hdst
  exact ⟨⟨v.data, size_of_expandMessageXmd_ok hv⟩, hv⟩

/-- An element of `Fp2` sent to `ZMod p` coordinate by coordinate comes back unchanged. -/
private theorem fp2OfZMod_toZMod (e : Fp2) : fp2OfZMod (Fp.toZMod e.c0, Fp.toZMod e.c1) = e := by
  simp only [fp2OfZMod, RingEquiv.symm_apply_apply]

/-- **The hash to `G2` is the encoding of the expanded bytes, when the expansion succeeds.** -/
theorem hashToG2_eq_encodeG2 {msg dst : ByteArray} {u : Vector UInt8 (2 * 2 * 64)}
    (hu : expandMessageXmd msg dst (2 * 2 * 64) = .ok (ByteArray.mk u.toArray)) :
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
  have he : ∀ i (hi : i < 2), fp2OfZMod (elementsZMod 2 u)[i] = us[i] := fun i hi => by
    simp only [elementsZMod, Vector.getElem_map, fp2OfZMod_toZMod, hus]
  simp only [encodeG2, cofactorOnto, AddMonoidHom.codRestrict_apply, mapPair]
  rw [he 0, he 1]

/-- **The hash to `G2` is indifferentiable from a random oracle onto the multiples of `g2`.**

Assume the expansion is a random oracle onto 256 bytes, and the sum of the maps `ε`-admissible.

A game with `q` calls has chances at most `q (2^-132 + 2 ε)` apart in the two worlds. -/
theorem indifferentiableRo_encodeG2
    {I : G2.curve.toAffine.Point → ProbComp (Vector (ZMod Fp.modulus × ZMod Fp.modulus) 2)}
    -- Unproved: Farashahi et al. (Math. Comp. 2013, §5.3) treat only fields of size 3 mod 4.
    {ε : ℝ} (h : IsAdmissible mapPair I ε) :
    IndifferentiableRo ByteArray encodeG2 (fun q => q * ENNReal.ofReal (2 / 2 ^ 133 + 2 * ε)) := by
  -- Reading the two elements: within `2^-132` of uniform, with a uniform preimage as sampler.
  have h₁ := isGenAdmissible_uniformPreimageSampler (elementsZMod_surjective 2)
  have h₁' : IsGenAdmissible (elementsZMod 2) _ (2 / 2 ^ 133) :=
    ⟨h₁.preimage, h₁.close.trans (by exact_mod_cast discreteTVDist_elementsZMod_le 2)⟩
  -- Then the sum of the two maps, then the cofactor clearing.
  have h₃ := isGenAdmissible_cofactorOnto.comp (h.isGenAdmissible.comp h₁')
  have hε : (0 : ℝ) + (2 * ε + 2 / 2 ^ 133) = 2 / 2 ^ 133 + 2 * ε := by ring
  rw [hε] at h₃
  exact h₃.indifferentiableRo

end EthLib.Cryptography.Bls.HashToCurve
