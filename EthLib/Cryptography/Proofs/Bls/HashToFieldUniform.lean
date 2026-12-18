module

public import EthLib.Cryptography.Bls.HashToCurve
public import EthLib.Cryptography.Proofs.Bls.FpZMod
public import VCVio.OracleComp.Constructions.UniformPreimage
import EthLib.Base.Proofs.ByteOrder
import EthLib.Cryptography.Proofs.ModReduction
import VCVio.OracleComp.Constructions.SampleableType.Measure
import VCVio.OracleComp.EvalDist.DiscreteTVDistBind
import VCVio.OracleComp.EvalDist.DiscreteTVDistPi

/-!
# Proofs: the hash to the field is close to uniform

The hash to the field of [RFC 9380 §5][rfc9380-5] reads each coordinate from 64 expanded bytes.

From 64 uniform bytes, one coordinate is within `2^-134` of uniform.

From uniform bytes, `count` elements of `Fp2` are within `count 2^-133` of uniform.

So are the bytes of the sampler that [RFC 9380 §10.5][rfc9380-10] sketches.

[rfc9380-5]: https://www.rfc-editor.org/rfc/rfc9380#section-5
[rfc9380-10]: https://www.rfc-editor.org/rfc/rfc9380#section-10.5
-/

@[expose] public section

namespace EthLib.Cryptography.Bls.HashToCurve

open EthLib.Cryptography.Bls

/-- The hash to the field reads its elements from the expansion of the message. -/
theorem hashToFieldFp2_eq_map (msg dst : ByteArray) (count : Nat) :
    (hashToFieldFp2 msg dst count : Except BlsError (Vector Fp2 count)) =
      (fun uniform => elementsFromUniform uniform count) <$>
        expandMessageXmd msg dst (count * 2 * 64) := by
  -- The hash expands the message, then reads the elements from the expanded bytes.
  simp only [hashToFieldFp2, elementsFromUniform]
  cases expandMessageXmd msg dst (count * 2 * 64) <;> rfl

open OracleComp OracleComp.UniformPreimage

/-- The coordinate in `ZMod p` that the hash to the field reads from 64 bytes. -/
private noncomputable def readFp (b : Vector UInt8 64) : ZMod Fp.modulus :=
  Fp.toZMod (fpFromBytesL (ByteArray.mk b.toArray) : Fp)

/-- Sixty-four bytes hold `2^512` values. -/
private theorem pow_256_64 : (256 : ℕ) ^ 64 = 2 ^ 512 := by
  rw [show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul]

/-- The big-endian reading of 64 bytes, as a number below `2^512`. -/
private def ofBE64 (b : Vector UInt8 64) : Fin (2 ^ 512) :=
  ⟨Base.ByteOrder.ofBE b.toList,
    (Base.ByteOrder.ofBE_lt b.toList).trans_eq (by rw [Vector.length_toList, pow_256_64])⟩

/-- The big-endian reading of 64 bytes is a bijection onto the numbers below `2^512`. -/
private theorem ofBE64_bijective : Function.Bijective ofBE64 :=
  -- Writing a number back on 64 big-endian bytes inverts the reading.
  Function.bijective_iff_has_inverse.mpr ⟨fun x => Base.ByteOrder.toBE 64 x.val,
    fun b => Base.ByteOrder.toBE_ofBE b,
    fun x => Fin.ext (Base.ByteOrder.ofBE_toBE_of_lt (x.isLt.trans_eq pow_256_64.symm))⟩

/-- The coordinate read from 64 bytes is the cast of their big-endian number. -/
private theorem readFp_eq (b : Vector UInt8 64) :
    readFp b = ((ofBE64 b).val : ZMod Fp.modulus) :=
  Fp.toZMod_ofNat _

/-- Every residue is read from some 64 bytes, since `p < 2^512`. -/
private theorem readFp_surjective : Function.Surjective readFp := by
  intro y
  -- The residue is a number below `p < 2^512`, so some 64 bytes read as it.
  have h381 : (2 : ℕ) ^ 381 < 2 ^ 512 := pow_lt_pow_right₀ (by norm_num) (by norm_num)
  have hy : y.val < 2 ^ 512 := (ZMod.val_lt y).trans (Fp.modulus_lt_two_pow_381.trans h381)
  obtain ⟨b, hb⟩ := ofBE64_bijective.2 ⟨y.val, hy⟩
  exact ⟨b, by rw [readFp_eq, hb, ZMod.natCast_zmod_val]⟩

/-- The bound in integers: `b (p - b) 2^134 < p 2^512`, for `b = 2^512 mod p`. -/
private theorem two_pow_512_mod_bound :
    2 ^ 512 % Fp.modulus * (Fp.modulus - 2 ^ 512 % Fp.modulus) * 2 ^ 134
      < Fp.modulus * 2 ^ 512 := by
  -- Writing `2^512` as `(2^128)^4` keeps each power below the evaluation threshold of `decide`.
  rw [show 512 = 128 * 4 from rfl, pow_mul]
  decide

/-- An element of `Fp2` as its two coordinates in `ZMod p`. -/
noncomputable def fp2EquivZMod : Fp2 ≃ ZMod Fp.modulus × ZMod Fp.modulus where
  toFun e := (Fp.toZMod e.c0, Fp.toZMod e.c1)
  invFun e := { c0 := Fp.toZMod.symm e.1, c1 := Fp.toZMod.symm e.2 }
  left_inv e := by simp only [RingEquiv.symm_apply_apply]
  right_inv e := by simp only [RingEquiv.apply_symm_apply]

/-- The elements read from `count * 128` bytes, each coordinate in `ZMod p`.

The isomorphism from `Fp` to `ZMod p` carries each coordinate, so a bound here carries to `Fp2`. -/
noncomputable def elementsZMod (count : Nat) (u : Vector UInt8 (count * 2 * 64)) :
    Vector (ZMod Fp.modulus × ZMod Fp.modulus) count :=
  (elementsFromUniform (ByteArray.mk u.toArray) count).map fp2EquivZMod

/-- A coordinate read from 64 uniform bytes is at distance `b (p - b) / (p 2^512)` from uniform.

Here `b = 2^512 mod p`.

RFC 9380 §5 bounds the bias by `2^-k = 2^-128` for any `p`; this `p` gives about `2^-134.7`. -/
theorem discreteTVDist_fpFromBytesL :
    discreteTVDist
        ((fun b : Vector UInt8 64 => Fp.toZMod (fpFromBytesL (ByteArray.mk b.toArray) : Fp)) <$>
          ($ᵗ (Vector UInt8 64)))
        ($ᵗ (ZMod Fp.modulus)) =
      ((2 ^ 512 % Fp.modulus : ℕ) : ℝ) * ((Fp.modulus - 2 ^ 512 % Fp.modulus : ℕ) : ℝ) /
        ((Fp.modulus : ℝ) * 2 ^ 512) := by
  -- The coordinate is the cast of the big-endian number, which is uniform below `2^512`.
  have hfun : (fun b : Vector UInt8 64 => Fp.toZMod (fpFromBytesL (ByteArray.mk b.toArray) : Fp))
      = (fun x : Fin (2 ^ 512) => (x.val : ZMod Fp.modulus)) ∘ ofBE64 :=
    funext readFp_eq
  rw [hfun, comp_map, discreteTVDist.congr_evalDistEq
    ((SampleableType.map_uniformSample_evalDistEq_of_bijective ofBE64_bijective).map _)
    EvalDistEq.rfl, discreteTVDist_natCast_uniform, Nat.cast_pow, Nat.cast_ofNat]

/-- That distance is below `2^-134`. -/
theorem discreteTVDist_fpFromBytesL_lt :
    discreteTVDist
        ((fun b : Vector UInt8 64 => Fp.toZMod (fpFromBytesL (ByteArray.mk b.toArray) : Fp)) <$>
          ($ᵗ (Vector UInt8 64)))
        ($ᵗ (ZMod Fp.modulus)) < 1 / 2 ^ 134 := by
  have hp0 : (0 : ℝ) < Fp.modulus := Nat.cast_pos.mpr Fp.modulus_pos
  rw [discreteTVDist_fpFromBytesL, div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
  -- The inequality in reals is the cast of the one in integers.
  have h := Nat.cast_lt (α := ℝ) |>.mpr two_pow_512_mod_bound
  rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at h

/-- The `count * 128` bytes as 64-byte blocks: block `(i, j)` starts at byte `64 (2 i + j)`. -/
private def splitBytes (count : ℕ) :
    Vector UInt8 (count * 2 * 64) ≃ (Fin count × Fin 2 → Vector UInt8 64) :=
  (arrayVectorEquivFin UInt8 _).trans <|
    (Equiv.arrowCongr ((Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans
      finProdFinEquiv).symm (Equiv.refl UInt8)).trans <|
      (Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => (arrayVectorEquivFin UInt8 64).symm)

/-- The coordinates `(i, 0)` and `(i, 1)` as the pair of element `i`. -/
private def pairUp (count : ℕ) :
    (Fin count × Fin 2 → ZMod Fp.modulus) ≃ Vector (ZMod Fp.modulus × ZMod Fp.modulus) count :=
  (Equiv.curry _ _ _).trans <|
    (Equiv.piCongrRight fun _ => piFinTwoEquiv fun _ => ZMod Fp.modulus).trans
      (arrayVectorEquivFin _ count).symm

/-- The 64 bytes at `64 (2 i + j)` are block `(i, j)` of the split. -/
private theorem extract_eq_splitBytes {count : ℕ} (u : Vector UInt8 (count * 2 * 64))
    (i : Fin count) (j : Fin 2) {off : ℕ} (hoff : off = 64 * (i.val * 2 + j.val)) :
    (ByteArray.mk u.toArray).extract off (off + 64) =
      ByteArray.mk (splitBytes count u (i, j)).toArray := by
  subst hoff
  -- Both sides hold 64 bytes, and they agree byte by byte.
  ext1
  rw [ByteArray.data_extract]
  apply Array.ext
  · simp only [Array.size_extract, Vector.size_toArray]
    omega
  · intro k h1 h2
    -- Byte `k` of block `(i, j)` is byte `k + 64 (j + 2 i)` of the whole.
    simp only [Array.getElem_extract, Vector.getElem_toArray, splitBytes, arrayVectorEquivFin,
      Equiv.symm_trans, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.symm_mk, Equiv.trans_apply,
      Equiv.coe_fn_mk, Equiv.curry_apply, Equiv.piCongrRight_apply, Pi.map_apply,
      Vector.toArray_ofFn, Array.getElem_ofFn, Function.curry_apply, Equiv.arrowCongr_apply,
      Equiv.coe_refl, Equiv.symm_symm, Equiv.coe_trans, Equiv.prodCongr_apply,
      Function.comp_apply, Prod.map_apply, id_eq, finProdFinEquiv_apply_val]
    congr 1
    omega

/-- The elements read from the bytes are the coordinates read from their blocks, paired up. -/
private theorem elementsZMod_eq (count : ℕ) (u : Vector UInt8 (count * 2 * 64)) :
    elementsZMod count u = pairUp count (fun ij => readFp (splitBytes count u ij)) := by
  apply Vector.ext
  intro i hi
  simp only [elementsZMod, fp2EquivZMod, elementsFromUniform, Vector.map_ofFn, Vector.getElem_ofFn,
    Function.comp_apply, pairUp, arrayVectorEquivFin, Equiv.symm_mk, Equiv.trans_apply,
    Equiv.curry_apply, Equiv.coe_fn_mk, Equiv.piCongrRight_apply, piFinTwoEquiv_apply, Fin.isValue,
    Pi.map_apply, Function.curry_apply, Prod.mk.injEq]
  -- Element `i` reads its coordinates from blocks `(i, 0)` and `(i, 1)`.
  rw [extract_eq_splitBytes u ⟨i, hi⟩ 0 (off := 64 * (i * 2)) (by simp),
    extract_eq_splitBytes u ⟨i, hi⟩ 1 (off := 64 * (i * 2 + 1)) (by simp)]
  exact ⟨rfl, rfl⟩

/-- The `count` elements read from uniform bytes are within `count 2^-133` of uniform.

Each element has two coordinates, each within `2^-134`. -/
theorem discreteTVDist_elementsZMod_le (count : Nat) :
    discreteTVDist (elementsZMod count <$> ($ᵗ (Vector UInt8 (count * 2 * 64))))
      ($ᵗ (Vector (ZMod Fp.modulus × ZMod Fp.modulus) count)) ≤ count / 2 ^ 133 := by
  -- Reading the elements is splitting the bytes, reading each block, then pairing up.
  have hmap : elementsZMod count <$> ($ᵗ (Vector UInt8 (count * 2 * 64))) =
      pairUp count <$> ((fun b ij => readFp (b ij)) <$>
        (splitBytes count <$> ($ᵗ (Vector UInt8 (count * 2 * 64))))) := by
    simp only [Functor.map_map]
    congr 1
    funext u
    exact elementsZMod_eq count u
  calc _ = discreteTVDist
        (pairUp count <$> ((fun b ij => readFp (b ij)) <$>
          ($ᵗ (Fin count × Fin 2 → Vector UInt8 64))))
        (pairUp count <$> ($ᵗ (Fin count × Fin 2 → ZMod Fp.modulus))) := by
        -- Both splitting and pairing up are bijections, so they keep uniform samples uniform.
        rw [hmap]
        exact discreteTVDist.congr_evalDistEq
          (((SampleableType.map_uniformSample_evalDistEq_of_bijective
            (splitBytes count).bijective).map _).map _)
          (SampleableType.map_uniformSample_evalDistEq_of_bijective (pairUp count).bijective).symm
    _ ≤ discreteTVDist
        ((fun b ij => readFp (b ij)) <$> ($ᵗ (Fin count × Fin 2 → Vector UInt8 64)))
        ($ᵗ (Fin count × Fin 2 → ZMod Fp.modulus)) := discreteTVDist.map_le _ _ _
    -- Each of the `2 count` coordinates is within `2^-134` of uniform.
    _ ≤ ∑ _ij : Fin count × Fin 2, (1 / 2 ^ 134 : ℝ) :=
        discreteTVDist_map_uniform_pi_le_sum (fun _ => ZMod Fp.modulus)
          (fun _ => Vector UInt8 64) (fun _ => readFp) (fun _ => 1 / 2 ^ 134)
          (fun _ => discreteTVDist_fpFromBytesL_lt.le)
    _ = count / 2 ^ 133 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
        ring

/-- Every `count` elements are read from some bytes. -/
theorem elementsZMod_surjective (count : Nat) : Function.Surjective (elementsZMod count) := by
  intro v
  -- Pick 64 bytes for each coordinate of the elements, then join the blocks.
  choose b hb using readFp_surjective
  refine ⟨(splitBytes count).symm fun ij => b ((pairUp count).symm v ij), ?_⟩
  rw [elementsZMod_eq, Equiv.apply_symm_apply]
  simp only [hb, Equiv.apply_symm_apply]

/-- Uniform bytes that read as `count` uniform elements are within `count 2^-133` of uniform.

The coordinates sit on disjoint blocks of 64 bytes.

So the sampler amounts to an independent uniform preimage of each coordinate.

RFC 9380 §10.5 sketches this sampler. -/
theorem discreteTVDist_sampleUniformPreimage_elementsZMod_le (count : Nat) :
    discreteTVDist
      ($ᵗ (Vector (ZMod Fp.modulus × ZMod Fp.modulus) count) >>= fun a =>
        sampleUniformPreimage (elementsZMod count) a
          (preimage_nonempty (elementsZMod count) (elementsZMod_surjective count) a))
      ($ᵗ (Vector UInt8 (count * 2 * 64))) ≤ count / 2 ^ 133 := by
  -- Resampling the bytes of uniform elements is as far from uniform as reading uniform bytes.
  rw [discreteTVDist_bind_sampleUniformPreimage_uniform_eq_discreteTVDist_map _
    (elementsZMod_surjective count)]
  exact discreteTVDist_elementsZMod_le count

end EthLib.Cryptography.Bls.HashToCurve
