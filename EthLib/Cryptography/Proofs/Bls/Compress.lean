module

import EthLib.Base.Proofs.Bytes
public import EthLib.Cryptography.Bls.Compress
public import EthLib.Cryptography.Proofs.Bls.G1Group
-- The kernel reduces the check of the zero tail, which needs the body of the bounded `all`.
import all Init.Data.Nat.Fold

/-!
# Proofs: the square root in `Fp` and the compressed encoding of `G1`

The square root computes `a^((p + 1) / 4)`, since `p = 3 mod 4`.

It squares back to `a` exactly on the squares.

Decompressing the compression of a valid point gives back the same group element.

The converse direction shows that the encoding is canonical.

- Every point that decompression returns lies on the curve.
- Compressing it gives back the exact input bytes.
- So two different byte strings never decode to the same point.

The lemmas on the flags of the header byte serve the `G2` encoding too.
-/
@[expose] public section

open EthLib.Base (bytesOfVector size_bytesOfVector
  bytesOfVector_injective getElem_eq_get!_bytesOfVector bytesOfVector_set bytesOfVector_mk_data
  byteArray_get!_set!_self byteArray_get!_set!_ne byteArray_ext_get! byteArray_set!_set!
  byteArray_set!_get!_self)

deriving instance DecidableEq for EthLib.Cryptography.Bls.BlsError
deriving instance DecidableEq for EthLib.Cryptography.Bls.G1

namespace EthLib.Cryptography.Bls.Fp

set_option maxRecDepth 4000

/-- Soundness of `Fp.sqrt`: a returned root squares to the input. -/
theorem sqrt_ok {a c : Fp} (h : Fp.sqrt a = .ok c) : c * c = a := by
  -- Soundness is the final check of the square root.
  rw [Fp.sqrt] at h
  -- The candidate as an atom, so that no step evaluates its power by the fixed exponent.
  generalize Fp.sqrtCandidate a = cand at h
  by_cases hbeq : (cand * cand).beq a = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hbeq)] at h
    cases h
    exact Fp.beq_iff.mp hbeq
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hbeq)] at h
    cases h

/-- The core Euler-criterion computation, phrased over `ZMod`. -/
private theorem pow_sqrt_exponent {x y : ZMod Fp.modulus} (h : y * y = x) :
    x ^ ((Fp.modulus + 1) / 4) * x ^ ((Fp.modulus + 1) / 4) = x := by
  by_cases hy : y = 0
  · subst hy
    rw [← h, mul_zero, zero_pow (by decide : (Fp.modulus + 1) / 4 ≠ 0),
        mul_zero]
  · subst h
    rw [← pow_add, ← pow_two, ← pow_mul,
        show 2 * ((Fp.modulus + 1) / 4 + (Fp.modulus + 1) / 4)
          = (Fp.modulus - 1) + 2 by decide,
        pow_add, ZMod.pow_card_sub_one_eq_one hy, one_mul, pow_two]

/-- Completeness of `Fp.sqrt`: it succeeds on every square. -/
theorem sqrt_complete {a b : Fp} (h : b * b = a) :
    Fp.sqrt a = .ok (Fp.powNat a ((Fp.modulus + 1) / 4)) := by
  -- Completeness is Euler's criterion.
  have hcand : Fp.powNat a ((Fp.modulus + 1) / 4) * Fp.powNat a ((Fp.modulus + 1) / 4) = a := by
    apply toZMod.injective
    rw [toZMod_mul, toZMod_powNat]
    exact pow_sqrt_exponent (by rw [← toZMod_mul, h])
  rw [Fp.sqrt, Fp.sqrtCandidate_eq_powNat,
    ite_eq_left (show (Fp.powNat a ((Fp.modulus + 1) / 4) *
      Fp.powNat a ((Fp.modulus + 1) / 4)).beq a = true from Fp.beq_iff.mpr hcand)]

/-- A root returned by the square root that the extensions read from `Fp` squares to its input. -/
theorem baseField_sqrt_mul_self {a c : Fp} (h : BaseField.sqrt a = some c) : c * c = a := by
  rw [baseField_sqrt] at h
  cases hs : Fp.sqrt a with
  | error e => rw [hs] at h; cases h
  | ok c' => rw [hs] at h; cases h; exact sqrt_ok hs

/-- The square root that the extensions read from `Fp` succeeds on every square. -/
theorem baseField_sqrt_complete {a b : Fp} (h : b * b = a) :
    BaseField.sqrt a = some (Fp.powNat a ((Fp.modulus + 1) / 4)) := by
  rw [baseField_sqrt, sqrt_complete h]
  rfl

/-- The candidate for a square root squares to the input or its negation. -/
theorem sqrtCandidate_sq_or_neg (a : Fp) :
    Fp.sqrtCandidate a * Fp.sqrtCandidate a = a ∨
      Fp.sqrtCandidate a * Fp.sqrtCandidate a = -a := by
  have h (x : ZMod Fp.modulus) :
      let s := x ^ ((Fp.modulus + 1) / 4)
      s * s = x ∨ s * s = -x := by
    intro s
    by_cases hx : x = 0
    · left
      subst hx
      simp [s, zero_pow (by decide : (Fp.modulus + 1) / 4 ≠ 0)]
    · have hs : (s * s) * (s * s) = x * x := by
        dsimp only [s]
        rw [← pow_add, ← pow_add,
          show ((Fp.modulus + 1) / 4 + (Fp.modulus + 1) / 4) +
              ((Fp.modulus + 1) / 4 + (Fp.modulus + 1) / 4) =
              (Fp.modulus - 1) + 2 by decide,
          pow_add, ZMod.pow_card_sub_one_eq_one hx, one_mul, pow_two]
      have hfac : (s * s - x) * (s * s + x) = 0 := by linear_combination hs
      rcases mul_eq_zero.mp hfac with hpos | hneg
      · exact Or.inl (sub_eq_zero.mp hpos)
      · exact Or.inr (eq_neg_of_add_eq_zero_left hneg)
  have hs := h (Fp.toZMod a)
  dsimp only at hs
  rw [← Fp.toZMod_powNat] at hs
  rw [Fp.sqrtCandidate_eq_powNat]
  rcases hs with hs | hs
  · exact Or.inl (Fp.toZMod.injective (by rw [Fp.toZMod_mul]; exact hs))
  · exact Or.inr (Fp.toZMod.injective (by rw [Fp.toZMod_mul, Fp.toZMod_neg]; exact hs))

/-! ## Big-endian bytes

The encoder of `Fp` writes the integer of an element as 48 big-endian bytes.

The decoder reads them back, and it rejects an integer of at least `p`. -/

/-- The bytes of an element are those of its integer. -/
private theorem toBytesBE_data (x : Fp) :
    (Fp.toBytesBE x).data.toList = (Base.ByteOrder.toBE 48 x.val).toList := by
  rw [show Fp.toBytesBE x = Montgomery.toBytesBE x from rfl, Montgomery.toBytesBE_eq]
  unfold Fp.val
  rfl

/-- Decoding the encoding of a field element recovers its value. -/
private theorem ofBE_toBytesBE (x : Fp) :
    Base.ByteOrder.ofBE (Fp.toBytesBE x).data.toList = x.val := by
  rw [toBytesBE_data]
  exact Base.ByteOrder.ofBE_toBE_of_lt (lt_of_lt_of_le (val_lt x) (by decide))

set_option exponentiation.threshold 400 in
/-- The most significant byte of a canonical field element has its top three bits clear (`< 0x20`).

This holds since `p < 2^381 = 32·2^376`. -/
theorem toBytesBE_head_lt (x : Fp) : ((Fp.toBytesBE x).get! 0).toNat < 0x20 := by
  have hv : x.val < 256 ^ 48 := lt_of_lt_of_le (val_lt x) (by decide)
  -- Split the 48 bytes into the head byte and the 47 after it.
  obtain ⟨b, rest, hbr⟩ : ∃ b rest, (Fp.toBytesBE x).data.toList = b :: rest := by
    rw [toBytesBE_data]
    cases h : (Base.ByteOrder.toBE 48 x.val).toList with
    | nil =>
      have := congrArg List.length h
      rw [Base.ByteOrder.length_toList_toBE] at this
      simp at this
    | cons b rest => exact ⟨b, rest, rfl⟩
  have hlen : rest.length = 47 := by
    have := congrArg List.length hbr
    rw [toBytesBE_data, Base.ByteOrder.length_toList_toBE] at this
    simp at this
    omega
  have hget : (Fp.toBytesBE x).get! 0 = b := by
    show (Fp.toBytesBE x).data[0]! = b
    rw [← Array.getElem!_toList, hbr]
    rfl
  have hval : b.toNat * 256 ^ 47 + Base.ByteOrder.ofBE rest = x.val := by
    rw [← hlen, ← Base.ByteOrder.ofBE_cons, ← hbr, toBytesBE_data,
      Base.ByteOrder.ofBE_toBE_of_lt hv]
  have hlt : x.val < 32 * 256 ^ 47 := lt_of_lt_of_le (val_lt x) (by decide)
  rw [hget]
  have : b.toNat * 256 ^ 47 < 32 * 256 ^ 47 := by omega
  exact Nat.lt_of_mul_lt_mul_right this

/-- Decoding the 48 bytes of an element gives it back. -/
theorem fromBytesBE_toBytesBE (x : Fp) : Fp.fromBytesBE x.toBytesBE = .ok x := by
  unfold Fp.fromBytesBE
  rw [size_toBytesBE]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte]
  rw [show x.toBytesBE = Montgomery.toBytesBE x from rfl, Montgomery.ofBytesBE_toBytesBE]

/-! ## Canonical byte encoding

A field element has exactly one 48-byte encoding.
Decoding rejects every value at or above `p`, and big-endian bytes of a fixed length have no slack.
-/

/-- Encoding a decoded field element gives back the input bytes. -/
theorem toBytesBE_fromBytesBE {b : ByteArray} {x : Fp}
    (h : Fp.fromBytesBE b = .ok x) : Fp.toBytesBE x = b := by
  rw [Fp.fromBytesBE] at h
  split at h
  -- A size other than 48 is rejected, so it cannot produce a field element.
  · cases h
  · rename_i hsz
    have hs : b.size = 48 := by omega
    have hl : (List.ofFn (n := 4 * 12) fun k => b[0 + k.val]!) = b.data.toList := by
      apply List.ext_getElem (by simp [hs])
      intro i h1 h2
      simp only [List.getElem_ofFn, Nat.zero_add, Array.getElem_toList]
      rw [getElem!_pos b i (by simp at h1; omega)]
      rfl
    rw [Montgomery.ofBytesBE_eq, hl] at h
    by_cases hlt : Base.ByteOrder.ofBE b.data.toList < params.p
    -- An in-range value is the decoded element itself, and it writes the same bytes.
    --
    -- Rewriting the test alone keeps the decoded element unevaluated.
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)] at h
      generalize hy : Montgomery.ofNat (M := params) (Base.ByteOrder.ofBE b.data.toList) = y at h
      cases h
      subst hy
      have hv :
          Montgomery.toNat (Montgomery.ofNat (M := params) (Base.ByteOrder.ofBE b.data.toList)) =
          Base.ByteOrder.ofBE b.data.toList := by
        have := val_ofNat_of_lt (n := Base.ByteOrder.ofBE b.data.toList) hlt
        unfold Fp.val at this
        exact this
      have hlen : b.data.toList.length = 4 * 12 := by simp [hs]
      apply ByteArray.ext
      apply Array.toList_inj.mp
      show (Montgomery.toBytesBE _).data.toList = _
      rw [Montgomery.toBytesBE_eq, hv, ← hlen, Base.ByteOrder.toList_toBE_ofBE]
    -- A value at or above p is rejected.
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)] at h
      cases h

/-- A decoded field element has the integer of the input bytes. -/
theorem val_of_fromBytesBE {b : ByteArray} {x : Fp} (h : Fp.fromBytesBE b = .ok x) :
    x.val = Base.ByteOrder.ofBE b.data.toList := by
  rw [← toBytesBE_fromBytesBE h, ofBE_toBytesBE]

end EthLib.Cryptography.Bls.Fp

/-! ## Flags in the compressed header byte

Byte 0 of a compressed point carries three flags above the five high bits of `x`.

```text
    bit    7            6          5      4 3 2 1 0
         [ compressed | infinity | sign | high bits of x ]
           0x80         0x40       0x20   0x1f
```

In `G2`, the high bits are those of `x.c1`.

A canonical coordinate is below `2^381`, so its top byte is below `0x20`, clear of the flags.

Each lemma below reads one field back from the byte that compression writes, in `G1` and `G2`.

The last one rebuilds the byte from the fields that decompression reads.
-/

namespace EthLib.Cryptography.Bls.CompressedHeader

set_option maxRecDepth 4000

/-- Compression with the sign set keeps the compression flag readable. -/
theorem signSet_compressedFlag_ne_zero (B0 : UInt8) :
    (B0 ||| 0x80 ||| 0x20) &&& 0x80 ≠ 0 := by
  -- Check all 256 byte values in the kernel.
  rcases B0 with ⟨⟨i⟩⟩; revert i; decide

/-- For a top byte below `0x20`, compression with the sign set leaves the infinity flag clear. -/
theorem signSet_infinityFlag_eq_zero (B0 : UInt8) (hb0 : B0 < 0x20) :
    (B0 ||| 0x80 ||| 0x20) &&& 0x40 = 0 := by
  -- Check all 256 byte values in the kernel, where values from 0x20 up hold vacuously.
  rcases B0 with ⟨⟨i⟩⟩; revert i hb0; decide

/-- Compression with the sign set makes the sign flag readable. -/
theorem signSet_signFlag_ne_zero (B0 : UInt8) :
    (B0 ||| 0x80 ||| 0x20) &&& 0x20 ≠ 0 := by
  -- Check all 256 byte values in the kernel.
  rcases B0 with ⟨⟨i⟩⟩; revert i; decide

/-- For a top byte below `0x20`, compression with the sign set keeps the high bits readable. -/
theorem signSet_highBits_eq (B0 : UInt8) (hb0 : B0 < 0x20) :
    (B0 ||| 0x80 ||| 0x20) &&& 0x1f = B0 := by
  -- Check all 256 byte values in the kernel, where values from 0x20 up hold vacuously.
  rcases B0 with ⟨⟨i⟩⟩; revert i hb0; decide

/-- Compression with the sign clear keeps the compression flag readable. -/
theorem signClear_compressedFlag_ne_zero (B0 : UInt8) :
    (B0 ||| 0x80) &&& 0x80 ≠ 0 := by
  -- Check all 256 byte values in the kernel.
  rcases B0 with ⟨⟨i⟩⟩; revert i; decide

/-- For a top byte below `0x20`, compression with the sign clear leaves the infinity flag clear. -/
theorem signClear_infinityFlag_eq_zero (B0 : UInt8) (hb0 : B0 < 0x20) :
    (B0 ||| 0x80) &&& 0x40 = 0 := by
  -- Check all 256 byte values in the kernel, where values from 0x20 up hold vacuously.
  rcases B0 with ⟨⟨i⟩⟩; revert i hb0; decide

/-- For a top byte below `0x20`, compression with the sign clear leaves the sign flag clear. -/
theorem signClear_signFlag_eq_zero (B0 : UInt8) (hb0 : B0 < 0x20) :
    (B0 ||| 0x80) &&& 0x20 = 0 := by
  -- Check all 256 byte values in the kernel, where values from 0x20 up hold vacuously.
  rcases B0 with ⟨⟨i⟩⟩; revert i hb0; decide

/-- For a top byte below `0x20`, compression with the sign clear keeps the high bits readable. -/
theorem signClear_highBits_eq (B0 : UInt8) (hb0 : B0 < 0x20) :
    (B0 ||| 0x80) &&& 0x1f = B0 := by
  -- Check all 256 byte values in the kernel, where values from 0x20 up hold vacuously.
  rcases B0 with ⟨⟨i⟩⟩; revert i hb0; decide

/-- A compressed header byte is rebuilt from its five low bits and its sign flag.

The byte must have the compression flag set and the infinity flag clear.

```text
    head            = 1 0 s x x x x x
    head &&& 0x1f   = 0 0 0 x x x x x
    | 0x80          = 1 0 0 x x x x x
    | 0x20 (if s)   = 1 0 s x x x x x  = head
```
-/
theorem highBits_or_flags_eq_self (head : UInt8)
    (hc : (head &&& 0x80) ≠ 0) (hi : (head &&& 0x40) = 0) :
    (if (head &&& 0x20) ≠ 0 then (head &&& 0x1f) ||| 0x80 ||| 0x20
     else (head &&& 0x1f) ||| 0x80) = head := by
  -- Check all 256 byte values in the kernel.
  rcases head with ⟨⟨i⟩⟩; revert i hc hi; decide

end EthLib.Cryptography.Bls.CompressedHeader

namespace EthLib.Cryptography.Bls.G1

open WeierstrassCurve.Jacobian
open scoped EthLib.Cryptography.Bls.Fp
open EthLib.Cryptography.Bls.CompressedHeader

set_option maxRecDepth 4000

/-! ## Affine coordinates satisfy the curve equation -/

/-- Pure `ZMod` curve identity whose term structure matches `toAffine` and uncompress's `rhs`.

So it transfers to the spec goal by `exact` (defeq: `Fin`-mul ≡ `ZMod`-mul). -/
private theorem curve_eq_aux (x y z w : ZMod Fp.modulus) (hw : z * w = 1)
    (heq : y ^ 2 = x ^ 3 + 4 * z ^ 6) :
    (y * (w * w * w)) * (y * (w * w * w))
      = x * (w * w) * (x * (w * w)) * (x * (w * w)) + 4 := by
  have h6 : (z * w) ^ 6 = 1 := by rw [hw, one_pow]
  linear_combination w ^ 6 * heq + 4 * h6

private theorem z_mul_inverse {p : G1} (hz : ¬ p.z.isZero = true) :
    Fp.toZMod p.z * Fp.toZMod p.z.inverse = 1 := by
  rw [Fp.toZMod_inverse]
  exact mul_inv_cancel₀ (fun hh => hz (isZero_iff.mpr hh))

/-- The affine `y` squares to `x^3 + 4` (matching uncompress's `rhs`). -/
theorem affine_sqrt_witness {p : G1} (h : Valid p) (hz : ¬ p.z.isZero = true) :
    (p.toAffine).2 * (p.toAffine).2
      = (p.toAffine).1 * (p.toAffine).1 * (p.toAffine).1 + Fp.ofNat 4 := by
  have heq := valid_equation h
  rw [rep_x, rep_y, rep_z] at heq
  have hw := z_mul_inverse hz
  simp only [G1.toAffine, Fp.baseField_isZero, Fp.baseField_inverse, ite_eq_right hz]
  apply Fp.toZMod.injective
  push_toZMod
  linear_combination curve_eq_aux (Fp.toZMod p.x) (Fp.toZMod p.y) (Fp.toZMod p.z)
    (Fp.toZMod p.z.inverse) hw heq

/-! ## Sign-bit recovery -/

/-- Sign bit flips under negation of a nonzero element (`p` is odd, so `y ≠ p − y`). -/
theorem signBit_neg {y : Fp} (hy : y ≠ 0) :
    Fp.signBit (-y) = !Fp.signBit y := by
  have hy0 : 0 < y.val := Nat.pos_of_ne_zero (fun hh => hy (Fp.ext (hh.trans Fp.val_zero.symm)))
  have hylt : y.val < Fp.modulus := Fp.val_lt y
  have hv : (-y).val = Fp.modulus - y.val := by
    rw [Fp.val_neg, Nat.mod_eq_of_lt (by omega)]
  have hodd : Fp.modulus % 2 = 1 := by decide
  unfold Fp.signBit
  rw [hv, show Fp.modulus - (Fp.modulus - y.val) = y.val from by omega]
  rcases Nat.lt_trichotomy y.val (Fp.modulus - y.val) with h | h | h
  · rw [decide_eq_true (show Fp.modulus - y.val > y.val by omega),
      decide_eq_false (show ¬ y.val > Fp.modulus - y.val by omega), Bool.not_false]
  · omega
  · rw [decide_eq_false (show ¬ Fp.modulus - y.val > y.val by omega),
      decide_eq_true (show y.val > Fp.modulus - y.val by omega), Bool.not_true]

/-! ## The two square roots -/

/-- `yPos = ±ya`: any square root of `ya^2` is `ya` or `-ya`.

This holds since `ZMod Fp.modulus` is a domain, as `p` is prime. -/
theorem sqrt_pm {ya yPos : ZMod Fp.modulus}
    (h : yPos * yPos = ya * ya) : yPos = ya ∨ yPos = -ya := by
  have hfac : (yPos - ya) * (yPos + ya) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact Or.inl (sub_eq_zero.mp h1)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h2)

/-- Uncompress's sign selection recovers the original `y` from `±y` and the stored sign bit. -/
private theorem sign_recovery {ya yPos : Fp} (hsq : yPos * yPos = ya * ya) :
    (if Fp.signBit yPos = Fp.signBit ya then yPos else -yPos) = ya := by
  have hz : Fp.toZMod yPos * Fp.toZMod yPos = Fp.toZMod ya * Fp.toZMod ya := by
    rw [← Fp.toZMod_mul, ← Fp.toZMod_mul, hsq]
  rcases sqrt_pm hz with h | h
  · rw [show yPos = ya from Fp.toZMod.injective h, ite_eq_left rfl]
  · rw [show yPos = -ya from Fp.toZMod.injective (h.trans (Fp.toZMod_neg ya).symm)]
    by_cases hya : ya = 0
    · subst hya
      have hn : -(0 : Fp) = 0 :=
        Fp.toZMod.injective (by rw [Fp.toZMod_neg, Fp.toZMod_zero, neg_zero])
      rw [hn, ite_eq_left rfl]
    · rw [signBit_neg hya, ite_eq_right (Bool.not_ne_self _), neg_neg]

/-! ## `toPoint` of the affine normalization -/

private theorem xval_aux (x z w : ZMod Fp.modulus) (hw : z * w = 1) :
    x * (w * w) * z ^ 2 = x := by linear_combination x * (z * w + 1) * hw

private theorem yval_aux (y z w : ZMod Fp.modulus) (hw : z * w = 1) :
    y * (w * w * w) * z ^ 3 = y := by
  linear_combination y * ((z * w) ^ 2 + z * w + 1) * hw

/-- The compressed-then-decompressed point (affine, `z = 1`) denotes the same group element as `p`.
-/
theorem toPoint_affine_normalize {p : G1} (hz : ¬ p.z.isZero = true) :
    toPoint { x := (p.toAffine).1, y := (p.toAffine).2, z := Fp.one } = toPoint p := by
  have hzne : Fp.toZMod p.z ≠ 0 := fun hh => hz (isZero_iff.mpr hh)
  have hw := z_mul_inverse hz
  have hone : rep ⟨(p.toAffine).1, (p.toAffine).2, Fp.one⟩ 2 ≠ 0 := by
    rw [rep_z, Fp.one_def, Fp.toZMod_one]
    exact one_ne_zero
  refine Point.toAffine_of_equiv (equiv_of_X_eq_of_Y_eq hone hzne ?_ ?_)
  · -- rep q 0 * rep p 2 ^ 2 = rep p 0 * rep q 2 ^ 2
    simp only [rep_x, rep_z, G1.toAffine, Fp.baseField_isZero, Fp.baseField_inverse,
      ite_eq_right hz, Fp.one_def]
    push_toZMod
    linear_combination xval_aux (Fp.toZMod p.x) (Fp.toZMod p.z) (Fp.toZMod p.z.inverse) hw
  · simp only [rep_y, rep_z, G1.toAffine, Fp.baseField_isZero, Fp.baseField_inverse,
      ite_eq_right hz, Fp.one_def]
    push_toZMod
    linear_combination yval_aux (Fp.toZMod p.y) (Fp.toZMod p.z) (Fp.toZMod p.z.inverse) hw

/-! ## Compress → uncompress round-trip -/

private theorem compress_inf {p : G1} (hinf : p.isInfinity = true) :
    compress p = infinityBytes := by
  unfold compress; simp only [Id.run, hinf, ite_true]; rfl

private theorem compress_noninf {p : G1} (hinf : ¬ p.isInfinity = true)
    {xa ya : Fp} (hpa : p.toAffine = (xa, ya)) :
    bytesOfVector (compress p) =
      (let base := (Fp.toBytesBE xa).set! 0 ((Fp.toBytesBE xa).get! 0 ||| 0x80)
       if Fp.signBit ya then base.set! 0 (base.get! 0 ||| 0x20) else base) := by
  unfold compress
  simp only [Id.run, hinf, hpa, Bool.false_eq_true, ↓reduceIte]
  -- Each byte read and write of the vector is the same read and write of its bytes.
  split <;> simp only
      [pure, bytesOfVector_set, getElem_eq_get!_bytesOfVector, bytesOfVector_mk_data]

/-- The infinity encoding starts with the byte `0xc0`. -/
private theorem infinityBytes_head : infinityBytes[0] = 0xc0 := by decide

/-- The 48-byte infinity encoding decodes to the zero point. -/
theorem uncompress_infinityBytes :
    uncompress infinityBytes = .ok zero := by
  have hhead := infinityBytes_head
  have htail : tailAllZero (bytesOfVector infinityBytes) 1 = true := by decide
  rw [uncompress]
  -- Select the infinity branch from its header, without reducing field arithmetic.
  have hC : ¬ (!decide (infinityBytes[0] &&& 0x80 ≠ 0)) = true := by rw [hhead]; decide
  have hI : infinityBytes[0] &&& 0x40 ≠ 0 := by rw [hhead]; decide
  have hflags : ¬ (decide (infinityBytes[0] &&& 0x20 ≠ 0) || decide (infinityBytes[0] ≠ 0xc0) ||
      !tailAllZero (bytesOfVector infinityBytes) 1) = true := by
    rw [hhead, htail]; decide
  rw [ite_eq_right hC, ite_eq_left hI, ite_eq_right hflags]

/-- Sign selection in `uncompress` (a `Prop`-equality condition) recovers `y` from `±y`.

It reads the stored sign bit. -/
private theorem sign_recovery' {ya yPos : Fp} {P : Prop} [Decidable P]
    (hsq : yPos * yPos = ya * ya)
    (hP : P ↔ (Fp.signBit ya = true)) :
    (if (Fp.signBit yPos = true) = P then yPos else -yPos) = ya := by
  have key : ((Fp.signBit yPos = true) = P) ↔ (Fp.signBit yPos = Fp.signBit ya) := by
    rw [eq_iff_iff, hP]
    by_cases h1 : Fp.signBit yPos = true <;> by_cases h2 : Fp.signBit ya = true <;>
      simp_all
  rw [if_congr key rfl rfl]
  exact sign_recovery hsq

set_option linter.auxLemma false in
/-- Decompression recovers `(xa, ya, 1)` from bytes `cb` that meet the flag and coordinate facts. -/
private theorem uncompress_of_facts
    -- The affine coordinates `xa` and `ya`, a root `yPos`, and the 48 input bytes `cb`.
    {xa ya yPos : Fp} {cb : Vector UInt8 48}
    -- The compression flag of the first byte is set.
    (hc : ((bytesOfVector cb).get! 0 &&& 0x80) ≠ 0)
    -- The infinity flag of the first byte is clear.
    (hi : ((bytesOfVector cb).get! 0 &&& 0x40) = 0)
    -- The sign flag of the first byte is set exactly when `ya` has sign bit 1.
    (hsg : ((bytesOfVector cb).get! 0 &&& 0x20 ≠ 0) ↔ (Fp.signBit ya = true))
    -- Without its three flag bits, the bytes are the big-endian encoding of `xa`.
    (hmaskeq : (bytesOfVector cb).set! 0 ((bytesOfVector cb).get! 0 &&& 0x1f) = Fp.toBytesBE xa)
    -- The square root of `xa^3 + 4` succeeds with `yPos`.
    (hsqrt : Fp.sqrt (xa * xa * xa + Fp.ofNat 4) = .ok yPos)
    -- The squares of `yPos` and `ya` are equal.
    (hysq : yPos * yPos = ya * ya) :
    -- Decompression returns the point `(xa, ya, 1)`.
    uncompress cb = .ok { x := xa, y := ya, z := Fp.one } := by
  rw [uncompress]
  -- The header byte of the vector is the first byte of its bytes.
  have hhead : cb[0] = (bytesOfVector cb).get! 0 := getElem_eq_get!_bytesOfVector cb 0 (by decide)
  have hC : ¬ (!decide (cb[0] &&& 0x80 ≠ 0)) = true := by simp [hhead, hc]
  have hI : ¬ (cb[0] &&& 0x40 ≠ 0) := by simp [hhead, hi]
  rw [ite_eq_right hC, ite_eq_right hI]
  extract_lets xb
  have hxb : bytesOfVector xb = Fp.toBytesBE xa := by
    simpa only [xb, bytesOfVector_set, hhead] using hmaskeq
  rw [hxb, Fp.fromBytesBE_toBytesBE]
  simp (config := { zeta := false, iota := false, beta := false }) only [uncompress.match_1.eq_2]
  extract_lets rhs
  rw [show Fp.sqrt rhs = .ok yPos from hsqrt]
  simp (config := { zeta := false, iota := false, beta := false }) only [uncompress.match_1.eq_2]
  extract_lets y
  rw [show y = ya from by
    simpa only [y, hhead] using sign_recovery' hysq hsg]

/-- **Compression round-trip.**

For any valid point `p`, `compress` followed by `uncompress` succeeds.

It returns a point `q` denoting the same group element (`toPoint q = toPoint p`).

This is the encoding half of the BLS G1 serialization spec. -/
theorem uncompress_compress {p : G1} (h : Valid p) :
    ∃ q, uncompress (compress p) = .ok q ∧ toPoint q = toPoint p := by
  by_cases hinf : p.isInfinity = true
  · refine ⟨zero, ?_, ?_⟩
    · rw [compress_inf hinf]; exact uncompress_infinityBytes
    · rw [toPoint_zero]
      exact (Point.toAffine_of_Z_eq_zero (W := curve)
        (isZero_iff.mp hinf : rep p 2 = 0)).symm
  · rcases hpa : p.toAffine with ⟨xa, ya⟩
    set B0 := (Fp.toBytesBE xa).get! 0 with hB0
    have hb0 : B0 < 0x20 := by
      rw [hB0, UInt8.lt_iff_toNat_lt]; exact Fp.toBytesBE_head_lt xa
    have hsqw : ya * ya = xa * xa * xa + Fp.ofNat 4 := by
      have := affine_sqrt_witness h hinf; rw [hpa] at this; exact this
    -- The proof relies on `p ≡ 3 (mod 4)`, so the square root of `Fp` is exact.
    have hsqrt := Fp.sqrt_complete hsqw
    have hysq : Fp.powNat (xa * xa * xa + Fp.ofNat 4) ((Fp.modulus + 1) / 4)
        * Fp.powNat (xa * xa * xa + Fp.ofNat 4) ((Fp.modulus + 1) / 4)
        = ya * ya := by rw [Fp.sqrt_ok hsqrt, ← hsqw]
    have hsz48 : (Fp.toBytesBE xa).size = 48 := Fp.size_toBytesBE xa
    have hcp := compress_noninf hinf hpa
    have hother : ∀ i, i ≠ 0 → (bytesOfVector (compress p)).get! i = (Fp.toBytesBE xa).get! i := by
      intro i hi0
      rw [hcp]; dsimp only
      by_cases hs : Fp.signBit ya
      · rw [ite_eq_left hs, byteArray_get!_set!_ne _ _ hi0, byteArray_get!_set!_ne _ _ hi0]
      · rw [ite_eq_right hs, byteArray_get!_set!_ne _ _ hi0]
    have hsize : (bytesOfVector (compress p)).size = 48 := size_bytesOfVector _
    -- Compression records only the affine `x` plus the sign of `y`.
    --
    -- So decompression rebuilds the canonical `z = 1` representative.
    refine ⟨⟨xa, ya, Fp.one⟩, ?_, ?_⟩
    -- The proof relies on `p` being prime.
    --
    -- Both square roots are `±y`, recovered via the stored sign bit.
    · by_cases hs : Fp.signBit ya
      · have hhead : (bytesOfVector (compress p)).get! 0 = B0 ||| 0x80 ||| 0x20 := by
          rw [hcp]; dsimp only
          rw [ite_eq_left hs,
            byteArray_get!_set!_self _ _ (by rw [ByteArray.size_set!, hsz48]; decide),
            byteArray_get!_set!_self _ _ (by rw [hsz48]; decide)]
        refine uncompress_of_facts (by rw [hhead]; exact signSet_compressedFlag_ne_zero B0)
          (by rw [hhead]; exact signSet_infinityFlag_eq_zero B0 hb0) ?_ ?_ hsqrt hysq
        · rw [hhead]
          exact ⟨fun _ => hs, fun _ => signSet_signFlag_ne_zero B0⟩
        · refine byteArray_ext_get! (by rw [ByteArray.size_set!, hsize, hsz48]) (fun i hi' => ?_)
          rw [ByteArray.size_set!, hsize] at hi'
          by_cases hi0 : i = 0
          · subst hi0
            rw [byteArray_get!_set!_self _ _ (by rw [hsize]; decide), hhead, ← hB0]
            exact signSet_highBits_eq B0 hb0
          · rw [byteArray_get!_set!_ne _ _ hi0, hother i hi0]
      · have hhead : (bytesOfVector (compress p)).get! 0 = B0 ||| 0x80 := by
          rw [hcp]; dsimp only
          rw [ite_eq_right hs, byteArray_get!_set!_self _ _ (by rw [hsz48]; decide)]
        refine uncompress_of_facts (by rw [hhead]; exact signClear_compressedFlag_ne_zero B0)
          (by rw [hhead]; exact signClear_infinityFlag_eq_zero B0 hb0) ?_ ?_ hsqrt hysq
        · rw [hhead]
          exact ⟨fun hne => absurd (signClear_signFlag_eq_zero B0 hb0) hne,
            fun hh => absurd hh hs⟩
        · refine byteArray_ext_get! (by rw [ByteArray.size_set!, hsize, hsz48]) (fun i hi' => ?_)
          rw [ByteArray.size_set!, hsize] at hi'
          by_cases hi0 : i = 0
          · subst hi0
            rw [byteArray_get!_set!_self _ _ (by rw [hsize]; decide), hhead, ← hB0]
            exact signClear_highBits_eq B0 hb0
          · rw [byteArray_get!_set!_ne _ _ hi0, hother i hi0]
    -- The Jacobian representative is generally not preserved, but the underlying curve point is.
    --
    -- The coordinates may change, since compression scales to `z = 1`.
    --
    -- The group element does not change.
    · have := toPoint_affine_normalize (p := p) hinf
      rw [hpa] at this; exact this

/-! ## Converse round-trip: every accepted encoding is canonical

Decompression followed by compression returns the input bytes.

So two different byte strings never decode to the same point.

The proof rests on three facts:

- A field element has exactly one 48-byte encoding.
- No point on the curve has `y = 0`, so the sign bit always picks one of two distinct roots.
- The point at infinity is accepted only as `0xc0` followed by 47 zero bytes.
-/

/-! ### No curve point has `y = 0` -/

/-- The equation `x^3 + 4 = 0` has no solution modulo `p`.

Equivalently, `-4` is not a cube modulo `p`. -/
private theorem cube_add_four_ne_zero_zmod (x : ZMod Fp.modulus) :
    x * x * x + 4 ≠ 0 := by
  -- The kernel shows that `-4` is not a cube modulo `p`:
  -- - `p - 1` is divisible by 3, so the cubes form a subgroup of index 3 in the nonzero residues.
  -- - By Euler's criterion for cubes, a nonzero cube `a` must satisfy `a^((p - 1) / 3) = 1`.
  -- - The kernel evaluates `(-4)^((p - 1) / 3) mod p` and finds a value other than 1.
  intro h
  -- `-4` is the natural number `p - 4` modulo `p`.
  have h4 : ((Fp.modulus - 4 : Nat) : ZMod Fp.modulus) = -4 := by decide
  -- The root gives `x^3 = p - 4`, which the kernel's power refutes.
  exact PowMod.pow_ne_natCast 3 (Fp.modulus - 4) (by decide) (by rw [h4]; decide)
    (by decide +kernel) x (by rw [h4]; linear_combination h)

/-- The curve right-hand side `x^3 + 4` never vanishes over the base field.

So every point on the curve `y^2 = x^3 + 4` has `y ≠ 0`.

This makes the two square roots `y` and `-y` distinct, so the sign bit of a compressed point always selects exactly one of them.
-/
theorem cube_add_four_ne_zero (x : Fp) : x * x * x + Fp.ofNat 4 ≠ 0 := by
  -- Read the equation in `ZMod p`, where the statement is proved above.
  intro h
  have h' := congrArg Fp.toZMod h
  push_toZMod at h'
  exact cube_add_four_ne_zero_zmod _ h'

/-! ### Decoded points lie on the curve -/

/-- The curve equation in the general Weierstrass form, for `z = 1` and `a_1 = a_2 = a_3 = a_4 = 0`. -/
private theorem valid_eq_zmod {x y : ZMod Fp.modulus} (h : y * y = x * x * x + 4) :
    y ^ 2 + 0 * x * y * 1 + 0 * y * 1 ^ 3 - (x ^ 3 + 0 * x ^ 2 * 1 ^ 2 + 0 * x * 1 ^ 4 + 4 * 1 ^ 6) = 0 := by
  -- Every term with a zero coefficient drops, leaving y^2 - (x^3 + 4) = 0.
  linear_combination h

/-- The partial derivative in `y`, which is `2 * y`, is nonzero at every curve point.

That alone makes the point nonsingular.
-/
private theorem dy_ne_zero_zmod {x y : ZMod Fp.modulus} (h : y * y = x * x * x + 4) :
    2 * y + 0 * x * 1 + 0 * 1 ^ 3 ≠ 0 := by
  intro hdy
  -- y^2 = x^3 + 4 is nonzero, so y is nonzero.
  have hy2 : y * y ≠ 0 := by
    rw [h]
    exact cube_add_four_ne_zero_zmod x
  have hy : y ≠ 0 := fun hy0 => hy2 (by rw [hy0, mul_zero])
  -- p is odd, so 2 is invertible.
  have h2 : (2 : ZMod Fp.modulus) ≠ 0 := by decide
  -- A product of two nonzero field elements is nonzero, contradicting 2 * y = 0.
  have hdy' : (2 : ZMod Fp.modulus) * y = 0 := by linear_combination hdy
  exact mul_ne_zero h2 hy hdy'

/-- A pair `(x, y)` with `y^2 = x^3 + 4` gives a nonsingular point with `z = 1`. -/
theorem valid_of_affine_eq {x y : Fp} (h : y * y = x * x * x + Fp.ofNat 4) :
    Valid { x, y, z := Fp.one } := by
  -- Read the equation in `ZMod p`.
  have hz : Fp.toZMod y * Fp.toZMod y = Fp.toZMod x * Fp.toZMod x * Fp.toZMod x + 4 := by
    have h' := congrArg Fp.toZMod h
    push_toZMod at h'
    exact h'
  show curve.Nonsingular (rep ⟨x, y, Fp.one⟩)
  -- Nonsingular means: the equation holds and some partial derivative is nonzero.
  rw [nonsingular_iff, equation_iff]
  -- Substitute the curve coefficients (all zero except a_6 = 4) and z = 1.
  simp only [show curve.a₁ = 0 from rfl, show curve.a₂ = 0 from rfl,
    show curve.a₃ = 0 from rfl, show curve.a₄ = 0 from rfl,
    show curve.a₆ = (4 : ZMod Fp.modulus) from rfl,
    rep_x, rep_y, rep_z, Fp.one_def, Fp.toZMod_one]
  -- The equation holds, and the y-derivative is the nonzero partial.
  exact ⟨valid_eq_zmod hz, Or.inr (Or.inl (dy_ne_zero_zmod hz))⟩

/-- Choosing `y` or `-y` does not change `y^2`. -/
private theorem sq_select {yPos : Fp} {P : Prop} [Decidable P] :
    (if (Fp.signBit yPos = true) = P then yPos else -yPos) *
      (if (Fp.signBit yPos = true) = P then yPos else -yPos) = yPos * yPos := by
  split
  -- Keeping the root leaves the square unchanged.
  · rfl
  -- Negating the root: (-y) * (-y) = y * y.
  · exact Fp.toZMod.injective (by push_toZMod; exact neg_mul_neg _ _)

-- Both matches use one matcher, named on purpose: its equations select a branch without evaluation.
set_option linter.auxLemma false in
/-- A successful decompression read the identity or a point `(x, y, 1)` from its 48 bytes. -/
theorem uncompress_ok_cases
    -- The 48 input bytes `b` and the point `q`.
    {b : Vector UInt8 48} {q : G1}
    -- Decompression of `b` returns `q`.
    (h : uncompress b = .ok q) :
    -- The compression flag of the first byte is set.
    (b[0] &&& 0x80) ≠ 0 ∧
      -- Either the bytes are the canonical infinity encoding and `q` is the identity.
      ((b[0] = 0xc0 ∧ tailAllZero (bytesOfVector b) 1 = true ∧ q = zero) ∨
        -- Or the infinity flag is clear, with a coordinate `x` and a root `yPos`.
        ((b[0] &&& 0x40) = 0 ∧ ∃ x yPos : Fp,
          -- The input without its three flag bits decodes to `x`.
          Fp.fromBytesBE (bytesOfVector (b.set 0 (b[0] &&& 0x1f))) = .ok x ∧
          -- The square root of `x^3 + 4` succeeds with `yPos`.
          Fp.sqrt (x * x * x + Fp.ofNat 4) = .ok yPos ∧
          -- The point is `(x, y, 1)`, with `y` the root `yPos` or its negation by the sign flag.
          q = { x
                y := if (Fp.signBit yPos = true) = ((b[0] &&& 0x20) ≠ 0) then yPos else -yPos
                z := Fp.one })) := by
  rw [uncompress] at h
  -- Name the first byte, its flags and the bytes of x, which `split` cannot see through.
  extract_lets head isCompressed isInfinity ySign xb at h
  -- A cleared compression flag is rejected.
  split at h
  · cases h
  rename_i hcomp
  refine ⟨fun h0 => hcomp (by simp [isCompressed, head, h0]), ?_⟩
  -- Infinity flag set: only the canonical encoding gives the identity.
  split at h
  · split at h
    · cases h
    rename_i hflags
    cases h
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hflags
    obtain ⟨⟨_, hhead⟩, htail⟩ := hflags
    refine Or.inl ⟨?_, by simpa only [Bool.not_eq_false'] using htail, rfl⟩
    exact Classical.not_not.mp (of_decide_eq_false hhead)
  rename_i hinf
  refine Or.inr ⟨?_, ?_⟩
  · exact not_ne_iff.mp hinf
  · -- Infinity flag clear: select the branch of the decoded x by rewriting.
    generalize hd : Fp.fromBytesBE (bytesOfVector xb) = d at h
    cases d with
    | error e =>
      simp (config := { zeta := false, iota := false, beta := false }) only
        [uncompress.match_1.eq_1] at h
      cases h
    | ok x =>
      simp (config := { zeta := false, iota := false, beta := false }) only
        [uncompress.match_1.eq_2] at h
      -- Name the square root of x^3 + 4, then select its branch the same way.
      extract_lets rhs at h
      generalize hs : Fp.sqrt rhs = s at h
      cases s with
      | error e =>
        simp (config := { zeta := false, iota := false, beta := false }) only
          [uncompress.match_1.eq_1] at h
        cases h
      | ok yPos =>
        simp (config := { zeta := false, iota := false, beta := false }) only
          [uncompress.match_1.eq_2] at h
        extract_lets y at h
        cases h
        refine ⟨x, yPos, ?_, ?_, ?_⟩
        · rfl
        · exact hs
        · simp only [y, ySign, head]

/-- The cases of a successful decompression, read on the bytes `b` of the input. -/
theorem uncompress_ok_cases_bytes
    -- The 48 input bytes `v` and their byte array `b`.
    {v : Vector UInt8 48} {b : ByteArray}
    -- The byte array `b` holds the bytes of `v`.
    (hv : bytesOfVector v = b)
    -- Decompression of `v` returns the point `q`.
    {q : G1} (h : uncompress v = .ok q) :
    -- The compression flag of the first byte is set.
    (b.get! 0 &&& 0x80) ≠ 0 ∧
      -- Either the bytes are the canonical infinity encoding and `q` is the identity.
      ((b.get! 0 = 0xc0 ∧ tailAllZero b 1 = true ∧ q = zero) ∨
        -- Or the infinity flag is clear, with a coordinate `x` and a root `yPos`.
        ((b.get! 0 &&& 0x40) = 0 ∧ ∃ x yPos : Fp,
          -- The input without its three flag bits decodes to `x`.
          Fp.fromBytesBE (b.set! 0 (b.get! 0 &&& 0x1f)) = .ok x ∧
          -- The square root of `x^3 + 4` succeeds with `yPos`.
          Fp.sqrt (x * x * x + Fp.ofNat 4) = .ok yPos ∧
          -- The point is `(x, y, 1)`, with `y` the root `yPos` or its negation by the sign flag.
          q = { x
                y := if (Fp.signBit yPos = true) = ((b.get! 0 &&& 0x20) ≠ 0) then yPos else -yPos
                z := Fp.one })) := by
  subst hv
  simpa only [getElem_eq_get!_bytesOfVector, bytesOfVector_set] using uncompress_ok_cases h

/-- Any point returned by decompression is a nonsingular curve point.

Decompression does not check subgroup membership, so neither does this statement.
-/
theorem uncompress_valid {b : Vector UInt8 48} {q : G1}
    (h : G1.uncompress b = .ok q) : Valid q := by
  obtain ⟨-, ⟨-, -, rfl⟩ | ⟨-, x, yPos, -, hsqrt, rfl⟩⟩ := uncompress_ok_cases h
  -- The identity is valid.
  · exact valid_zero
  -- Either sign squares to yPos^2, and the square root guarantees yPos^2 = x^3 + 4.
  · apply valid_of_affine_eq
    rw [sq_select]
    exact Fp.sqrt_ok hsqrt

/-- A point that decompression returns is the point at infinity, or `(x, y, 1)`.

Here `x` decodes from the input without its three flag bits, and `y^2 = x^3 + 4`. -/
theorem uncompress_eq_zero_or {b : Vector UInt8 48} {q : G1} (h : G1.uncompress b = .ok q) :
    q = zero ∨ ∃ x y : Fp, Fp.fromBytesBE (bytesOfVector (b.set 0 (b[0] &&& 0x1f))) = .ok x ∧
      y * y = x * x * x + Fp.ofNat 4 ∧ q = { x, y, z := Fp.one } := by
  obtain ⟨-, ⟨-, -, rfl⟩ | ⟨-, x, yPos, hx, hsqrt, rfl⟩⟩ := uncompress_ok_cases h
  · exact Or.inl rfl
  · refine Or.inr ⟨x, _, hx, ?_, rfl⟩
    rw [sq_select]
    exact Fp.sqrt_ok hsqrt

/-- A point that decompression returns, read on the bytes `b` of the input. -/
theorem uncompress_eq_zero_or_bytes {v : Vector UInt8 48} {b : ByteArray} (hv : bytesOfVector v = b)
    {q : G1} (h : G1.uncompress v = .ok q) :
    q = zero ∨ ∃ x y : Fp, Fp.fromBytesBE (b.set! 0 (b.get! 0 &&& 0x1f)) = .ok x ∧
      y * y = x * x * x + Fp.ofNat 4 ∧ q = { x, y, z := Fp.one } := by
  subst hv
  simpa only [getElem_eq_get!_bytesOfVector, bytesOfVector_set] using uncompress_eq_zero_or h

/-! ### Re-encoding the header byte -/

/-- The sign bit of the chosen root is exactly the requested sign.

Decompression keeps the computed root when its sign already matches, and negates it otherwise.
Negating a nonzero element flips its sign bit, so the result always carries the requested sign.
-/
private theorem signBit_select {yPos : Fp} (hypos : yPos ≠ 0)
    {P : Prop} [Decidable P] :
    Fp.signBit (if (Fp.signBit yPos = true) = P then yPos else -yPos)
      = decide P := by
  -- Four cases: the requested sign, times the sign of the computed root.
  by_cases hP : P <;> by_cases hs : Fp.signBit yPos = true
  -- Signs agree: keep the root.
  · rw [ite_eq_left (by simp [hP, hs]), hs, decide_eq_true hP]
  -- Signs differ: negate the root, which flips its sign bit.
  · rw [ite_eq_right (by simp [hP, hs]), signBit_neg hypos,
      Bool.eq_false_iff.mpr hs, Bool.not_false, decide_eq_true hP]
  · rw [ite_eq_right (by simp [hP, hs]), signBit_neg hypos, hs,
      Bool.not_true, decide_eq_false hP]
  -- Signs agree: keep the root.
  · rw [ite_eq_left (by simp [hP, hs]), Bool.eq_false_iff.mpr hs, decide_eq_false hP]

/-- The affine coordinates of a point with `z = 1` are its `x` and `y`. -/
theorem toAffine_of_z_one (x y : Fp) :
    ({ x, y, z := Fp.one } : G1).toAffine = (x, y) :=
  Law.toAffine_mk_one Fp.embedding x y

/-! ### The infinity encoding -/

/-- The tail scan in decompression succeeds only if bytes `1` to the end are all zero. -/
theorem _root_.EthLib.Cryptography.Bls.tailAllZero_ok (b : ByteArray)
    (h : tailAllZero b 1 = true) :
    ∀ i, 1 ≤ i → i < b.size → b.get! i = 0 := by
  intro i hi1 hi2
  rw [tailAllZero, Nat.all_eq_finRange_all, List.all_eq_true] at h
  -- Byte `i` is the tail byte at offset `i - 1`.
  have hzero := h ⟨i - 1, by omega⟩ (List.mem_finRange _)
  have hi : 1 + (i - 1) = i := by omega
  simp only [hi, beq_iff_eq] at hzero
  -- The checked read returns the same byte, since `i` is in bounds.
  simp only [ByteArray.size] at hi2
  simp only [ByteArray.get!, getElem!_pos b.data i hi2]
  exact hzero

/-- Every byte of the infinity encoding after the first is zero. -/
private theorem infinityBytes_getElem_pos (i : Fin 48) (hi : 1 ≤ i.val) :
    infinityBytes[i.val] = 0 := by
  -- Check all 48 positions in the kernel.
  revert hi i; decide

/-- A point with `y = 0` would put a root of `x^3 + 4` on the curve. -/
private theorem zero_eq_of_sq_eq {x y : Fp} (hy0 : y = 0)
    (hsq : y * y = x * x * x + Fp.ofNat 4) : x * x * x + Fp.ofNat 4 = 0 := by
  -- Substitute y = 0 into y^2 = x^3 + 4.
  rw [← hsq, hy0]
  exact Fp.toZMod.injective (by rw [Fp.toZMod_mul, Fp.toZMod_zero, mul_zero])

/-! ### The converse theorems -/

/-- **Canonical decompression round-trip.**
Compressing any point that decompression returned gives back the exact 48 input bytes.

# Algorithm

Accepted inputs fall into two shapes, and each is rebuilt byte for byte.

```text
    infinity:   [ 0xc0 | 47 zero bytes ]          checked byte by byte on input
    finite:     [ 1 0 s x_top | 47 bytes of x ]   x canonical, s the sign of y
```

- Infinity: decompression accepts only the encoding that compression writes.
- Finite: the 48 bytes of `x` are its unique encoding, and the header byte is rebuilt from its sign bit.
-/
theorem compress_uncompress {b : Vector UInt8 48} {q : G1}
    (h : G1.uncompress b = .ok q) : G1.compress q = b := by
  obtain ⟨hc, ⟨hhead0, htail, rfl⟩ | ⟨hi, x, yPos, hx, hsqrt, rfl⟩⟩ := uncompress_ok_cases h
  -- Phase 1: the identity, accepted only from the canonical infinity encoding.
  · -- Compressing the identity writes the fixed infinity encoding.
    rw [compress_inf rfl]
    have htail0 := tailAllZero_ok (bytesOfVector b) htail
    -- Compare with the infinity encoding byte by byte.
    apply Vector.ext
    intro i hi48
    by_cases hi0 : i = 0
    -- Byte 0 is 0xc0 on both sides.
    · subst hi0
      rw [hhead0]
      exact infinityBytes_head
    -- Bytes 1 to 47 are zero on both sides.
    · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
      rw [infinityBytes_getElem_pos ⟨i, hi48⟩ hi1, getElem_eq_get!_bytesOfVector b i hi48,
        htail0 i hi1 (by rw [size_bytesOfVector]; exact hi48)]
  -- Phase 2: a finite point, decoded from the masked input.
  · -- Work on the bytes of the input, where reads and writes need no bounds.
    apply bytesOfVector_injective
    have hb0 : b[0] = (bytesOfVector b).get! 0 := getElem_eq_get!_bytesOfVector b 0 (by decide)
    rw [bytesOfVector_set, hb0] at hx
    rw [hb0] at hc hi ⊢
    set B := bytesOfVector b with hB
    -- Name the root that decompression selected from the sign flag.
    set y : Fp :=
      if (Fp.signBit yPos = true) = ((B.get! 0 &&& 0x20) ≠ 0) then yPos else -yPos
    -- The decoded point has z = 1, so it is finite and already affine.
    have hqinf : ¬ (⟨x, y, Fp.one⟩ : G1).isInfinity = true := by
      change ¬ Fp.one.isZero = true
      rw [Fp.one_isZero]
      decide
    have hpa : (⟨x, y, Fp.one⟩ : G1).toAffine = (x, y) := toAffine_of_z_one x y
    rw [compress_noninf hqinf hpa]
    dsimp only
    -- x was decoded from the masked input, so its encoding is that masked input.
    have hxbytes : Fp.toBytesBE x = B.set! 0 (B.get! 0 &&& 0x1f) :=
      Fp.toBytesBE_fromBytesBE hx
    -- The computed root is nonzero, because x^3 + 4 has no root.
    have hypos : yPos ≠ 0 := by
      intro hy0
      exact cube_add_four_ne_zero x (zero_eq_of_sq_eq hy0 (Fp.sqrt_ok hsqrt))
    -- So the selected root carries exactly the sign stored in the input.
    have hsign : Fp.signBit y = decide ((B.get! 0 &&& 0x20) ≠ 0) :=
      signBit_select hypos
    have h0lt : 0 < B.size := by rw [hB, size_bytesOfVector]; decide
    -- Setting the compression flag on the masked input gives:
    --
    --     header byte (head &&& 0x1f) ||| 0x80, then 47 bytes of b
    have hbase :
        (Fp.toBytesBE x).set! 0 ((Fp.toBytesBE x).get! 0 ||| 0x80) =
          B.set! 0 ((B.get! 0 &&& 0x1f) ||| 0x80) := by
      rw [hxbytes, byteArray_get!_set!_self B _ h0lt, byteArray_set!_set!]
    by_cases hs : (B.get! 0 &&& 0x20) ≠ 0
    -- Sign flag set: compression also sets 0x20, which rebuilds the header byte.
    · have hsy : Fp.signBit y = true := by rw [hsign, decide_eq_true hs]
      have hrec := highBits_or_flags_eq_self (B.get! 0) hc hi
      rw [ite_eq_left hs] at hrec
      rw [ite_eq_left hsy, hbase, byteArray_get!_set!_self B _ h0lt,
        byteArray_set!_set!, hrec, byteArray_set!_get!_self B h0lt]
    -- Sign flag clear: compression leaves 0x20 clear, which is the header byte.
    · have hsy : ¬ Fp.signBit y = true := by rw [hsign, decide_eq_false hs]; decide
      have hrec := highBits_or_flags_eq_self (B.get! 0) hc hi
      rw [ite_eq_right hs] at hrec
      rw [ite_eq_right hsy, hbase, hrec, byteArray_set!_get!_self B h0lt]

/-- **Non-malleability.** Two byte strings that decompress to the same point are equal.

A BLS public key or signature therefore has one byte representation.
So it can serve as an identifier, for example as a map key or a hash input.
-/
theorem uncompress_injective {b₁ b₂ : Vector UInt8 48} {q : G1}
    (h₁ : G1.uncompress b₁ = .ok q) (h₂ : G1.uncompress b₂ = .ok q) : b₁ = b₂ := by
  -- Both inputs are the compression of the same point.
  rw [← compress_uncompress h₁, compress_uncompress h₂]

/-- Two valid points with the same group element have the same compressed form. -/
theorem compress_congr {P P' : G1} (hP : G1.Valid P) (hP' : G1.Valid P')
    (h : G1.toPoint P = G1.toPoint P') : G1.compress P = G1.compress P' := by
  obtain ⟨hi, ha⟩ := toAffine_congr hP hP' h
  unfold compress
  rw [hi, ha]

end EthLib.Cryptography.Bls.G1
