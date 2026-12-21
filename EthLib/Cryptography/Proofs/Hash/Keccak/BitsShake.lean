module

public import EthLib.Cryptography.Proofs.Hash.Keccak.BitsSponge
public import EthLib.Cryptography.Proofs.Hash.Keccak.ShakeSponge
import Mathlib.Tactic.IntervalCases

/-!
# Proofs: SHAKE256 on bytes and on bits

SHAKE256 equals its bit model on every message, for every output length in bytes.

The source is [FIPS 202][fips202]: §6.2 for SHAKE256, §4 for the sponge and §5.1 for pad10*1.

[fips202]: https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.202.pdf
-/

@[expose] public section

namespace EthLib.Cryptography.Models.KeccakBits

open EthLib.Cryptography.Hash

/-! ## The suffix and the padding -/

/-- The first padding byte sets bits 0 to 4 with `0x1F`, and the last sets bit 7 with `0x80`. -/
private theorem shakeMaskBits : ∀ (first last : Bool) (i : Fin 8),
    (((if first then 0x1F else 0 : UInt8) ||| (if last then 0x80 else 0)).toNat.testBit i.val) =
      ((first && decide (i.val < 5)) || (last && decide (i.val = 7))) := by
  decide +kernel

/-- A SHAKE256 padding byte sets bits 0 to 4 when it is the first, and bit 7 when it is the last. -/
private theorem paddingByteShake_testBit (rate len pos bit : Nat) (h : bit < 8) :
    (Keccak.paddingByteShake rate len pos).toNat.testBit bit =
      (decide (pos = 0 ∧ bit < 5) || decide (pos + 1 = rate - len % rate ∧ bit = 7)) := by
  have hb := shakeMaskBits (decide (pos = 0)) (decide (pos + 1 = rate - len % rate)) ⟨bit, h⟩
  simpa [Keccak.paddingByteShake, Bool.and_eq_true] using hb

/-- The SHAKE256 padding at `rate` bytes spells the suffix `1111`, then pad10*1 at `8 * rate` bits.

The rate must be positive. -/
theorem paddingShakeBits_eq {rate : Nat} (hr : 0 < rate) (len : Nat) :
    messageBits (Keccak.paddingShake rate len) =
      [true, true, true, true] ++ padding (8 * rate) (8 * len + 4) := by
  have hrem : len % rate < rate := Nat.mod_lt len hr
  -- The suffix and pad10*1 fill the `rate - len % rate` bytes after the message.
  have hmod : (8 * len + 4 + 2) % (8 * rate) = 8 * (len % rate) + 6 := by
    have hd := Nat.div_add_mod len rate
    have hmul : 8 * (rate * (len / rate)) = (8 * rate) * (len / rate) :=
      (Nat.mul_assoc 8 rate (len / rate)).symm
    have heq : 8 * len + 4 + 2 = (8 * (len % rate) + 6) + (8 * rate) * (len / rate) := by omega
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have plen : (padding (8 * rate) (8 * len + 4)).length = 8 * (rate - len % rate) - 4 := by
    rw [padding_length, hmod]
    have hsub : (8 * rate - (8 * (len % rate) + 6)) % (8 * rate) =
        8 * rate - (8 * (len % rate) + 6) := Nat.mod_eq_of_lt (by omega)
    rw [hsub]
    omega
  have hl : (messageBits (Keccak.paddingShake rate len)).length =
      ([true, true, true, true] ++ padding (8 * rate) (8 * len + 4)).length := by
    rw [messageBits_length, Keccak.size_paddingShake, List.length_append, plen]
    simp only [List.length_cons, List.length_nil]
    omega
  apply List.ext_getElem hl
  intro i hi hj
  have hb : i < 8 * (Keccak.paddingShake rate len).size := by simpa [messageBits_length] using hi
  have bitBound : i % 8 < 8 := Nat.mod_lt _ (by decide)
  have iByte : i / 8 < rate - len % rate := by
    rw [Keccak.size_paddingShake] at hb
    omega
  have byteEq : (Keccak.paddingShake rate len).data[i / 8]'(by
      simp only [Keccak.paddingShake, Array.size_ofFn]
      exact iByte) = Keccak.paddingByteShake rate len (i / 8) := by
    simp [Keccak.paddingShake]
  rw [messageBits_get _ i hb, byteEq, paddingByteShake_testBit _ _ _ _ bitBound,
    List.getElem_append]
  have four : [true, true, true, true].length = 4 := rfl
  by_cases h4 : i < 4
  -- Bits 0 to 3 are the suffix `1111`.
  · rw [dite_eq_left (four ▸ h4)]
    have e1 : i / 8 = 0 := by omega
    have e2 : i % 8 < 5 := by omega
    simp only [e1, e2, and_self, decide_true, Bool.true_or]
    interval_cases i <;> rfl
  -- From bit 4 on, pad10*1 sets its first bit and the last bit of the last byte.
  · rw [dite_eq_right (four ▸ h4), padding_get, four, plen]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    constructor <;> intro h <;> omega

/-- The bits of a message with its SHAKE256 padding are the message bits, `1111`, then pad10*1.

The rate must be positive. -/
theorem padShakeBits_eq {rate : Nat} (hr : 0 < rate) (msg : ByteArray) :
    messageBits (Keccak.padShake rate msg) =
      messageBits msg ++ [true, true, true, true] ++ padding (8 * rate) (8 * msg.size + 4) := by
  rw [Keccak.padShake, messageBits_append, paddingShakeBits_eq hr, List.append_assoc]

/-! ## SHAKE256 -/

/-- Permuting the bits of a lane state `k` times gives the bits of the state permuted `k` times. -/
private theorem foldl_permutation_ofLanes (S : Keccak.State) (k : Nat) :
    (List.range k).foldl (fun S _ => permutation S) (ofLanes S) =
      ofLanes ((List.range k).foldl (fun S _ => Keccak.keccakF S) S) :=
  List.foldl_hom ofLanes fun S _ => (permutation_ofLanes S).symm

/-- Byte `i` of the bit model of SHAKE256 is byte `i % 136` of a state of the lane sponge.

That state is the absorbed one after `i / 136` more permutations. -/
theorem shake256_getElem (msg : ByteArray) {n : Nat} (i : Nat) (h : i < n) :
    (shake256 msg n)[i] =
      ((List.range (i / 136)).foldl (fun S _ => Keccak.keccakF S)
        (Id.run (Keccak.Internal.spongeAbsorb (fun S => pure (Keccak.keccakF S)) Keccak.RATE_256
          0x1F msg.size (Keccak.Internal.laneAt msg)))).byte (i % 136) := by
  -- The model pads the message bits and the suffix to the bits of the padded bytes.
  have hP : messageBits msg ++ [true, true, true, true] ++
      padding 1088 (messageBits msg ++ [true, true, true, true]).length =
      messageBits (Keccak.padShake Keccak.RATE_256 msg) := by
    rw [padShakeBits_eq (by decide), List.length_append, messageBits_length]
    rfl
  -- Both sponges absorb the same number of blocks.
  have count : (messageBits (Keccak.padShake Keccak.RATE_256 msg)).length / 1088 =
      Keccak.blockCount Keccak.RATE_256 msg.size := by
    rw [messageBits_length, Keccak.size_padShake (by decide), Keccak.RATE_256]
    omega
  -- Block `j` of the bits is the bits of block `j` of the padded bytes.
  have block : ∀ j, blockBits Keccak.RATE_256 (Keccak.padShake Keccak.RATE_256 msg)
      (0 + Keccak.RATE_256 * j) = Vector.ofFn (fun k : Fin (8 * Keccak.RATE_256) =>
        (messageBits (Keccak.padShake Keccak.RATE_256 msg)).getD (1088 * j + k) false) := by
    intro j
    apply Vector.ext
    intro k hk
    simp only [blockBits, Vector.getElem_ofFn, messageBits_getD]
    have hk' : k < 1088 := hk
    have e1 : (1088 * j + k) / 8 = 0 + Keccak.RATE_256 * j + k / 8 := by
      simp only [Keccak.RATE_256]
      omega
    have e2 : (1088 * j + k) % 8 = k % 8 := by omega
    rw [e1, e2]
  -- The lane sponge absorbs the blocks of the padded bytes, one permutation each.
  have absorbed := Keccak.shakeSpongeAbsorb_eq (m := Id) (fun S => pure (Keccak.keccakF S)) msg
  rw [← outputByte_eq_byte _ (by omega), ← foldl_permutation_ofLanes, absorbed,
    absorbBlocks_ofLanes Keccak.lanes_rate, ofLanes_zero]
  simp only [block]
  simp only [shake256, Vector.getElem_ofFn]
  rw [hP, count]
  rfl

/-- SHAKE256 equals the bit model for every message and every output length in bytes. -/
theorem shake256_eq_model (msg : ByteArray) (n : Nat) :
    Keccak.shake256 msg n = ⟨(shake256 msg n).toArray⟩ := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [Keccak.shake256, Keccak.toList_data_squeezeBytes _ (by decide)]
  simp only [show (ByteArray.emptyWithCapacity n).data.toList = [] from rfl, List.nil_append]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  have hi : i < n := by simpa using h1
  rw [List.getElem_ofFn]
  exact (shake256_getElem msg i hi).symm

end EthLib.Cryptography.Models.KeccakBits
