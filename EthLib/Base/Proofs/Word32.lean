module

public import EthLib.Base.Word32

/-!
# Proofs: `Word32`

Reading four bytes as a little-endian word, and writing the word back, undo each other.

The value of a word read from four bytes, and of a rolled word, is given as a natural number.
-/

@[expose] public section

namespace EthLib.Base

/-- The four bytes of a word, least significant first, read back as that word. -/
theorem uint32OfBytes_uint32Byte (w : UInt32) :
    uint32OfBytes (uint32Byte w 0) (uint32Byte w 1) (uint32Byte w 2)
      (uint32Byte w 3) = w := by
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [uint32Byte, uint32OfBytes, UInt32.toBitVec_toUInt8, UInt8.toBitVec_toUInt32,
    UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt32.toBitVec_shiftRight,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_or]
  simp +arith [hk]
  -- Bit `k` comes from byte `k / 8`, so split on the byte that holds it.
  have he := BitVec.getLsbD_eq_getElem (x := w.toBitVec) hk
  by_cases h7 : k ≤ 7
  · simp [h7, show k ≤ 15 by omega, show k ≤ 23 by omega]
  by_cases h15 : k ≤ 15
  · simp [h7, h15, show k ≤ 23 by omega, show k - 8 + 8 = k by omega, he]
  by_cases h23 : k ≤ 23
  · simp [h7, h15, h23, show k - 16 + 16 = k by omega, he]
  · simp [h7, h15, h23, show k ≤ 31 by omega, show k - 24 + 24 = k by omega, he]

/-- Each byte of a word read from four bytes is the byte at its place. -/
theorem uint32Byte_uint32OfBytes (b0 b1 b2 b3 : UInt8) :
    uint32Byte (uint32OfBytes b0 b1 b2 b3) 0 = b0 ∧
      uint32Byte (uint32OfBytes b0 b1 b2 b3) 1 = b1 ∧
      uint32Byte (uint32OfBytes b0 b1 b2 b3) 2 = b2 ∧
      uint32Byte (uint32OfBytes b0 b1 b2 b3) 3 = b3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp +arith [uint32Byte, uint32OfBytes, show k ≤ 7 by omega, show k ≤ 15 by omega,
      show k ≤ 23 by omega, show k ≤ 31 by omega]

/-- An OR with a multiple of `2 ^ k` adds it, when the other number is below `2 ^ k`. -/
private theorem or_mul_two_pow {a : Nat} (b k : Nat) (h : a < 2 ^ k) :
    a ||| b * 2 ^ k = a + b * 2 ^ k := by
  rw [Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt h]
  omega

/-- Four bytes `b0, b1, b2, b3`, least significant first, read as a word.

Its value is `b0 + 256 b1 + 256^2 b2 + 256^3 b3`. -/
theorem toNat_uint32OfBytes (b0 b1 b2 b3 : UInt8) :
    (uint32OfBytes b0 b1 b2 b3).toNat =
      b0.toNat + 256 * b1.toNat + 256 ^ 2 * b2.toNat + 256 ^ 3 * b3.toNat := by
  have h0 := b0.toNat_lt
  have h1 := b1.toNat_lt
  have h2 := b2.toNat_lt
  have h3 := b3.toNat_lt
  simp only [uint32OfBytes, UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32,
    Nat.shiftLeft_eq, show UInt32.toNat 8 % 32 = 8 from rfl,
    show UInt32.toNat 16 % 32 = 16 from rfl, show UInt32.toNat 24 % 32 = 24 from rfl]
  -- The four bytes fill disjoint bits, so each OR is a sum.
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    or_mul_two_pow (a := b0.toNat) _ 8 (by omega),
    or_mul_two_pow (a := b0.toNat + b1.toNat * 2 ^ 8) _ 16 (by omega),
    or_mul_two_pow (a := b0.toNat + b1.toNat * 2 ^ 8 + b2.toNat * 2 ^ 16) _ 24 (by omega)]
  omega

/-- A word rolled left by `s` below 32: its low `32 - s` bits move up, its top `s` bits down. -/
theorem toNat_rotl32 (x s : UInt32) (h32 : s.toNat < 32) :
    (rotl32 x s).toNat = x.toNat * 2 ^ s.toNat % 2 ^ 32 + x.toNat / 2 ^ (32 - s.toNat) := by
  have hx := x.toNat_lt
  -- A roll by 0 shifts by 0 both ways, since `32 - 0` wraps to 0.
  by_cases h0 : s.toNat = 0
  · have : s = 0 := UInt32.toNat_inj.mp (by simpa using h0)
    subst this
    simp [rotl32]
    omega
  have hs : (32 - s).toNat = 32 - s.toNat := by
    rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by simp; omega))]
    rfl
  simp only [rotl32, UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt32.toNat_shiftRight, hs]
  rw [Nat.mod_eq_of_lt (a := s.toNat) (by omega), Nat.mod_eq_of_lt (a := 32 - s.toNat) (by omega),
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have two : (2 : Nat) ^ 32 = 2 ^ s.toNat * 2 ^ (32 - s.toNat) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  -- The shifted word keeps its low `32 - s` bits, above the `s` bits that come back.
  have low : x.toNat * 2 ^ s.toNat % 2 ^ 32 = 2 ^ s.toNat * (x.toNat % 2 ^ (32 - s.toNat)) := by
    rw [two, Nat.mul_comm x.toNat, Nat.mul_mod_mul_left]
  have high : x.toNat / 2 ^ (32 - s.toNat) < 2 ^ s.toNat := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← two]
    exact hx
  rw [low, Nat.two_pow_add_eq_or_of_lt high]

end EthLib.Base
