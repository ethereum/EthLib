module

public import EthLib.Cryptography.Proofs.Hash.Blake2b.Model

/-! # Whole-message BLAKE2b refinement -/

@[expose] public section

namespace EthLib.Cryptography.Hash.Blake2b

/-- A message byte in range is read unchanged. -/
theorem paddedByte_of_lt (msg : ByteArray) (i : Nat) (h : i < msg.size) :
    paddedByte msg i = msg[i] := by
  simp [paddedByte, h]

/-- Positions past the message are zero. -/
theorem paddedByte_of_size_le (msg : ByteArray) (i : Nat) (h : msg.size ≤ i) :
    paddedByte msg i = 0 := by
  simp [paddedByte, Nat.not_lt_of_ge h]

/-- A natural byte count is the sum of its low word and the shifted high part. -/
theorem counter_decomposition (n : Nat) :
    n % 2^64 + (n / 2^64) * 2^64 = n := by
  simpa [Nat.mul_comm] using Nat.mod_add_div n (2^64)

/-- The two counter words represent the count modulo 2^128. -/
theorem counter (n : Nat) :
    ((n / 2^64).toUInt64.toBitVec ++ n.toUInt64.toBitVec) = BitVec.ofNat 128 n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt64.toBitVec_ofNat']
  rw [BitVec.getLsbD_append]
  by_cases h : i < 64
  · simp only [h, ↓reduceIte]
    simp only [BitVec.getLsbD_ofNat, h, hi, decide_true, Bool.true_and]
  · simp only [h, ↓reduceIte]
    have hx : i - 64 < 64 := by omega
    simp only [BitVec.getLsbD_ofNat, hx, hi, decide_true, Bool.true_and,
      Nat.testBit_div_two_pow, show i - 64 + 64 = i by omega]

/-- The high part of a standard-domain byte count fits in one word. -/
theorem counter_high_lt (n : Nat) (h : n < 2^128) : n / 2^64 < 2^64 := by
  omega

/-- The parameter block records the digest length at offset zero. -/
theorem parameterByte_zero (outBytes : Nat) (personal : Vector UInt8 16) :
    Spec.parameterByte outBytes personal 0 = UInt8.ofNat outBytes := by
  simp [Spec.parameterByte]

/-- Sequential mode sets both fanout and depth to one. -/
theorem parameterByte_sequential (outBytes : Nat) (personal : Vector UInt8 16) :
    Spec.parameterByte outBytes personal 2 = 1 ∧ Spec.parameterByte outBytes personal 3 = 1 := by
  simp [Spec.parameterByte]

/-- The parameter block contains every personalization byte at its original offset. -/
theorem parameterByte_personal (outBytes : Nat) (personal : Vector UInt8 16) (i : Fin 16) :
    Spec.parameterByte outBytes personal (48 + i.val) = personal[i] := by
  simp [Spec.parameterByte, show 48 + i.val ≠ 2 by omega,
    show 48 + i.val ≠ 3 by omega, show 48 + i.val < 64 by omega]

/-- Message bytes are preserved before padding. -/
theorem specByte_of_lt (msg : ByteArray) (i : Nat) (h : i < msg.size) :
    Spec.byte msg i = msg[i] := by
  simp [Spec.byte, h]

/-- Only positions beyond the message are zero-padded. -/
theorem specByte_of_size_le (msg : ByteArray) (i : Nat) (h : msg.size ≤ i) :
    Spec.byte msg i = 0 := by
  simp [Spec.byte, Nat.not_lt_of_ge h]

/-- A serialized byte is the corresponding eight-bit slice of its state word. -/
theorem serialize_byte (n : Nat) (hn : n ≤ 64) (h : Vector Spec.Word 8) (i : Nat) (hi : i < n) :
    (Spec.serialize n hn h)[i] =
      UInt8.ofBitVec (BitVec.extractLsb' (8 * (i % 8)) 8 (h[i / 8]'(by omega))) := by
  apply UInt8.toNat_inj.mp
  simp [Spec.serialize, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

/-- A whole number of blocks uses its last block for finalization. -/
theorem blockCount_exact_multiple (n : Nat) : Spec.blockCount (128 * n) = max 1 n := by
  simp [Spec.blockCount]
  omega

/-- Decoding a word preserves its eight bytes in little-endian order. -/
theorem word_byte (get : Nat → UInt8) (offset : Nat) (i : Fin 8) :
    (Spec.word get offset).extractLsb' (8 * i.val) 8 = (get (offset + i.val)).toBitVec := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hc : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨
      i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 := by omega
  have hjc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hjc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hc with h | h | h | h | h | h | h | h <;>
    simp [Spec.word, List.range, List.range.loop, List.foldl, h, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, ← UInt8.toNat_toBitVec]

/-- Little-endian decoding agrees with the bit-vector model. -/
theorem wordLE_toBitVec (get : Nat → UInt8) (offset : Nat) :
    (wordLE get offset).toBitVec = Spec.word get offset := by
  simp [wordLE, Spec.word, List.range, List.range.loop, List.foldl, UInt64.toBitVec_or,
    UInt64.toBitVec_shiftLeft, UInt64.toBitVec_ofNat', ← UInt8.toNat_toBitVec, BitVec.ofNat_toNat]

/-- Every decoded message word agrees with the model. -/
theorem blockWords_toBitVec (msg : ByteArray) (offset : Nat) :
    (blockWords msg offset).map UInt64.toBitVec = Spec.block msg offset := by
  have hb : paddedByte msg = Spec.byte msg := rfl
  ext i hi
  simp [blockWords, Spec.block, wordLE_toBitVec, hb]

/-- The parameterized initial state agrees word for word with the model. -/
theorem initialState_toBitVec (outBytes : Nat) (personal : Vector UInt8 16)
    (hout : outBytes < 256) :
    (initialState outBytes personal).map UInt64.toBitVec = Spec.initialState outBytes personal := by
  have hall : ∀ n : Fin 256,
      (16842752#64 + BitVec.ofNat 64 n.val) =
        (BitVec.ofNat 64 n.val ||| 65536#64 ||| 16777216#64) := by decide +kernel
  have hword := hall ⟨outBytes, hout⟩
  apply Vector.ext
  intro i hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [initialState, Spec.initialState, Vector.map_set, UInt64.toBitVec_xor,
      UInt64.toBitVec_ofNat', wordLE_toBitVec, Spec.word, Spec.parameterByte,
      List.range, List.range.loop, List.foldl, Nat.mod_eq_of_lt hout, hword]

/-- Serialization of the same words produces the same bytes. -/
theorem serialize_toBitVec (n : Nat) (hn : n ≤ 64) (h : Vector UInt64 8) :
    serialize n hn h = Spec.serialize n hn (h.map UInt64.toBitVec) := by
  ext i hi
  simp [serialize, Spec.serialize]

/-- The nonfinal block count leaves the last full block for finalization. -/
theorem blockCount_sub_one (n : Nat) :
    Spec.blockCount n - 1 = (n - 1) / 128 := by
  simp only [Spec.blockCount]
  omega

/-- Tail iteration agrees with the model's prefix sequence. -/
theorem compressPrefixFrom_toBitVec (msg : ByteArray) (initial : Vector Spec.Word 8)
    (start count : Nat) (h : Vector UInt64 8)
    (hh : h.map UInt64.toBitVec = Spec.prefixState msg initial start) :
    (compressPrefixFrom msg start count h).map UInt64.toBitVec =
      Spec.prefixState msg initial (start + count) := by
  induction count generalizing start h with
  | zero => simpa [compressPrefixFrom] using hh
  | succ count ih =>
    simp only [compressPrefixFrom]
    rw [ih (start + 1) _ (by
      rw [compress_toBitVec, hh, Spec.prefixState, blockWords_toBitVec, counter])]
    congr 1 <;> omega

/-- The final executable state agrees with the model state. -/
theorem finalState_toBitVec (outBytes : Nat) (personal : Vector UInt8 16) (msg : ByteArray)
    (hout : outBytes < 256) :
    (finalState outBytes personal msg).map UInt64.toBitVec =
      Spec.digestState outBytes personal msg := by
  simp only [finalState, Spec.digestState, compress_toBitVec, compressPrefix,
    blockWords_toBitVec, blockCount_sub_one]
  rw [compressPrefixFrom_toBitVec msg (Spec.initialState outBytes personal) 0 _ _
    (by simpa [Spec.prefixState] using initialState_toBitVec outBytes personal hout)]
  simp only [Nat.zero_add]
  rw [← counter msg.size]

/-- The 32-byte executable digest is the model digest. -/
theorem hash256_eq_spec (personal : Vector UInt8 16) (msg : ByteArray) :
    hash256 personal msg = Spec.hash256 personal msg := by
  simp only [hash256, Spec.hash256, serialize_toBitVec,
    finalState_toBitVec 32 personal msg (by decide)]

/-- The 64-byte executable digest is the model digest. -/
theorem hash512_eq_spec (personal : Vector UInt8 16) (msg : ByteArray) :
    hash512 personal msg = Spec.hash512 personal msg := by
  simp only [hash512, Spec.hash512, serialize_toBitVec,
    finalState_toBitVec 64 personal msg (by decide)]

end EthLib.Cryptography.Hash.Blake2b
