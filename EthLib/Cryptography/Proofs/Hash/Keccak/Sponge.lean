module

public import EthLib.Cryptography.Proofs.Hash.Keccak.Indifferentiability
public import EthLib.Cryptography.Proofs.Sponge.Indifferentiability
import EthLib.Base.Proofs.BitVec
import EthLib.Base.Proofs.List

/-!
# Proofs: Keccak-256 is indifferentiable from a random oracle

Keccak-256 is KECCAK[512] of [FIPS 202][fips202] §5.2, with a 256-bit output.

It is the sponge of [Bertoni, Daemen, Peeters, Van Assche, Eurocrypt 2008][sponge], §3.1.

Its rate of 1088 bits splits into the 256 bits of the digest and 832 more; its capacity has 512.

So the indifferentiability of the sponge, with that split, carries over to Keccak-256.

[sponge]: https://keccak.team/files/SpongeIndifferentiability.pdf
[fips202]: https://doi.org/10.6028/NIST.FIPS.202
-/

@[expose] public section

namespace EthLib.Cryptography.Hash.Keccak

open OracleComp OracleSpec ENNReal EthLib.Cryptography.LazyPermutation
  EthLib.Cryptography.Indifferentiability EthLib.Cryptography.Sponge

/-! ## Lanes as bits -/

/-- The sponge state of Keccak-256: 256 bits of digest, 832 more bits of rate, 512 of capacity. -/
abbrev SpongeState256 := SpongeState (BitVec 256) (BitVec 832) (BitVec 512)

/-- Four lanes as 256 bits: bit `64i + z` is bit `z` of lane `i`. -/
def lanesBits4 (a0 a1 a2 a3 : UInt64) : BitVec 256 :=
  a3.toBitVec ++ a2.toBitVec ++ a1.toBitVec ++ a0.toBitVec

/-- Eight lanes as 512 bits: bit `64i + z` is bit `z` of lane `i`. -/
def lanesBits8 (a0 a1 a2 a3 a4 a5 a6 a7 : UInt64) : BitVec 512 :=
  lanesBits4 a4 a5 a6 a7 ++ lanesBits4 a0 a1 a2 a3

/-- Thirteen lanes as 832 bits: bit `64i + z` is bit `z` of lane `i`. -/
def lanesBits13 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : UInt64) : BitVec 832 :=
  a12.toBitVec ++ lanesBits4 a8 a9 a10 a11 ++ lanesBits8 a0 a1 a2 a3 a4 a5 a6 a7

/-- Lane `i` of a bit vector: its bits `64i` to `64i + 63`, zero past its width. -/
def laneOfBits {n : Nat} (v : BitVec n) (i : Nat) : UInt64 :=
  UInt64.ofBitVec (v.extractLsb' (64 * i) 64)

/-- Four lanes are determined by their 256 bits. -/
theorem lanesBits4_inj {a0 a1 a2 a3 b0 b1 b2 b3 : UInt64} :
    lanesBits4 a0 a1 a2 a3 = lanesBits4 b0 b1 b2 b3 ↔ a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 := by
  simp only [lanesBits4, Base.BitVec.append_inj_iff (w := 192) (v := 64),
    Base.BitVec.append_inj_iff (w := 128) (v := 64), Base.BitVec.append_inj_iff (w := 64) (v := 64),
    UInt64.toBitVec_inj]
  tauto

/-- Eight lanes are determined by their 512 bits. -/
theorem lanesBits8_inj {a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : UInt64} :
    lanesBits8 a0 a1 a2 a3 a4 a5 a6 a7 = lanesBits8 b0 b1 b2 b3 b4 b5 b6 b7 ↔
      a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 ∧ a5 = b5 ∧ a6 = b6 ∧ a7 = b7 := by
  simp only [lanesBits8, Base.BitVec.append_inj_iff (w := 256) (v := 256), lanesBits4_inj]
  tauto

/-- Thirteen lanes are determined by their 832 bits. -/
theorem lanesBits13_inj {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : UInt64}
    {b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 : UInt64} :
    lanesBits13 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =
        lanesBits13 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 ↔
      a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 ∧ a5 = b5 ∧ a6 = b6 ∧ a7 = b7 ∧
        a8 = b8 ∧ a9 = b9 ∧ a10 = b10 ∧ a11 = b11 ∧ a12 = b12 := by
  simp only [lanesBits13, Base.BitVec.append_inj_iff (w := 320) (v := 512),
    Base.BitVec.append_inj_iff (w := 64) (v := 256), lanesBits8_inj, lanesBits4_inj,
    UInt64.toBitVec_inj]
  tauto

/-- The four lanes of 256 bits give them back. -/
theorem lanesBits4_laneOfBits (v : BitVec 256) :
    lanesBits4 (laneOfBits v 0) (laneOfBits v 1) (laneOfBits v 2) (laneOfBits v 3) = v := by
  simp only [lanesBits4, laneOfBits, UInt64.toBitVec_ofBitVec]
  simp [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb']

/-- XOR of four lanes as bits is XOR lane by lane. -/
theorem lanesBits4_xor (a0 a1 a2 a3 b0 b1 b2 b3 : UInt64) :
    lanesBits4 a0 a1 a2 a3 ^^^ lanesBits4 b0 b1 b2 b3 =
      lanesBits4 (a0 ^^^ b0) (a1 ^^^ b1) (a2 ^^^ b2) (a3 ^^^ b3) := by
  simp only [lanesBits4, UInt64.toBitVec_xor]
  rw [BitVec.xor_append (w := 192) (v := 64), BitVec.xor_append (w := 128) (v := 64),
    BitVec.xor_append (w := 64) (v := 64)]

/-- XOR of eight lanes as bits is XOR lane by lane. -/
theorem lanesBits8_xor (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : UInt64) :
    lanesBits8 a0 a1 a2 a3 a4 a5 a6 a7 ^^^ lanesBits8 b0 b1 b2 b3 b4 b5 b6 b7 =
      lanesBits8 (a0 ^^^ b0) (a1 ^^^ b1) (a2 ^^^ b2) (a3 ^^^ b3) (a4 ^^^ b4) (a5 ^^^ b5)
        (a6 ^^^ b6) (a7 ^^^ b7) := by
  simp only [lanesBits8]
  rw [BitVec.xor_append (w := 256) (v := 256), lanesBits4_xor, lanesBits4_xor]

/-- XOR of thirteen lanes as bits is XOR lane by lane. -/
theorem lanesBits13_xor (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : UInt64)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 : UInt64) :
    lanesBits13 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 ^^^
        lanesBits13 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 =
      lanesBits13 (a0 ^^^ b0) (a1 ^^^ b1) (a2 ^^^ b2) (a3 ^^^ b3) (a4 ^^^ b4) (a5 ^^^ b5)
        (a6 ^^^ b6) (a7 ^^^ b7) (a8 ^^^ b8) (a9 ^^^ b9) (a10 ^^^ b10) (a11 ^^^ b11)
        (a12 ^^^ b12) := by
  simp only [lanesBits13]
  rw [BitVec.xor_append (w := 320) (v := 512), BitVec.xor_append (w := 64) (v := 256),
    lanesBits4_xor, lanesBits8_xor, UInt64.toBitVec_xor]

/-- Four zero lanes are 256 zero bits. -/
theorem lanesBits4_zero : lanesBits4 0 0 0 0 = 0 := by
  apply BitVec.eq_of_toNat_eq
  simp [lanesBits4]

/-- Eight zero lanes are 512 zero bits. -/
theorem lanesBits8_zero : lanesBits8 0 0 0 0 0 0 0 0 = 0 := by
  rw [lanesBits8, lanesBits4_zero]
  exact BitVec.zero_append_zero (v := 256) (w := 256)

/-- Thirteen zero lanes are 832 zero bits. -/
theorem lanesBits13_zero : lanesBits13 0 0 0 0 0 0 0 0 0 0 0 0 0 = 0 := by
  rw [lanesBits13, lanesBits4_zero, lanesBits8_zero, UInt64.toBitVec_zero]
  exact (congrArg (· ++ (0 : BitVec 512)) (BitVec.zero_append_zero (v := 64) (w := 256))).trans
    (BitVec.zero_append_zero (v := 320) (w := 512))

/-! ## The state as a sponge state -/

/-- The state as a sponge state: lanes 0 to 3, lanes 4 to 16, then lanes 17 to 24.

Lane `i` holds bits `64 i` to `64 i + 63` of the three parts, read in that order. -/
def toSpongeState (S : State) : SpongeState256 :=
  -- The digest: the first 256 bits of the rate.
  ((lanesBits4 S.a0 S.a1 S.a2 S.a3,
    -- The other 832 bits of the rate of 1088 bits.
    lanesBits13 S.a4 S.a5 S.a6 S.a7 S.a8 S.a9 S.a10 S.a11 S.a12 S.a13 S.a14 S.a15 S.a16),
    -- The capacity of 512 bits.
    lanesBits8 S.a17 S.a18 S.a19 S.a20 S.a21 S.a22 S.a23 S.a24)

/-- The state of a sponge state: lane `i` is bits `64 i` to `64 i + 63` of its three parts. -/
def ofSpongeState (x : SpongeState256) : State :=
  ⟨laneOfBits x.1.1 0, laneOfBits x.1.1 1, laneOfBits x.1.1 2, laneOfBits x.1.1 3,
    laneOfBits x.1.2 0, laneOfBits x.1.2 1, laneOfBits x.1.2 2, laneOfBits x.1.2 3,
    laneOfBits x.1.2 4, laneOfBits x.1.2 5, laneOfBits x.1.2 6, laneOfBits x.1.2 7,
    laneOfBits x.1.2 8, laneOfBits x.1.2 9, laneOfBits x.1.2 10, laneOfBits x.1.2 11,
    laneOfBits x.1.2 12,
    laneOfBits x.2 0, laneOfBits x.2 1, laneOfBits x.2 2, laneOfBits x.2 3,
    laneOfBits x.2 4, laneOfBits x.2 5, laneOfBits x.2 6, laneOfBits x.2 7⟩

/-- A state is determined by its sponge state. -/
theorem toSpongeState_injective : Function.Injective toSpongeState := by
  intro S T h
  simp only [toSpongeState, Prod.mk.injEq, lanesBits4_inj, lanesBits8_inj, lanesBits13_inj] at h
  obtain ⟨⟨⟨h0, h1, h2, h3⟩, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩,
    h17, h18, h19, h20, h21, h22, h23, h24⟩ := h
  -- The two states agree lane by lane.
  cases S
  cases T
  rw [State.mk.injEq]
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24⟩

/-- The lanes of a sponge state give it back. -/
theorem toSpongeState_ofSpongeState (x : SpongeState256) : toSpongeState (ofSpongeState x) = x := by
  obtain ⟨⟨d, r⟩, c⟩ := x
  simp only [toSpongeState, ofSpongeState, lanesBits4, lanesBits8, lanesBits13, laneOfBits,
    UInt64.toBitVec_ofBitVec]
  simp [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb']

/-- The sponge state of Keccak-256 has `2^1600` values, as the state has. -/
theorem card_spongeState256 : Fintype.card SpongeState256 = 2 ^ 1600 := by
  rw [Fintype.card_prod, Fintype.card_prod, ← FinEnum.card_eq_fintypeCard,
    ← FinEnum.card_eq_fintypeCard, ← FinEnum.card_eq_fintypeCard, FinEnum.card_bitVec,
    FinEnum.card_bitVec, FinEnum.card_bitVec, ← pow_add, ← pow_add]

/-- The sponge state of Keccak-256 has `2^1600` values, counted without an enumeration. -/
theorem natCard_spongeState256 : Nat.card SpongeState256 = 2 ^ 1600 :=
  Nat.card_eq_fintype_card.trans card_spongeState256

/-- The bit vectors of length `n` have `2^n` values, counted without an enumeration. -/
theorem natCard_bitVec (n : ℕ) : Nat.card (BitVec n) = 2 ^ n := by
  rw [Nat.card_eq_fintype_card, ← FinEnum.card_eq_fintypeCard, FinEnum.card_bitVec]

/-- The capacity of Keccak-256 has `2^512` values, counted without an enumeration. -/
theorem natCard_bitVec512 : Nat.card (BitVec 512) = 2 ^ 512 :=
  natCard_bitVec 512

/-- The Keccak state and the sponge state of Keccak-256 are in bijection, lane by lane. -/
def spongeEquiv : State ≃ SpongeState256 where
  toFun := toSpongeState
  invFun := ofSpongeState
  left_inv S := toSpongeState_injective (toSpongeState_ofSpongeState (toSpongeState S))
  right_inv := toSpongeState_ofSpongeState

/-- The zero state of Keccak is the zero sponge state. -/
theorem spongeEquiv_zero : spongeEquiv State.zero = ((0, 0), 0) := by
  simp only [spongeEquiv, Equiv.coe_fn_mk, toSpongeState, State.zero, lanesBits4_zero,
    lanesBits8_zero, lanesBits13_zero]

/-- Lanes 0 to 16 of a block at `start`, read as the rate of a sponge state. -/
def spongeBlock (read : Nat → UInt64) (start : Nat) : BitVec 256 × BitVec 832 :=
  (lanesBits4 (read start) (read (start + 8)) (read (start + 16)) (read (start + 24)),
    lanesBits13 (read (start + 32)) (read (start + 40)) (read (start + 48)) (read (start + 56))
      (read (start + 64)) (read (start + 72)) (read (start + 80)) (read (start + 88))
      (read (start + 96)) (read (start + 104)) (read (start + 112)) (read (start + 120))
      (read (start + 128)))

/-- Absorbing a block of Keccak-256 is absorbing its rate into the sponge state. -/
theorem spongeEquiv_absorbBlock (S : State) (read : Nat → UInt64) (start : Nat) :
    spongeEquiv (Internal.absorbBlock RATE_256 S read start) =
      absorb (spongeEquiv S) (spongeBlock read start) := by
  simp only [spongeEquiv, Equiv.coe_fn_mk, toSpongeState, absorb, rateXor, spongeBlock,
    lanesBits4_xor, lanesBits13_xor, Internal.absorbBlock, Internal.blockLane, RATE_256,
    Nat.reduceMul, Nat.reduceAdd, Nat.reduceLeDiff, ↓reduceIte, Nat.add_zero, UInt64.xor_zero]

/-! ## The padding -/

/-- The padded message `P` of FIPS 202 §4, cut into blocks of 136 bytes, each read as a rate. -/
def spongePad (msg : ByteArray) : List (BitVec 256 × BitVec 832) :=
  List.ofFn fun j : Fin (blockCount RATE_256 msg.size) =>
    spongeBlock (Internal.laneAt (pad RATE_256 msg)) (RATE_256 * j)

/-- The padding has one block for each permutation call of Keccak-256. -/
@[simp] theorem length_spongePad (msg : ByteArray) :
    (spongePad msg).length = keccak256Cost msg :=
  List.length_ofFn

/-! ## The blocks as bytes -/

/-- The 17 lanes of a block of Keccak-256: lanes 0 to 16 of the state with that rate part. -/
def blockLanes (b : BitVec 256 × BitVec 832) : List UInt64 :=
  let S := ofSpongeState (b, 0)
  [S.a0, S.a1, S.a2, S.a3, S.a4, S.a5, S.a6, S.a7, S.a8, S.a9, S.a10, S.a11, S.a12, S.a13, S.a14,
    S.a15, S.a16]

/-- The 136 bytes of a block of Keccak-256: its lanes, each least significant byte first. -/
def blockBytes (b : BitVec 256 × BitVec 832) : List UInt8 :=
  lanesBytes (blockLanes b).toArray

/-- The bytes of a list of blocks of Keccak-256, block after block. -/
def spongeBlocksBytes (β : List (BitVec 256 × BitVec 832)) : ByteArray :=
  ⟨(β.flatMap blockBytes).toArray⟩

/-- A block has 136 bytes. -/
@[simp] theorem length_blockBytes (b : BitVec 256 × BitVec 832) : (blockBytes b).length = 136 := by
  simp [blockBytes, blockLanes, lanesBytes]

/-- The value of a block of Keccak-256, its first byte least significant.

Its 832-bit part lies above its 256-bit part. -/
def blockNat (B : BitVec 256 × BitVec 832) : Nat :=
  (B.2 ++ B.1).toNat

-- Matching `2 ^ 1088` with `2 ^ (832 + 256)` evaluates both powers.
set_option exponentiation.threshold 1088 in
/-- A block has 1088 bits. -/
theorem blockNat_lt (B : BitVec 256 × BitVec 832) : blockNat B < 2 ^ 1088 :=
  (B.2 ++ B.1).isLt

/-- Bit `z` of lane `q` of a block is bit `64 q + z` of its value. -/
theorem testBit_getD_blockLanes (B : BitVec 256 × BitVec 832) (q z : Nat) (hz : z < 64) :
    ((blockLanes B).getD q 0).toNat.testBit z = (blockNat B).testBit (64 * q + z) := by
  by_cases hq : q < 17
  · rw [blockNat, BitVec.testBit_toNat, testBit_toNat_lane, BitVec.getLsbD_append]
    -- Lanes 0 to 3 hold the 256-bit part, and lanes 4 to 16 the 832-bit part.
    interval_cases q <;>
      simp only [blockLanes, ofSpongeState, laneOfBits, UInt64.toBitVec_ofBitVec,
        BitVec.getLsbD_extractLsb', List.getD_cons_succ, List.getD_cons_zero, hz, decide_true,
        Bool.true_and] <;>
      split_ifs <;> first | omega | exact congrArg _ (by omega)
  · -- Past lane 16, both sides are past the block.
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [blockLanes]; omega),
      Option.getD_none, UInt64.toNat_zero, Nat.zero_testBit, blockNat, BitVec.testBit_toNat,
      BitVec.getLsbD_of_ge _ _ (by omega)]

/-- Bit `t` of byte `i` of a block is bit `8 i + t` of its value. -/
theorem testBit_blockNat (B : BitVec 256 × BitVec 832) (i t : Nat) (ht : t < 8) :
    (blockNat B).testBit (8 * i + t) = ((blockBytes B).getD i 0).toNat.testBit t := by
  rw [blockBytes, lanesBytes, List.toList_toArray, testBit_getD_flatMap_bytesOfLane _ _ _ ht,
    testBit_getD_blockLanes _ _ _ (by omega)]
  -- Byte `i` is byte `i mod 8` of lane `i / 8`, and `64 (i / 8) + 8 (i mod 8) + t = 8 i + t`.
  congr 1
  omega

/-- A list of blocks has 136 bytes for each block. -/
@[simp] theorem size_spongeBlocksBytes (β : List (BitVec 256 × BitVec 832)) :
    (spongeBlocksBytes β).size = RATE_256 * β.length := by
  simp only [spongeBlocksBytes, ByteArray.size, List.size_toArray]
  exact EthLib.Base.length_flatMap_eq_mul fun b _ => length_blockBytes b

/-- A first block puts its bytes first. -/
theorem spongeBlocksBytes_cons (b : BitVec 256 × BitVec 832)
    (β : List (BitVec 256 × BitVec 832)) :
    spongeBlocksBytes (b :: β) = ⟨(blockBytes b).toArray⟩ ++ spongeBlocksBytes β := by
  apply ByteArray.ext
  simp [spongeBlocksBytes]

/-- The bytes of a path that ends with a block are the bytes before it, then that block. -/
theorem spongeBlocksBytes_append_singleton (γ : List (BitVec 256 × BitVec 832))
    (B : BitVec 256 × BitVec 832) :
    spongeBlocksBytes (γ ++ [B]) = spongeBlocksBytes γ ++ ⟨(blockBytes B).toArray⟩ := by
  apply ByteArray.ext
  simp [spongeBlocksBytes]

/-- Byte `k < 136` of the block of lanes read at byte `st` is byte `st + k` of the buffer. -/
private theorem byteAtOrZero_blockBytes_spongeBlock (p : ByteArray) (st k : Nat) (hk : k < 136) :
    EthLib.Base.byteAtOrZero ⟨(blockBytes (spongeBlock (Internal.laneAt p) st)).toArray⟩ k =
      EthLib.Base.byteAtOrZero p (st + k) := by
  rw [EthLib.Base.byteAtOrZero_eq_getD]
  change (List.toArray _).getD k 0 = _
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, ← List.getD_eq_getElem?_getD]
  rw [show k = 8 * (k / 8) + k % 8 by omega, blockBytes, lanesBytes, List.toList_toArray,
    getD_flatMap_bytesOfLane _ _ _ (Nat.mod_lt _ (by decide))]
  -- Lane `q` of the block is the lane read at byte `st + 8 q`.
  have hlane : (blockLanes (spongeBlock (Internal.laneAt p) st)).getD (k / 8) 0 =
      Internal.laneAt p (st + 8 * (k / 8)) := by
    have hq : k / 8 < 17 := by omega
    generalize k / 8 = q at hq
    have h := toSpongeState_ofSpongeState (spongeBlock (Internal.laneAt p) st, 0)
    unfold blockLanes
    generalize ofSpongeState (spongeBlock (Internal.laneAt p) st, 0) = T at h ⊢
    simp only [toSpongeState, spongeBlock, Prod.mk.injEq, lanesBits4_inj, lanesBits13_inj] at h
    obtain ⟨⟨⟨h0, h1, h2, h3⟩, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩, -⟩ := h
    interval_cases q <;> simp_all
  rw [hlane, getD_bytesOfLane_laneAt _ _ _ (Nat.mod_lt _ (by decide))]
  congr 1
  omega

/-- Byte `k < 136 n` of `n` blocks read from byte `st` on, `136` bytes apart, is byte `st + k`. -/
private theorem byteAtOrZero_spongeBlocksBytes_ofFn (p : ByteArray) (n st k : Nat)
    (hk : k < RATE_256 * n) :
    EthLib.Base.byteAtOrZero (spongeBlocksBytes (List.ofFn fun j : Fin n =>
        spongeBlock (Internal.laneAt p) (st + RATE_256 * j))) k =
      EthLib.Base.byteAtOrZero p (st + k) := by
  induction n generalizing st k with
  | zero => simp at hk
  | succ n ih =>
    rw [List.ofFn_succ, spongeBlocksBytes_cons, EthLib.Base.byteAtOrZero_append]
    have hsz : (⟨(blockBytes (spongeBlock (Internal.laneAt p)
        (st + RATE_256 * ↑(0 : Fin (n + 1))))).toArray⟩ : ByteArray).size = 136 := by
      simp [ByteArray.size]
    rw [hsz]
    split
    · next h =>
      simpa using byteAtOrZero_blockBytes_spongeBlock p st k h
    · next h =>
      -- Block `j + 1` from `st` is block `j` from `st + 136`.
      have hl : (List.ofFn fun i : Fin n =>
          spongeBlock (Internal.laneAt p) (st + RATE_256 * ↑(i.succ))) =
          List.ofFn fun j : Fin n =>
            spongeBlock (Internal.laneAt p) (st + RATE_256 + RATE_256 * j) :=
        congrArg List.ofFn (funext fun j => by
          rw [Fin.val_succ, Nat.mul_succ, Nat.add_comm _ RATE_256, Nat.add_assoc])
      rw [hl, ih (st + RATE_256) (k - 136) (by simp only [RATE_256] at hk ⊢; omega),
        show st + RATE_256 + (k - 136) = st + k by simp only [RATE_256]; omega]

/-- **The blocks of the padding of a message, as bytes, are its padding.**

The padding is the string `P` of [FIPS 202][fips202] §4, Algorithm 8, step 1.

[fips202]: https://doi.org/10.6028/NIST.FIPS.202 -/
theorem spongeBlocksBytes_spongePad (msg : ByteArray) :
    spongeBlocksBytes (spongePad msg) = pad RATE_256 msg := by
  have hsz : (spongeBlocksBytes (spongePad msg)).size = (pad RATE_256 msg).size := by
    rw [size_spongeBlocksBytes, size_pad (by decide), spongePad, List.length_ofFn]
  refine EthLib.Base.eq_of_byteAtOrZero hsz fun k => ?_
  by_cases hk : k < (pad RATE_256 msg).size
  · rw [size_pad (by decide)] at hk
    have h := byteAtOrZero_spongeBlocksBytes_ofFn (pad RATE_256 msg) _ 0 k hk
    simp only [Nat.zero_add] at h
    exact h
  · rw [EthLib.Base.byteAtOrZero_of_size_le (Nat.le_of_not_lt hk),
      EthLib.Base.byteAtOrZero_of_size_le (hsz ▸ Nat.le_of_not_lt hk)]

/-- A block is determined by its bytes. -/
theorem blockBytes_injective : Function.Injective blockBytes := by
  intro b b' h
  have hb := congrArg Prod.fst (toSpongeState_ofSpongeState (b, 0))
  have hb' := congrArg Prod.fst (toSpongeState_ofSpongeState (b', 0))
  unfold blockBytes blockLanes at h
  generalize ofSpongeState (b, 0) = T at h hb
  generalize ofSpongeState (b', 0) = T' at h hb'
  -- The 17 lanes of the two blocks agree.
  have hl := congrArg Array.toList (lanesBytes_injective h)
  simp only [List.cons.injEq, and_true] at hl
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := hl
  change _ = b at hb
  change _ = b' at hb'
  rw [← hb, ← hb']
  simp only [toSpongeState, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16]

/-- Distinct lists of blocks have distinct bytes. -/
theorem spongeBlocksBytes_injective : Function.Injective spongeBlocksBytes := by
  intro β β' h
  have hlen : β.length = β'.length := by
    have := congrArg ByteArray.size h
    simp only [size_spongeBlocksBytes, RATE_256] at this
    omega
  have hl := congrArg (fun a : ByteArray => a.data.toList) h
  simp only [spongeBlocksBytes] at hl
  clear h
  induction β generalizing β' with
  | nil => exact (List.length_eq_zero_iff.mp hlen.symm).symm
  | cons b β ih =>
    cases β' with
    | nil => simp at hlen
    | cons b' β' =>
      simp only [List.flatMap_cons] at hl
      obtain ⟨h1, h2⟩ := List.append_inj hl (by rw [length_blockBytes, length_blockBytes])
      rw [blockBytes_injective h1, ih (β' := β') (by simpa using hlen) h2]

/-- Distinct messages have distinct block paddings. -/
theorem spongePad_injective : Function.Injective spongePad := fun _ _ h =>
  pad_injective (rate := RATE_256) (by decide) (by
    rw [← spongeBlocksBytes_spongePad, ← spongeBlocksBytes_spongePad, h])

/-- The padding pad10*1 of FIPS 202 §5.1, into sponge blocks of 136 bytes. -/
def keccakPadding : Padding ByteArray (BitVec 256 × BitVec 832) where
  pad := spongePad
  pad_injective := spongePad_injective
  pad_ne_nil msg := by
    rw [ne_eq, ← List.length_eq_zero_iff, length_spongePad]
    exact Nat.ne_of_gt (one_le_keccak256Cost msg)

/-- A message costs one permutation call for each block of its padding. -/
theorem keccakPadding_length : (fun m => (keccakPadding.pad m).length) = keccak256Cost :=
  funext length_spongePad

/-! ## The digest -/

/-- Four lanes are their 256 bits. -/
def lanesBits4Equiv : UInt64 × UInt64 × UInt64 × UInt64 ≃ BitVec 256 where
  toFun w := lanesBits4 w.1 w.2.1 w.2.2.1 w.2.2.2
  invFun v := (laneOfBits v 0, laneOfBits v 1, laneOfBits v 2, laneOfBits v 3)
  left_inv w := by
    obtain ⟨h0, h1, h2, h3⟩ := lanesBits4_inj.mp (lanesBits4_laneOfBits (lanesBits4 w.1 w.2.1
      w.2.2.1 w.2.2.2))
    exact Prod.ext h0 (Prod.ext h1 (Prod.ext h2 h3))
  right_inv := lanesBits4_laneOfBits

/-- The digest part of the sponge state, as the 32 bytes of Keccak-256. -/
def digestEquiv : BitVec 256 ≃ Vector UInt8 DIGEST_LEN_256 :=
  lanesBits4Equiv.symm.trans (lanes4Equiv.symm.trans lanes4BytesEquiv)

/-- The digest of a state is the image of its digest part. -/
theorem squeeze256_eq_digestEquiv_out (S : State) :
    Internal.squeeze256 S = digestEquiv (spongeEquiv S).out := by
  simp only [digestEquiv, Equiv.trans_apply, spongeEquiv, Equiv.coe_fn_mk, toSpongeState,
    SpongeState.out]
  rw [show lanesBits4 S.a0 S.a1 S.a2 S.a3 = lanesBits4Equiv (S.a0, S.a1, S.a2, S.a3) from rfl,
    Equiv.symm_apply_apply]
  rfl

/-! ## The deployed sponge is the abstract sponge -/

/-- Absorbing `n` blocks of Keccak-256 is absorbing their rates into the sponge state.

The permutation is a computation in a lawful monad, read on sponge states. -/
theorem spongeEquiv_absorbBlocks {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : State → m State) (read : Nat → UInt64) (n start : Nat) (S : State) :
    spongeEquiv <$> Internal.absorbBlocks f RATE_256 read n start S =
      absorbAll (fun x => spongeEquiv <$> f (spongeEquiv.symm x)) (spongeEquiv S)
        (List.ofFn fun j : Fin n => spongeBlock read (start + RATE_256 * j)) := by
  induction n generalizing start S with
  | zero => simp only [Internal.absorbBlocks, map_pure, List.ofFn_zero, absorbAll_nil]
  | succ n ih =>
    rw [List.ofFn_succ, absorbAll_cons]
    simp only [Fin.val_zero, Nat.mul_zero, Nat.add_zero, Fin.val_succ]
    rw [← spongeEquiv_absorbBlock, Equiv.symm_apply_apply, Internal.absorbBlocks, map_bind,
      bind_map_left]
    refine congrArg _ (funext fun T => ?_)
    rw [ih (start + RATE_256) T]
    -- Block `j + 1` from `start` is block `j` from the next block.
    have hl : (List.ofFn fun i : Fin n => spongeBlock read (start + RATE_256 * (i + 1))) =
        List.ofFn fun j : Fin n => spongeBlock read (start + RATE_256 + RATE_256 * j) :=
      congrArg List.ofFn (funext fun j => by rw [Nat.mul_succ, Nat.add_comm _ RATE_256,
        Nat.add_assoc])
    rw [hl]

/-- **Keccak-256 over any map of states in a lawful monad is the sponge over it.**

The sponge runs from the zero state, with pad10*1, and the map read on sponge states.

The bytes of the sponge's digest are the Keccak-256 digest. -/
theorem keccak256With_eq_sponge {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : State → m State) (msg : ByteArray) :
    keccak256With f msg =
      digestEquiv <$> sponge keccakPadding ((0, 0), 0)
        (fun x => spongeEquiv <$> f (spongeEquiv.symm x)) msg := by
  rw [keccak256With_eq_squeeze256, spongeAbsorb_eq]
  -- The squeezed bytes are the digest part of the sponge state.
  have squeeze : Internal.squeeze256 = digestEquiv ∘ SpongeState.out ∘ spongeEquiv :=
    funext squeeze256_eq_digestEquiv_out
  rw [squeeze, ← Function.comp_assoc, comp_map, spongeEquiv_absorbBlocks, spongeEquiv_zero,
    sponge, Functor.map_map]
  simp only [Nat.zero_add]
  rfl

/-- Keccak-256 of a string of lanes over any map of states in a lawful monad is the sponge over it.

The sponge reads the bytes of the lanes, and the digest lanes are compared as bytes. -/
theorem keccak256LanesWith_eq_sponge {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : State → m State) (lanes : Array UInt64) :
    Lanes4.bytes <$> keccak256LanesWith f lanes =
      digestEquiv <$> sponge keccakPadding ((0, 0), 0)
        (fun x => spongeEquiv <$> f (spongeEquiv.symm x)) ⟨(lanesBytes lanes).toArray⟩ := by
  rw [keccak256LanesWith_lanesBytes, keccak256With_eq_sponge]

/-- Keccak-256 of a byte string over a map `π` of the state. -/
abbrev keccak256Over (π : State → State) (msg : ByteArray) : Vector UInt8 DIGEST_LEN_256 :=
  Id.run (keccak256With (fun S => pure (π S)) msg)

/-- Over the permutation Keccak-f[1600], it is Keccak-256. -/
theorem keccak256Over_keccakF : keccak256Over keccakF = keccak256 :=
  rfl

/-- **The deployed Keccak-256 over any permutation is the abstract sponge.**

Its digest part, as bytes, is the digest of Keccak-256. -/
theorem keccak256With_eq_spongeHash (π : State → State) (msg : ByteArray) :
    Id.run (keccak256With (fun S => pure (π S)) msg) =
      -- The sponge runs from the zero state, with Keccak's padding and `π` read on sponge states.
      digestEquiv (spongeHash keccakPadding ((0, 0), 0)
        (fun x => spongeEquiv (π (spongeEquiv.symm x))) msg) :=
  congrArg Id.run (keccak256With_eq_sponge (m := Id) (fun S => pure (π S)) msg)

/-- Keccak-256 over a map of states is the sponge over it, read on states and bytes. -/
theorem keccak256Over_eq_spongeHash :
    keccak256Over = fun π msg => digestEquiv (spongeHash keccakPadding ((0, 0), 0)
      (fun a => spongeEquiv.symm.symm (π (spongeEquiv.symm a))) msg) :=
  funext fun π => funext fun msg => keccak256With_eq_spongeHash π msg

/-! ## Indifferentiability -/

/-- **Indifferentiability of the abstract sponge carries to Keccak-256**, with the same bound.

The sponge is the one of Keccak-256: its padding, the zero state, and one call per padded block. -/
theorem keccak256_indifferentiable_of_spongeHash {ε : ℕ → ℝ≥0∞}
    (h : Indifferentiable (spongeHash keccakPadding (((0, 0), 0) : SpongeState256))
      (fun m => (keccakPadding.pad m).length) ε) :
    Indifferentiable (fun π msg => Id.run (keccak256With (fun S => pure (π S)) msg))
      keccak256Cost ε := by
  have h' := (h.relabel_state spongeEquiv.symm).relabel_digest digestEquiv
  rw [← keccak256Over_eq_spongeHash, keccakPadding_length] at h'
  exact h'

/-- **Keccak-256 is indifferentiable from a random oracle**, over a uniform permutation. -/
theorem keccak256_indifferentiable :
    Indifferentiable (fun π msg => Id.run (keccak256With (fun S => pure (π S)) msg))
      keccak256Cost (spongeIndiffBound (2 ^ 1600) (2 ^ 512)) := by
  have h := keccak256_indifferentiable_of_spongeHash
    (indifferentiable_spongeHash keccakPadding ((0, 0), 0))
  -- The bound of the instance is at the cardinalities of the sponge state and of the capacity.
  rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, natCard_spongeState256,
    natCard_bitVec512] at h
  exact h

/-- **A random-oracle bound on Keccak-256 holds over a uniform permutation.** -/
theorem keccak256_realProb_le_spongeIndiffBound
    -- A game against the permutation and the hash, and a cost `N`.
    {game : OracleComp (GameSpec State ByteArray (Vector UInt8 DIGEST_LEN_256)) Bool} {N : ℕ}
    -- The game costs at most `N`.
    (hN : WithinCost keccak256Cost game N)
    -- The value `δ` is a bound on a chance.
    {δ : ℝ≥0∞}
    -- With each simulator that asks once per call, its random-oracle image wins at most `δ`.
    (hδ : ∀ (σ : Type) (s₀ : σ) (S : QueryImpl (PermSpec State)
      (StateT σ (OracleComp (RomSpec ByteArray (Vector UInt8 DIGEST_LEN_256))))),
      AsksOnce S → romProb (romGame S s₀ game) ≤ δ) :
    -- The game wins with chance at most `δ` plus the sponge bound at `N`.
    realProb (fun π msg => Id.run (keccak256With (fun S => pure (π S)) msg)) game ≤
      δ + spongeIndiffBound (2 ^ 1600) (2 ^ 512) N :=
  realProb_le_of_romProb_le keccak256_indifferentiable hN hδ

/-- A count at most `2^k` over `2^m` is at most `2^-(m - k)`, for `k ≤ m`. -/
private theorem natCast_div_two_pow_le {a k m : ℕ} (ha : a ≤ 2 ^ k) (hkm : k ≤ m) :
    (a : ℝ≥0∞) / ((2 ^ m : ℕ) : ℝ≥0∞) ≤ (2 : ℝ≥0∞)⁻¹ ^ (m - k) := by
  refine ENNReal.div_le_of_le_mul ?_
  have hm : ((2 ^ m : ℕ) : ℝ≥0∞) = (2 : ℝ≥0∞) ^ (m - k) * 2 ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hkm]
    norm_cast
  rw [hm, ← mul_assoc, ← mul_pow, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow,
    one_mul]
  exact_mod_cast ha

/-- At a cost of at most `2^129`, Keccak-256's sponge term is at most `2^-bits`, `bits ≤ 128`.

The sponge has `2^1600` states and capacity `2^512`. -/
theorem spongeIndiffBound_le {N bits : ℕ} (hN : N ≤ 2 ^ 129) (hbits : bits ≤ 128) :
    spongeIndiffBound (2 ^ 1600) (2 ^ 512) N ≤ (2 : ℝ≥0∞)⁻¹ ^ bits := by
  have hN2 : N * N ≤ 2 ^ 258 := (Nat.mul_le_mul hN hN).trans_eq (by rw [← pow_add])
  have h1 : N.choose 2 ≤ 2 ^ 258 :=
    (Nat.choose_le_pow N 2).trans (by rw [sq]; exact hN2)
  have h2 : N * N + N ≤ 2 ^ 261 := by
    have := Nat.le_mul_self N
    have h8 : (2 : ℕ) ^ 261 = 2 ^ 3 * 2 ^ 258 := by rw [← pow_add]
    rw [h8]
    generalize (2 : ℕ) ^ 258 = M at hN2 ⊢
    generalize N * N = x at hN2 this ⊢
    simp only [Nat.reducePow]
    omega
  have hu : (2 : ℝ≥0∞)⁻¹ ^ (bits + 1) + (2 : ℝ≥0∞)⁻¹ ^ (bits + 1) = (2 : ℝ≥0∞)⁻¹ ^ bits := by
    rw [pow_succ, ← div_eq_mul_inv, ENNReal.add_halves]
  unfold spongeIndiffBound
  rw [← hu]
  have hle : ∀ j, bits + 1 ≤ j → (2 : ℝ≥0∞)⁻¹ ^ j ≤ (2 : ℝ≥0∞)⁻¹ ^ (bits + 1) := fun j hj =>
    pow_le_pow_of_le_one (by positivity) (by norm_num) hj
  gcongr
  · exact (natCast_div_two_pow_le h1 (by norm_num)).trans (hle _ (by omega))
  · exact (natCast_div_two_pow_le h2 (by norm_num)).trans (hle _ (by omega))

end EthLib.Cryptography.Hash.Keccak
