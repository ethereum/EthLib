module

public import EthLib.Cryptography.Proofs.Hash.Keccak.SpongeTight
public import EthLib.Cryptography.Proofs.Hash.Keccak.ShakeOneBlock
import EthLib.Base.Proofs.BitVec
import EthLib.Base.Proofs.List

/-!
# Proofs: SHAKE256/320 is indifferentiable from a random oracle

SHAKE256/320 is `KECCAK[512](M || 1111, 320)` of [FIPS 202][fips202] §6.2.

Its rate of 1088 bits splits into the 320 bits of the digest and 768 more; its capacity has 512.

The product bound fits below equation (6) of [Bertoni et al.][sponge], §4.3.

So SHAKE256/320 over a uniform permutation is indifferentiable with that closed form.

[sponge]: https://keccak.team/files/SpongeIndifferentiability.pdf
[fips202]: https://doi.org/10.6028/NIST.FIPS.202
-/

@[expose] public section

namespace EthLib.Cryptography.Hash.Keccak

open OracleComp OracleSpec ENNReal EthLib.Cryptography.LazyPermutation
  EthLib.Cryptography.Indifferentiability EthLib.Cryptography.Sponge
open EthLib.Base (byteAtOrZero)

/-! ## Lanes as bits -/

/-- The sponge state of SHAKE256/320: 320 bits of digest, 768 more bits of rate, 512 of capacity. -/
abbrev SpongeState320 := SpongeState (BitVec 320) (BitVec 768) (BitVec 512)

/-- Five lanes as 320 bits: bit `64 i + z` is bit `z` of lane `i`. -/
def lanesBits5 (a0 a1 a2 a3 a4 : UInt64) : BitVec 320 :=
  a4.toBitVec ++ lanesBits4 a0 a1 a2 a3

/-- Twelve lanes as 768 bits: bit `64 i + z` is bit `z` of lane `i`. -/
def lanesBits12 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : UInt64) : BitVec 768 :=
  lanesBits4 a8 a9 a10 a11 ++ lanesBits8 a0 a1 a2 a3 a4 a5 a6 a7

/-- Five lanes are determined by their 320 bits. -/
theorem lanesBits5_inj {a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : UInt64} :
    lanesBits5 a0 a1 a2 a3 a4 = lanesBits5 b0 b1 b2 b3 b4 ↔
      a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 := by
  simp only [lanesBits5, Base.BitVec.append_inj_iff (w := 64) (v := 256), lanesBits4_inj,
    UInt64.toBitVec_inj]
  tauto

/-- Twelve lanes are determined by their 768 bits. -/
theorem lanesBits12_inj {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : UInt64}
    {b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : UInt64} :
    lanesBits12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 =
        lanesBits12 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 ↔
      a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 ∧ a5 = b5 ∧
        a6 = b6 ∧ a7 = b7 ∧ a8 = b8 ∧ a9 = b9 ∧ a10 = b10 ∧ a11 = b11 := by
  simp only [lanesBits12, Base.BitVec.append_inj_iff (w := 256) (v := 512), lanesBits8_inj,
    lanesBits4_inj]
  tauto

/-- The five lanes of 320 bits give them back. -/
theorem lanesBits5_laneOfBits (v : BitVec 320) :
    lanesBits5 (laneOfBits v 0) (laneOfBits v 1) (laneOfBits v 2)
      (laneOfBits v 3) (laneOfBits v 4) = v := by
  simp only [lanesBits5, lanesBits4, laneOfBits, UInt64.toBitVec_ofBitVec]
  simp [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb']

/-- XOR of five lanes as bits is XOR lane by lane. -/
theorem lanesBits5_xor (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : UInt64) :
    lanesBits5 a0 a1 a2 a3 a4 ^^^ lanesBits5 b0 b1 b2 b3 b4 =
      lanesBits5 (a0 ^^^ b0) (a1 ^^^ b1) (a2 ^^^ b2) (a3 ^^^ b3) (a4 ^^^ b4) := by
  simp only [lanesBits5, UInt64.toBitVec_xor]
  rw [BitVec.xor_append (w := 64) (v := 256), lanesBits4_xor]

/-- XOR of twelve lanes as bits is XOR lane by lane. -/
theorem lanesBits12_xor (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : UInt64)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : UInt64) :
    lanesBits12 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 ^^^
        lanesBits12 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 =
      lanesBits12 (a0 ^^^ b0) (a1 ^^^ b1) (a2 ^^^ b2) (a3 ^^^ b3) (a4 ^^^ b4) (a5 ^^^ b5)
        (a6 ^^^ b6) (a7 ^^^ b7) (a8 ^^^ b8) (a9 ^^^ b9) (a10 ^^^ b10) (a11 ^^^ b11) := by
  simp only [lanesBits12]
  rw [BitVec.xor_append (w := 256) (v := 512), lanesBits4_xor, lanesBits8_xor]

/-- Five zero lanes are zero. -/
theorem lanesBits5_zero : lanesBits5 0 0 0 0 0 = 0 := by
  simp [lanesBits5, lanesBits4_zero]

/-- Twelve zero lanes are zero. -/
theorem lanesBits12_zero : lanesBits12 0 0 0 0 0 0 0 0 0 0 0 0 = 0 := by
  simp [lanesBits12, lanesBits4_zero, lanesBits8_zero]

/-! ## The state bijection -/

/-- The 25 lanes of a Keccak state as the sponge state of SHAKE256/320. -/
def toSpongeState320 (S : State) : SpongeState320 :=
  ((lanesBits5 S.a0 S.a1 S.a2 S.a3 S.a4,
    lanesBits12 S.a5 S.a6 S.a7 S.a8 S.a9 S.a10 S.a11 S.a12 S.a13 S.a14 S.a15 S.a16),
    lanesBits8 S.a17 S.a18 S.a19 S.a20 S.a21 S.a22 S.a23 S.a24)

/-- A sponge state of SHAKE256/320, read back as 25 lanes. -/
def ofSpongeState320 (x : SpongeState320) : State :=
  ⟨laneOfBits x.1.1 0, laneOfBits x.1.1 1, laneOfBits x.1.1 2, laneOfBits x.1.1 3,
    laneOfBits x.1.1 4,
    laneOfBits x.1.2 0, laneOfBits x.1.2 1, laneOfBits x.1.2 2, laneOfBits x.1.2 3,
    laneOfBits x.1.2 4, laneOfBits x.1.2 5, laneOfBits x.1.2 6, laneOfBits x.1.2 7,
    laneOfBits x.1.2 8, laneOfBits x.1.2 9, laneOfBits x.1.2 10, laneOfBits x.1.2 11,
    laneOfBits x.2 0, laneOfBits x.2 1, laneOfBits x.2 2, laneOfBits x.2 3,
    laneOfBits x.2 4, laneOfBits x.2 5, laneOfBits x.2 6, laneOfBits x.2 7⟩

/-- Distinct Keccak states give distinct SHAKE256/320 sponge states. -/
theorem toSpongeState320_injective : Function.Injective toSpongeState320 := by
  intro S T h
  simp only [toSpongeState320, Prod.mk.injEq, lanesBits5_inj, lanesBits12_inj,
    lanesBits8_inj] at h
  obtain ⟨⟨⟨h0, h1, h2, h3, h4⟩, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩,
    h17, h18, h19, h20, h21, h22, h23, h24⟩ := h
  cases S; cases T
  simp only [State.mk.injEq]
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24⟩

/-- The lanes of a SHAKE256/320 sponge state give it back. -/
theorem toSpongeState320_ofSpongeState320 (x : SpongeState320) :
    toSpongeState320 (ofSpongeState320 x) = x := by
  obtain ⟨⟨d, r⟩, c⟩ := x
  simp only [toSpongeState320, ofSpongeState320, lanesBits5, lanesBits4, lanesBits8, lanesBits12,
    laneOfBits, UInt64.toBitVec_ofBitVec]
  simp [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb']

/-- The sponge state of SHAKE256/320 has `2^1600` values. -/
theorem card_spongeState320 : Fintype.card SpongeState320 = 2 ^ 1600 := by
  rw [Fintype.card_prod, Fintype.card_prod, ← FinEnum.card_eq_fintypeCard,
    ← FinEnum.card_eq_fintypeCard, ← FinEnum.card_eq_fintypeCard, FinEnum.card_bitVec,
    FinEnum.card_bitVec, FinEnum.card_bitVec, ← pow_add, ← pow_add]

/-- The sponge state of SHAKE256/320 has `2^1600` values, counted without an enumeration. -/
theorem natCard_spongeState320 : Nat.card SpongeState320 = 2 ^ 1600 :=
  Nat.card_eq_fintype_card.trans card_spongeState320

/-- The Keccak state and the sponge state of SHAKE256/320 are in bijection, lane by lane. -/
def spongeEquiv320 : State ≃ SpongeState320 where
  toFun := toSpongeState320
  invFun := ofSpongeState320
  left_inv S := toSpongeState320_injective (toSpongeState320_ofSpongeState320 (toSpongeState320 S))
  right_inv := toSpongeState320_ofSpongeState320

/-- The zero state of Keccak is the zero SHAKE256/320 sponge state. -/
theorem spongeEquiv320_zero : spongeEquiv320 State.zero = ((0, 0), 0) := by
  simp only [spongeEquiv320, Equiv.coe_fn_mk, toSpongeState320, State.zero, lanesBits5_zero,
    lanesBits8_zero, lanesBits12_zero]

/-- Lanes 0 to 16 of a block at `start`, read as the rate of a SHAKE256/320 sponge state. -/
def spongeBlock320 (read : Nat → UInt64) (start : Nat) : BitVec 320 × BitVec 768 :=
  (lanesBits5 (read start) (read (start + 8)) (read (start + 16)) (read (start + 24))
      (read (start + 32)),
    lanesBits12 (read (start + 40)) (read (start + 48)) (read (start + 56)) (read (start + 64))
      (read (start + 72)) (read (start + 80)) (read (start + 88)) (read (start + 96))
      (read (start + 104)) (read (start + 112)) (read (start + 120)) (read (start + 128)))

/-- Absorbing a 136-byte block is absorbing its rate into the SHAKE256/320 sponge state. -/
theorem spongeEquiv320_absorbBlock (S : State) (read : Nat → UInt64) (start : Nat) :
    spongeEquiv320 (Internal.absorbBlock RATE_256 S read start) =
      absorb (spongeEquiv320 S) (spongeBlock320 read start) := by
  simp only [spongeEquiv320, Equiv.coe_fn_mk, toSpongeState320, absorb, rateXor, spongeBlock320,
    lanesBits5_xor, lanesBits12_xor, Internal.absorbBlock, Internal.blockLane, RATE_256,
    Nat.reduceMul, Nat.reduceAdd, Nat.reduceLeDiff, ↓reduceIte, Nat.add_zero, UInt64.xor_zero]

/-- Absorbing `n` blocks is absorbing their rates into the SHAKE256/320 sponge state. -/
theorem spongeEquiv320_absorbBlocks {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : State → m State) (read : Nat → UInt64) (n start : Nat) (S : State) :
    spongeEquiv320 <$> Internal.absorbBlocks f RATE_256 read n start S =
      absorbAll (fun x => spongeEquiv320 <$> f (spongeEquiv320.symm x)) (spongeEquiv320 S)
        (List.ofFn fun j : Fin n => spongeBlock320 read (start + RATE_256 * j)) := by
  induction n generalizing start S with
  | zero => simp only [Internal.absorbBlocks, map_pure, List.ofFn_zero, absorbAll_nil]
  | succ n ih =>
    rw [List.ofFn_succ, absorbAll_cons]
    simp only [Fin.val_zero, Nat.mul_zero, Nat.add_zero, Fin.val_succ]
    rw [← spongeEquiv320_absorbBlock, Equiv.symm_apply_apply, Internal.absorbBlocks, map_bind,
      bind_map_left]
    refine congrArg _ (funext fun T => ?_)
    rw [ih (start + RATE_256) T]
    have hl : (List.ofFn fun i : Fin n => spongeBlock320 read (start + RATE_256 * (i + 1))) =
        List.ofFn fun j : Fin n => spongeBlock320 read (start + RATE_256 + RATE_256 * j) :=
      congrArg List.ofFn (funext fun j => by
        rw [Nat.mul_succ, Nat.add_comm _ RATE_256, Nat.add_assoc])
    rw [hl]

/-! ## SHAKE256 padding -/

/-- Byte `i` of the SHAKE256 padding of a message of length `len` at rate `rate` bytes.

The first padding byte sets `0x1F` (`1111 || 1`) and the last sets `0x80`. -/
def paddingByteShake (rate len i : Nat) : UInt8 :=
  let k := rate - len % rate
  (if i = 0 then (0x1F : UInt8) else 0) ||| (if i + 1 = k then 0x80 else 0)

/-- The SHAKE256 padding bytes for a message of length `len` at rate `rate`. -/
def paddingShake (rate len : Nat) : ByteArray :=
  ⟨Array.ofFn fun i : Fin (rate - len % rate) => paddingByteShake rate len i.val⟩

/-- A message followed by its SHAKE256 padding at rate `rate`. -/
def padShake (rate : Nat) (msg : ByteArray) : ByteArray :=
  msg ++ paddingShake rate msg.size

private theorem size_paddingShake (rate len : Nat) :
    (paddingShake rate len).size = rate - len % rate := by
  simp [paddingShake, ByteArray.size]

private theorem size_padShake {rate : Nat} (hr : 0 < rate) (msg : ByteArray) :
    (padShake rate msg).size = rate * blockCount rate msg.size := by
  have hmod := Nat.mod_lt msg.size hr
  rw [padShake, ByteArray.size_append, size_paddingShake, blockCount, Nat.mul_add, Nat.mul_one]
  have hdiv := Nat.div_add_mod msg.size rate
  omega

private theorem byteAtOrZero_padShake {rate : Nat} (hr : 0 < rate) (msg : ByteArray) (k : Nat) :
    byteAtOrZero (padShake rate msg) k =
      if k = msg.size then byteAtOrZero (pad rate msg) k ^^^ 0x1E
      else byteAtOrZero (pad rate msg) k := by
  have hsz : (paddingShake rate msg.size).size = rate - msg.size % rate :=
    size_paddingShake rate msg.size
  have hszp : (padding rate msg.size).size = rate - msg.size % rate := by
    rw [padding, ByteArray.size]; simp
  have hpos : 0 < rate - msg.size % rate := by
    have := Nat.mod_lt msg.size hr; omega
  by_cases hlt : k < msg.size
  · have hne : k ≠ msg.size := by omega
    simp only [hne, ↓reduceIte, padShake, pad]
    rw [EthLib.Base.byteAtOrZero_append, EthLib.Base.byteAtOrZero_append]
    simp only [hlt, ↓reduceIte]
  · rw [padShake, pad, EthLib.Base.byteAtOrZero_append, EthLib.Base.byteAtOrZero_append]
    simp only [hlt, ↓reduceIte]
    by_cases hkeq : k = msg.size
    · subst hkeq
      simp only [↓reduceIte, Nat.sub_self]
      unfold byteAtOrZero
      simp only [hsz, hszp, hpos, ↓reduceDIte]
      have h1 : (paddingShake rate msg.size).data[0]'(by rw [← ByteArray.size, hsz]; exact hpos) =
          paddingByteShake rate msg.size 0 := by simp [paddingShake]
      have h2 : (padding rate msg.size).data[0]'(by rw [← ByteArray.size, hszp]; exact hpos) =
          paddingByte rate msg.size 0 := by simp [padding_data]
      change (paddingShake rate msg.size).data[0]'(by rw [← ByteArray.size, hsz]; exact hpos) =
        (padding rate msg.size).data[0]'(by rw [← ByteArray.size, hszp]; exact hpos) ^^^ 0x1E
      rw [h1, h2, paddingByteShake, paddingByte]
      simp only [↓reduceIte]
      split <;> decide
    · simp only [hkeq, ↓reduceIte]
      by_cases hin : k - msg.size < rate - msg.size % rate
      · unfold byteAtOrZero
        simp only [hsz, hszp, hin, ↓reduceDIte]
        have h1 : (paddingShake rate msg.size).data[k - msg.size]'(by
            rw [← ByteArray.size, hsz]; exact hin) =
            paddingByteShake rate msg.size (k - msg.size) := by simp [paddingShake]
        have h2 : (padding rate msg.size).data[k - msg.size]'(by
            rw [← ByteArray.size, hszp]; exact hin) =
            paddingByte rate msg.size (k - msg.size) := by simp [padding_data]
        change (paddingShake rate msg.size).data[k - msg.size]'(by
            rw [← ByteArray.size, hsz]; exact hin) =
          (padding rate msg.size).data[k - msg.size]'(by rw [← ByteArray.size, hszp]; exact hin)
        rw [h1, h2, paddingByteShake, paddingByte]
        have hnz : k - msg.size ≠ 0 := by omega
        simp [hnz]
      · unfold byteAtOrZero
        simp only [hsz, hszp, hin, ↓reduceDIte]

/-- SHAKE256 padding at a positive rate is injective. -/
theorem padShake_injective {rate : Nat} (hr : 0 < rate) :
    Function.Injective (padShake rate) := by
  intro m₁ m₂ h
  have hlen : (padShake rate m₁).size = (padShake rate m₂).size := congrArg ByteArray.size h
  have hsz : m₁.size = m₂.size := by
    by_contra hne
    have hm1 := Nat.mod_lt m₁.size hr
    have hm2 := Nat.mod_lt m₂.size hr
    have hs1 := size_padShake hr m₁
    have hs2 := size_padShake hr m₂
    have hlt1 : m₁.size < (padShake rate m₁).size := by
      rw [padShake, ByteArray.size_append, size_paddingShake]; omega
    have hlt2 : m₂.size < (padShake rate m₂).size := by
      rw [padShake, ByteArray.size_append, size_paddingShake]; omega
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hb := congrArg (fun a => byteAtOrZero a m₂.size) h
      rw [byteAtOrZero_padShake hr, byteAtOrZero_padShake hr] at hb
      simp only [show m₂.size ≠ m₁.size by omega, ↓reduceIte] at hb
      have hm2lt : m₂.size - m₁.size < rate - m₁.size % rate := by
        have hltm : m₂.size < (padShake rate m₁).size := by omega
        rw [padShake, ByteArray.size_append, size_paddingShake] at hltm
        omega
      rw [byteAtOrZero_pad_of_le rate (by omega), byteAtOrZero_pad_of_le rate (Nat.le_refl _)] at hb
      have hpos2 : 0 < rate - m₂.size % rate := by omega
      simp only [hm2lt, Nat.sub_self, hpos2, ↓reduceIte, paddingByte] at hb
      have hnz : m₂.size - m₁.size ≠ 0 := by omega
      simp only [hnz, ↓reduceIte] at hb
      split at hb <;> split at hb <;> simp at hb
    · have hb := congrArg (fun a => byteAtOrZero a m₁.size) h
      rw [byteAtOrZero_padShake hr, byteAtOrZero_padShake hr] at hb
      simp only [show m₁.size ≠ m₂.size by omega, ↓reduceIte] at hb
      have hm1lt : m₁.size - m₂.size < rate - m₂.size % rate := by
        have hltm : m₁.size < (padShake rate m₂).size := by omega
        rw [padShake, ByteArray.size_append, size_paddingShake] at hltm
        omega
      rw [byteAtOrZero_pad_of_le rate (Nat.le_refl _), byteAtOrZero_pad_of_le rate (by omega)] at hb
      have hpos1 : 0 < rate - m₁.size % rate := by omega
      simp only [hm1lt, Nat.sub_self, hpos1, ↓reduceIte, paddingByte] at hb
      have hnz : m₁.size - m₂.size ≠ 0 := by omega
      simp only [hnz, ↓reduceIte] at hb
      split at hb <;> split at hb <;> simp at hb
  refine EthLib.Base.eq_of_byteAtOrZero hsz fun k => ?_
  by_cases hk : k < m₁.size
  · have hb := congrArg (fun a => byteAtOrZero a k) h
    rw [byteAtOrZero_padShake hr, byteAtOrZero_padShake hr] at hb
    simp only [show k ≠ m₁.size by omega, show k ≠ m₂.size by omega, ↓reduceIte] at hb
    rw [byteAtOrZero_pad_of_lt rate hk, byteAtOrZero_pad_of_lt rate (hsz ▸ hk)] at hb
    exact hb
  · rw [EthLib.Base.byteAtOrZero_of_size_le (Nat.le_of_not_lt hk),
      EthLib.Base.byteAtOrZero_of_size_le (hsz ▸ Nat.le_of_not_lt hk)]

/-- The blocks of `padShake RATE_256 msg`, read as SHAKE256/320 rate pairs. -/
def spongePad320 (msg : ByteArray) : List (BitVec 320 × BitVec 768) :=
  List.ofFn fun j : Fin (blockCount RATE_256 msg.size) =>
    spongeBlock320 (Internal.laneAt (padShake RATE_256 msg)) (RATE_256 * j)

/-- The SHAKE256 padding has one block for each permutation call. -/
@[simp] theorem length_spongePad320 (msg : ByteArray) :
    (spongePad320 msg).length = keccak256Cost msg :=
  List.length_ofFn

/-- Re-group a 1088-bit rate block from `(320, 768)` to `(256, 832)`. -/
private def reblockRate (b : BitVec 320 × BitVec 768) : BitVec 256 × BitVec 832 :=
  (spongeEquiv (ofSpongeState320 (b, 0))).1

private theorem reblockRate_spongeBlock320 (read : Nat → UInt64) (start : Nat) :
    reblockRate (spongeBlock320 read start) = spongeBlock read start := by
  unfold reblockRate
  have h := toSpongeState320_ofSpongeState320 (spongeBlock320 read start, 0)
  generalize ofSpongeState320 (spongeBlock320 read start, 0) = T at h ⊢
  simp only [toSpongeState320, spongeBlock320, Prod.mk.injEq, lanesBits5_inj, lanesBits12_inj] at h
  obtain ⟨⟨⟨h0, h1, h2, h3, h4⟩, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩, -⟩ := h
  simp only [spongeEquiv, Equiv.coe_fn_mk, toSpongeState, spongeBlock, h0, h1, h2, h3, h4, h5, h6,
    h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]

private theorem spongeBlocksBytes_map_reblock (msg : ByteArray) :
    spongeBlocksBytes ((spongePad320 msg).map reblockRate) = padShake RATE_256 msg := by
  have hmap : (spongePad320 msg).map reblockRate =
      List.ofFn fun j : Fin (blockCount RATE_256 msg.size) =>
        spongeBlock (Internal.laneAt (padShake RATE_256 msg)) (RATE_256 * j) := by
    simp only [spongePad320, List.map_ofFn]
    exact congrArg List.ofFn (funext fun j => reblockRate_spongeBlock320 _ _)
  rw [hmap]
  have hsz : (spongeBlocksBytes (List.ofFn fun j : Fin (blockCount RATE_256 msg.size) =>
      spongeBlock (Internal.laneAt (padShake RATE_256 msg)) (RATE_256 * j))).size =
      (padShake RATE_256 msg).size := by
    rw [size_spongeBlocksBytes, List.length_ofFn, size_padShake (by decide)]
  refine EthLib.Base.eq_of_byteAtOrZero hsz fun k => ?_
  by_cases hk : k < (padShake RATE_256 msg).size
  · have hlt : k < RATE_256 * blockCount RATE_256 msg.size := by
      rwa [← size_padShake (by decide)]
    have haux : ∀ (p : ByteArray) (n st m : Nat), m < RATE_256 * n →
        byteAtOrZero (spongeBlocksBytes (List.ofFn fun j : Fin n =>
            spongeBlock (Internal.laneAt p) (st + RATE_256 * j))) m =
          byteAtOrZero p (st + m) := by
      intro p n
      induction n with
      | zero => intro _ _ hm; simp at hm
      | succ n ih =>
        intro st m hm
        rw [List.ofFn_succ, spongeBlocksBytes_cons, EthLib.Base.byteAtOrZero_append]
        have hsz1 : (⟨(blockBytes (spongeBlock (Internal.laneAt p)
            (st + RATE_256 * ↑(0 : Fin (n + 1))))).toArray⟩ : ByteArray).size = 136 := by
          simp [ByteArray.size]
        rw [hsz1]
        split
        · next h136 =>
          have hb : byteAtOrZero ⟨(blockBytes (spongeBlock (Internal.laneAt p) st)).toArray⟩ m =
              byteAtOrZero p (st + m) := by
            rw [EthLib.Base.byteAtOrZero_eq_getD]
            change (List.toArray _).getD m 0 = _
            rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, ← List.getD_eq_getElem?_getD,
              show m = 8 * (m / 8) + m % 8 by omega, blockBytes, lanesBytes, List.toList_toArray,
              getD_flatMap_bytesOfLane _ _ _ (Nat.mod_lt _ (by decide))]
            have hlane : (blockLanes (spongeBlock (Internal.laneAt p) st)).getD (m / 8) 0 =
                Internal.laneAt p (st + 8 * (m / 8)) := by
              have hq : m / 8 < 17 := by omega
              generalize m / 8 = q at hq
              have h0 := toSpongeState_ofSpongeState (spongeBlock (Internal.laneAt p) st, 0)
              unfold blockLanes
              generalize ofSpongeState (spongeBlock (Internal.laneAt p) st, 0) = T at h0 ⊢
              simp only [toSpongeState, spongeBlock, Prod.mk.injEq, lanesBits4_inj,
                lanesBits13_inj] at h0
              obtain ⟨⟨⟨e0, e1, e2, e3⟩, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15,
                e16⟩, -⟩ := h0
              interval_cases q <;> simp_all
            rw [hlane, getD_bytesOfLane_laneAt _ _ _ (Nat.mod_lt _ (by decide))]
            congr 1; omega
          simpa using hb
        · next h136 =>
          have hl : (List.ofFn fun i : Fin n =>
              spongeBlock (Internal.laneAt p) (st + RATE_256 * ↑(i.succ))) =
              List.ofFn fun j : Fin n =>
                spongeBlock (Internal.laneAt p) (st + RATE_256 + RATE_256 * j) :=
            congrArg List.ofFn (funext fun j => by
              rw [Fin.val_succ, Nat.mul_succ, Nat.add_comm _ RATE_256, Nat.add_assoc])
          rw [hl, ih (st + RATE_256) (m - 136) (by simp only [RATE_256] at hm ⊢; omega),
            show st + RATE_256 + (m - 136) = st + m by simp only [RATE_256]; omega]
    simpa [Nat.zero_add] using haux (padShake RATE_256 msg) (blockCount RATE_256 msg.size) 0 k hlt
  · rw [EthLib.Base.byteAtOrZero_of_size_le (Nat.le_of_not_lt hk),
      EthLib.Base.byteAtOrZero_of_size_le (hsz ▸ Nat.le_of_not_lt hk)]

/-- Distinct messages have distinct SHAKE256 block paddings. -/
theorem spongePad320_injective : Function.Injective spongePad320 := by
  intro m₁ m₂ h
  apply padShake_injective (rate := RATE_256) (by decide)
  rw [← spongeBlocksBytes_map_reblock, ← spongeBlocksBytes_map_reblock, h]

/-- The SHAKE256 padding (`M || 1111 || pad10*1`) into sponge blocks of 136 bytes. -/
def shakePadding : Padding ByteArray (BitVec 320 × BitVec 768) where
  pad := spongePad320
  pad_injective := spongePad320_injective
  pad_ne_nil msg := by
    rw [ne_eq, ← List.length_eq_zero_iff, length_spongePad320]
    exact Nat.ne_of_gt (one_le_keccak256Cost msg)

/-- A message costs one permutation call for each block of its SHAKE256 padding. -/
theorem shakePadding_length : (fun m => (shakePadding.pad m).length) = keccak256Cost :=
  funext length_spongePad320

/-! ## The 320-bit digest bijection -/

/-- Five lanes are their 320 bits. -/
def lanesBits5Equiv : UInt64 × UInt64 × UInt64 × UInt64 × UInt64 ≃ BitVec 320 where
  toFun w := lanesBits5 w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2
  invFun v := (laneOfBits v 0, laneOfBits v 1, laneOfBits v 2, laneOfBits v 3, laneOfBits v 4)
  left_inv w := by
    obtain ⟨h0, h1, h2, h3, h4⟩ := lanesBits5_inj.mp (lanesBits5_laneOfBits
      (lanesBits5 w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2))
    exact Prod.ext h0 (Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4)))
  right_inv := lanesBits5_laneOfBits

/-- Five 64-bit lanes as 40 little-endian bytes. -/
def lanes5Bytes (w : UInt64 × UInt64 × UInt64 × UInt64 × UInt64) : Vector UInt8 DIGEST_LEN_320 :=
  let b (v : UInt64) (j : UInt64) : UInt8 := (v >>> (8 * j)).toUInt8
  #v[b w.1 0, b w.1 1, b w.1 2, b w.1 3, b w.1 4, b w.1 5, b w.1 6, b w.1 7,
     b w.2.1 0, b w.2.1 1, b w.2.1 2, b w.2.1 3, b w.2.1 4, b w.2.1 5, b w.2.1 6, b w.2.1 7,
     b w.2.2.1 0, b w.2.2.1 1, b w.2.2.1 2, b w.2.2.1 3,
     b w.2.2.1 4, b w.2.2.1 5, b w.2.2.1 6, b w.2.2.1 7,
     b w.2.2.2.1 0, b w.2.2.2.1 1, b w.2.2.2.1 2, b w.2.2.2.1 3,
     b w.2.2.2.1 4, b w.2.2.2.1 5, b w.2.2.2.1 6, b w.2.2.2.1 7,
     b w.2.2.2.2 0, b w.2.2.2.2 1, b w.2.2.2.2 2, b w.2.2.2.2 3,
     b w.2.2.2.2 4, b w.2.2.2.2 5, b w.2.2.2.2 6, b w.2.2.2.2 7]

private theorem getLsbD_byteSlice (v : UInt64) (k i : Nat) (hk : k < 8) (hi : i < 64) :
    (((v >>> UInt64.ofNat (8 * k)).toUInt8).toUInt64 <<< UInt64.ofNat (8 * k)).toBitVec.getLsbD i =
      (decide (8 * k ≤ i ∧ i < 8 * k + 8) && v.toBitVec.getLsbD i) := by
  have hmod : ((UInt64.ofNat (8 * k)).toBitVec % 64).toNat = 8 * k := by
    simp [Nat.mod_eq_of_lt (show 8 * k < 64 by omega)]
  rw [UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq', BitVec.getLsbD_shiftLeft, hmod,
    UInt8.toBitVec_toUInt64, BitVec.getLsbD_setWidth,
    UInt64.toBitVec_toUInt8, BitVec.getLsbD_setWidth,
    UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight, hmod]
  by_cases h1 : 8 * k ≤ i
  · by_cases h2 : i < 8 * k + 8
    · simp [hi, h1, h2, show ¬(i < 8 * k) by omega, show i - 8 * k < 64 by omega,
        show i - 8 * k < 8 by omega, show 8 * k + (i - 8 * k) = i by omega]
    · simp [h1, h2, show ¬(i - 8 * k < 8) by omega]
  · simp [h1, show i < 8 * k by omega]

private theorem lane_reconstruct (v : UInt64) :
    ((v >>> 0).toUInt8).toUInt64 |||
    ((v >>> 8).toUInt8).toUInt64 <<< 8 |||
    ((v >>> 16).toUInt8).toUInt64 <<< 16 |||
    ((v >>> 24).toUInt8).toUInt64 <<< 24 |||
    ((v >>> 32).toUInt8).toUInt64 <<< 32 |||
    ((v >>> 40).toUInt8).toUInt64 <<< 40 |||
    ((v >>> 48).toUInt8).toUInt64 <<< 48 |||
    ((v >>> 56).toUInt8).toUInt64 <<< 56 = v := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h0 : ((v >>> 0).toUInt8).toUInt64.toBitVec.getLsbD i =
      (decide (0 ≤ i ∧ i < 8) && v.toBitVec.getLsbD i) := by
    simpa using getLsbD_byteSlice v 0 i (by omega) hi
  have h1 := getLsbD_byteSlice v 1 i (by omega) hi
  have h2 := getLsbD_byteSlice v 2 i (by omega) hi
  have h3 := getLsbD_byteSlice v 3 i (by omega) hi
  have h4 := getLsbD_byteSlice v 4 i (by omega) hi
  have h5 := getLsbD_byteSlice v 5 i (by omega) hi
  have h6 := getLsbD_byteSlice v 6 i (by omega) hi
  have h7 := getLsbD_byteSlice v 7 i (by omega) hi
  change ((((v >>> 0).toUInt8).toUInt64 |||
    ((v >>> UInt64.ofNat (8 * 1)).toUInt8).toUInt64 <<< UInt64.ofNat (8 * 1) |||
    ((v >>> UInt64.ofNat (8 * 2)).toUInt8).toUInt64 <<< UInt64.ofNat (8 * 2) |||
    ((v >>> UInt64.ofNat (8 * 3)).toUInt8).toUInt64 <<< UInt64.ofNat (8 * 3) |||
    ((v >>> UInt64.ofNat (8 * 4)).toUInt8).toUInt64 <<< UInt64.ofNat (8 * 4) |||
    ((v >>> UInt64.ofNat (8 * 5)).toUInt8).toUInt64 <<< UInt64.ofNat (8 * 5) |||
    ((v >>> UInt64.ofNat (8 * 6)).toUInt8).toUInt64 <<< UInt64.ofNat (8 * 6) |||
    ((v >>> UInt64.ofNat (8 * 7)).toUInt8).toUInt64 <<< UInt64.ofNat (8 * 7)).toBitVec).getLsbD i =
    v.toBitVec.getLsbD i
  simp only [UInt64.toBitVec_or, BitVec.getLsbD_or, h0, h1, h2, h3, h4, h5, h6, h7]
  by_cases c0 : i < 8
  · simp [show ¬(8 ≤ i) by omega, show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega,
      show ¬(32 ≤ i) by omega, show ¬(40 ≤ i) by omega, show ¬(48 ≤ i) by omega,
      show ¬(56 ≤ i) by omega, c0]
  · by_cases c1 : i < 16
    · simp [c0, c1, show 8 ≤ i by omega, show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega,
        show ¬(32 ≤ i) by omega, show ¬(40 ≤ i) by omega, show ¬(48 ≤ i) by omega,
        show ¬(56 ≤ i) by omega]
    · by_cases c2 : i < 24
      · simp [c0, c1, c2, show 16 ≤ i by omega, show ¬(24 ≤ i) by omega,
          show ¬(32 ≤ i) by omega, show ¬(40 ≤ i) by omega, show ¬(48 ≤ i) by omega,
          show ¬(56 ≤ i) by omega]
      · by_cases c3 : i < 32
        · simp [c0, c1, c2, c3, show 24 ≤ i by omega, show ¬(32 ≤ i) by omega,
            show ¬(40 ≤ i) by omega, show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega]
        · by_cases c4 : i < 40
          · simp [c0, c1, c2, c3, c4, show 32 ≤ i by omega, show ¬(40 ≤ i) by omega,
              show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega]
          · by_cases c5 : i < 48
            · simp [c0, c1, c2, c3, c4, c5, show 40 ≤ i by omega, show ¬(48 ≤ i) by omega,
                show ¬(56 ≤ i) by omega]
            · by_cases c6 : i < 56
              · simp [c0, c1, c2, c3, c4, c5, c6, show 48 ≤ i by omega, show ¬(56 ≤ i) by omega]
              · simp [c0, c1, c2, c3, c4, c5, c6, show 56 ≤ i by omega, hi]

/-- Reading five lanes from `lanes5Bytes w` recovers `w`. -/
theorem vecLane40_lanes5Bytes (w : UInt64 × UInt64 × UInt64 × UInt64 × UInt64) :
    (vecLane40 (lanes5Bytes w) ⟨0, by decide⟩, vecLane40 (lanes5Bytes w) ⟨1, by decide⟩,
     vecLane40 (lanes5Bytes w) ⟨2, by decide⟩, vecLane40 (lanes5Bytes w) ⟨3, by decide⟩,
     vecLane40 (lanes5Bytes w) ⟨4, by decide⟩) = w := by
  obtain ⟨w0, w1, w2, w3, w4⟩ := w
  exact Prod.ext (lane_reconstruct w0) (Prod.ext (lane_reconstruct w1)
    (Prod.ext (lane_reconstruct w2) (Prod.ext (lane_reconstruct w3) (lane_reconstruct w4))))

private theorem shift_byte_extract (b : UInt8) (m1 m2 : Nat) (hm1 : m1 < 8) (hm2 : m2 < 8) :
    ((b.toUInt64 <<< UInt64.ofNat (8 * m1)) >>> UInt64.ofNat (8 * m2)).toUInt8 =
      if m1 = m2 then b else 0 := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hmod1 : ((UInt64.ofNat (8 * m1)).toBitVec % 64).toNat = 8 * m1 := by
    simp [Nat.mod_eq_of_lt (show 8 * m1 < 64 by omega)]
  have hmod2 : ((UInt64.ofNat (8 * m2)).toBitVec % 64).toNat = 8 * m2 := by
    simp [Nat.mod_eq_of_lt (show 8 * m2 < 64 by omega)]
  rw [UInt64.toBitVec_toUInt8, BitVec.getLsbD_setWidth,
    UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight, hmod2,
    UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq', BitVec.getLsbD_shiftLeft, hmod1,
    UInt8.toBitVec_toUInt64, BitVec.getLsbD_setWidth]
  by_cases heq : m1 = m2
  · subst heq
    simp [hi, show i < 64 by omega, show 8 * m1 + i < 64 by omega,
      show ¬(8 * m1 + i < 8 * m1) by omega]
  · simp only [heq, ↓reduceIte, UInt8.toBitVec_ofNat, BitVec.getLsbD_zero]
    by_cases hlt : 8 * m2 + i < 8 * m1
    · simp [hlt]
    · simp [hlt]
      intro _ _ _
      exact BitVec.getLsbD_of_ge b.toBitVec (8 * m2 + i - 8 * m1) (by omega)

private theorem byte_of_pack8_at (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) (j : Fin 8) :
    let w := b0.toUInt64 ||| b1.toUInt64 <<< 8 ||| b2.toUInt64 <<< 16 ||| b3.toUInt64 <<< 24 |||
      b4.toUInt64 <<< 32 ||| b5.toUInt64 <<< 40 ||| b6.toUInt64 <<< 48 ||| b7.toUInt64 <<< 56
    (w >>> UInt64.ofNat (8 * j.val)).toUInt8 =
      match j.val with
      | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | 6 => b6 | _ => b7 := by
  dsimp only
  simp only [UInt64.shiftRight_or, UInt64.toUInt8_or]
  have e0 : (b0.toUInt64 >>> UInt64.ofNat (8 * j.val)).toUInt8 = if 0 = j.val then b0 else 0 := by
    simpa using shift_byte_extract b0 0 j.val (by omega) j.isLt
  have e1 := shift_byte_extract b1 1 j.val (by omega) j.isLt
  have e2 := shift_byte_extract b2 2 j.val (by omega) j.isLt
  have e3 := shift_byte_extract b3 3 j.val (by omega) j.isLt
  have e4 := shift_byte_extract b4 4 j.val (by omega) j.isLt
  have e5 := shift_byte_extract b5 5 j.val (by omega) j.isLt
  have e6 := shift_byte_extract b6 6 j.val (by omega) j.isLt
  have e7 := shift_byte_extract b7 7 j.val (by omega) j.isLt
  change (b0.toUInt64 >>> UInt64.ofNat (8 * j.val)).toUInt8 |||
    ((b1.toUInt64 <<< UInt64.ofNat (8 * 1)) >>> UInt64.ofNat (8 * j.val)).toUInt8 |||
    ((b2.toUInt64 <<< UInt64.ofNat (8 * 2)) >>> UInt64.ofNat (8 * j.val)).toUInt8 |||
    ((b3.toUInt64 <<< UInt64.ofNat (8 * 3)) >>> UInt64.ofNat (8 * j.val)).toUInt8 |||
    ((b4.toUInt64 <<< UInt64.ofNat (8 * 4)) >>> UInt64.ofNat (8 * j.val)).toUInt8 |||
    ((b5.toUInt64 <<< UInt64.ofNat (8 * 5)) >>> UInt64.ofNat (8 * j.val)).toUInt8 |||
    ((b6.toUInt64 <<< UInt64.ofNat (8 * 6)) >>> UInt64.ofNat (8 * j.val)).toUInt8 |||
    ((b7.toUInt64 <<< UInt64.ofNat (8 * 7)) >>> UInt64.ofNat (8 * j.val)).toUInt8 = _
  rw [e0, e1, e2, e3, e4, e5, e6, e7]
  fin_cases j <;> simp

private theorem byte_of_vecLane40 (v : Vector UInt8 DIGEST_LEN_320) (k : Fin 5) (j : Fin 8) :
    (vecLane40 v k >>> UInt64.ofNat (8 * j.val)).toUInt8 =
      v[8 * k.val + j.val]'(by unfold DIGEST_LEN_320; omega) := by
  unfold vecLane40
  rw [byte_of_pack8_at]
  fin_cases j <;> rfl

/-- Converting the five lanes of a 40-byte vector back to bytes recovers the vector. -/
theorem lanes5Bytes_vecLane40 (v : Vector UInt8 DIGEST_LEN_320) :
    lanes5Bytes (vecLane40 v ⟨0, by decide⟩, vecLane40 v ⟨1, by decide⟩,
      vecLane40 v ⟨2, by decide⟩, vecLane40 v ⟨3, by decide⟩,
      vecLane40 v ⟨4, by decide⟩) = v := by
  apply Vector.ext
  intro i hi
  have hi40 : i < 40 := hi
  have hk : i / 8 < 5 := by omega
  have hj : i % 8 < 8 := by omega
  have hbyte := byte_of_vecLane40 v ⟨i / 8, hk⟩ ⟨i % 8, hj⟩
  have hidx : 8 * (i / 8) + i % 8 = i := by omega
  have helem : (lanes5Bytes (vecLane40 v ⟨0, by decide⟩, vecLane40 v ⟨1, by decide⟩,
      vecLane40 v ⟨2, by decide⟩, vecLane40 v ⟨3, by decide⟩,
      vecLane40 v ⟨4, by decide⟩))[i]'hi =
      (vecLane40 v ⟨i / 8, hk⟩ >>> UInt64.ofNat (8 * (i % 8))).toUInt8 := by
    interval_cases i <;> rfl
  rw [helem, hbyte]
  congr 1

/-- Bijection between five 64-bit lanes and 40 bytes. -/
def lanes5BytesEquiv :
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 ≃ Vector UInt8 DIGEST_LEN_320 where
  toFun := lanes5Bytes
  invFun v := (vecLane40 v ⟨0, by decide⟩, vecLane40 v ⟨1, by decide⟩,
    vecLane40 v ⟨2, by decide⟩, vecLane40 v ⟨3, by decide⟩, vecLane40 v ⟨4, by decide⟩)
  left_inv := vecLane40_lanes5Bytes
  right_inv := lanes5Bytes_vecLane40

/-- The digest part of the SHAKE256/320 sponge state, as 40 bytes. -/
def digest320Equiv : BitVec 320 ≃ Vector UInt8 DIGEST_LEN_320 :=
  lanesBits5Equiv.symm.trans lanes5BytesEquiv

/-- The 320-bit squeeze of a state is the image of its digest part. -/
theorem squeeze320_eq_digest320Equiv_out (S : State) :
    squeeze320 S = digest320Equiv (spongeEquiv320 S).out := by
  simp only [digest320Equiv, Equiv.trans_apply, spongeEquiv320, Equiv.coe_fn_mk, toSpongeState320,
    SpongeState.out]
  rw [show lanesBits5 S.a0 S.a1 S.a2 S.a3 S.a4 =
      lanesBits5Equiv (S.a0, S.a1, S.a2, S.a3, S.a4) from rfl, Equiv.symm_apply_apply]
  rfl

/-! ## The deployed SHAKE256/320 sponge is the abstract sponge -/

/-- SHAKE256/320 over a monadic state permutation `f`. -/
def shake256_320With {m : Type → Type} [Monad m] (f : State → m State) (msg : ByteArray) :
    m (Vector UInt8 DIGEST_LEN_320) :=
  squeeze320 <$> Internal.spongeAbsorb f RATE_256 0x1F msg.size (Internal.laneAt msg)

/-- SHAKE256/320 over a state map `π`. -/
abbrev shake256_320Over (π : State → State) (msg : ByteArray) : Vector UInt8 DIGEST_LEN_320 :=
  Id.run (shake256_320With (fun S => pure (π S)) msg)

/-- Over `keccakF`, `shake256_320Over` matches `shake256 msg 40`. -/
theorem shake256_320Over_keccakF (msg : ByteArray) :
    (⟨(shake256_320Over keccakF msg).toArray⟩ : ByteArray) = shake256 msg 40 := by
  unfold shake256_320Over shake256_320With shake256
  rw [Id.run_map]
  exact squeeze320_eq_squeezeBytes _

private theorem absorbBlock_padShake_last (S : State) (msg : ByteArray) :
    Internal.xorBlockByte RATE_256
      (Internal.absorbBlock RATE_256 S (Internal.laneAt (pad RATE_256 msg))
        (RATE_256 * (blockCount RATE_256 msg.size - 1)))
      (msg.size % RATE_256) 0x1E =
    Internal.absorbBlock RATE_256 S (Internal.laneAt (padShake RATE_256 msg))
      (RATE_256 * (blockCount RATE_256 msg.size - 1)) := by
  have hst : RATE_256 * (blockCount RATE_256 msg.size - 1) + msg.size % RATE_256 = msg.size := by
    unfold blockCount
    simp only [Nat.add_sub_cancel]
    exact Nat.div_add_mod msg.size RATE_256
  apply State.ext_lane
  intro x y
  by_cases hlt : x.val + 5 * y.val < 17
  · have hlane_eq : ∀ (a b : UInt64),
        (∀ j : Fin 8, (a >>> UInt64.ofNat (8 * j.val)).toUInt8 =
          (b >>> UInt64.ofNat (8 * j.val)).toUInt8) → a = b := by
      intro a b hb
      apply UInt64.eq_of_toBitVec_eq
      apply BitVec.eq_of_getLsbD_eq
      intro bit hbit
      have hq : bit / 8 < 8 := by omega
      have hbj := congrArg (fun u : UInt8 => u.toBitVec.getLsbD (bit % 8)) (hb ⟨bit / 8, hq⟩)
      have hlt8 : bit % 8 < 8 := by omega
      have heq : 8 * (bit / 8) % 64 + bit % 8 = bit := by omega
      simpa [UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, hlt8, heq] using hbj
    have hbp : msg.size % RATE_256 < RATE_256 := Nat.mod_lt _ (by decide)
    have hxor : (Internal.xorBlockByte RATE_256
        (Internal.absorbBlock RATE_256 S (Internal.laneAt (pad RATE_256 msg))
          (RATE_256 * (blockCount RATE_256 msg.size - 1)))
        (msg.size % RATE_256) 0x1E).lane x y =
      if x.val + 5 * y.val = (msg.size % RATE_256) / 8 then
        (Internal.absorbBlock RATE_256 S (Internal.laneAt (pad RATE_256 msg))
          (RATE_256 * (blockCount RATE_256 msg.size - 1))).lane x y ^^^
          ((0x1E : UInt8).toUInt64 <<< UInt64.ofNat (8 * ((msg.size % RATE_256) % 8)))
      else
        (Internal.absorbBlock RATE_256 S (Internal.laneAt (pad RATE_256 msg))
          (RATE_256 * (blockCount RATE_256 msg.size - 1))).lane x y := by
      unfold Internal.xorBlockByte
      split
      · have heq1 : ∀ T : State, T.lane x y = T.get ⟨x.val + 5 * y.val, by omega⟩ := by
          intro T; fin_cases x <;> fin_cases y <;> rfl
        rw [heq1, heq1, State.get_xorLane]
      · unfold RATE_256 at *; omega
    rw [hxor, Internal.absorbBlock_lane, Internal.absorbBlock_lane]
    have hbl : ∀ (p : ByteArray),
        Internal.blockLane RATE_256 (Internal.laneAt p)
          (RATE_256 * (blockCount RATE_256 msg.size - 1)) (x.val + 5 * y.val) =
        Internal.laneAt p (RATE_256 * (blockCount RATE_256 msg.size - 1) +
          8 * (x.val + 5 * y.val)) := by
      intro p
      unfold Internal.blockLane
      have hr : 8 * (x.val + 5 * y.val) + 8 ≤ RATE_256 := by unfold RATE_256; omega
      simp [hr]
    rw [hbl, hbl]
    split
    · rename_i hdiv
      rw [UInt64.xor_assoc]
      apply congrArg (S.lane x y ^^^ ·)
      apply hlane_eq
      intro j
      rw [UInt64.shiftRight_xor, UInt64.toUInt8_xor]
      have hsh : ∀ p : ByteArray,
          (Internal.laneAt p (RATE_256 * (blockCount RATE_256 msg.size - 1) +
            8 * (x.val + 5 * y.val)) >>> UInt64.ofNat (8 * j.val)).toUInt8 =
          byteAtOrZero p (RATE_256 * (blockCount RATE_256 msg.size - 1) +
            8 * (x.val + 5 * y.val) + j.val) := by
        intro p
        have h1 : (Internal.laneAt p (RATE_256 * (blockCount RATE_256 msg.size - 1) +
            8 * (x.val + 5 * y.val)) >>> UInt64.ofNat (8 * j.val)).toUInt8 =
            (Internal.bytesOfLane (Internal.laneAt p
              (RATE_256 * (blockCount RATE_256 msg.size - 1) + 8 * (x.val + 5 * y.val)))).getD
              j.val 0 := by
          fin_cases j <;> rfl
        rw [h1, getD_bytesOfLane_laneAt _ _ _ j.isLt]
      rw [hsh, hsh, byteAtOrZero_padShake (by decide),
        shift_byte_extract 0x1E ((msg.size % RATE_256) % 8) j.val
          (Nat.mod_lt _ (by decide)) j.isLt]
      by_cases hjeq : (msg.size % RATE_256) % 8 = j.val
      · have hpos : RATE_256 * (blockCount RATE_256 msg.size - 1) +
            8 * (x.val + 5 * y.val) + j.val = msg.size := by omega
        simp only [hjeq, hpos, ↓reduceIte]
      · have hpos : RATE_256 * (blockCount RATE_256 msg.size - 1) +
            8 * (x.val + 5 * y.val) + j.val ≠ msg.size := by omega
        simp only [hjeq, hpos, ↓reduceIte, UInt8.xor_zero]
    · rename_i hdiv
      apply congrArg (S.lane x y ^^^ ·)
      apply laneAt_congr
      intro i hi
      rw [byteAtOrZero_padShake (by decide)]
      have hpos : RATE_256 * (blockCount RATE_256 msg.size - 1) +
          8 * (x.val + 5 * y.val) + i ≠ msg.size := by omega
      simp [hpos]
  · have hbp : msg.size % RATE_256 < RATE_256 := Nat.mod_lt _ (by decide)
    have hxor : (Internal.xorBlockByte RATE_256
        (Internal.absorbBlock RATE_256 S (Internal.laneAt (pad RATE_256 msg))
          (RATE_256 * (blockCount RATE_256 msg.size - 1)))
        (msg.size % RATE_256) 0x1E).lane x y =
      (Internal.absorbBlock RATE_256 S (Internal.laneAt (pad RATE_256 msg))
        (RATE_256 * (blockCount RATE_256 msg.size - 1))).lane x y := by
      unfold Internal.xorBlockByte
      split
      · have heq1 : ∀ T : State, T.lane x y = T.get ⟨x.val + 5 * y.val, by omega⟩ := by
          intro T; fin_cases x <;> fin_cases y <;> rfl
        rw [heq1, heq1, State.get_xorLane]
        have hneq : x.val + 5 * y.val ≠ (msg.size % RATE_256) / 8 := by unfold RATE_256 at *; omega
        simp [hneq]
      · rfl
    rw [hxor, Internal.absorbBlock_lane, Internal.absorbBlock_lane]
    unfold Internal.blockLane
    have hnot : ¬8 * (x.val + 5 * y.val) + 8 ≤ RATE_256 := by unfold RATE_256; omega
    simp [hnot]

/-- SHAKE256 absorption over any monadic permutation equals absorbing `padShake RATE_256 msg`. -/
theorem shakeSpongeAbsorb_eq {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : State → m State) (msg : ByteArray) :
    Internal.spongeAbsorb f RATE_256 0x1F msg.size (Internal.laneAt msg) =
      Internal.absorbBlocks f RATE_256 (Internal.laneAt (padShake RATE_256 msg))
        (blockCount RATE_256 msg.size) 0 State.zero := by
  have hcount : blockCount RATE_256 msg.size = (blockCount RATE_256 msg.size - 1) + 1 := by
    have := one_le_keccak256Cost msg
    unfold keccak256Cost at this
    omega
  rw [Internal.spongeAbsorb, stateBeforeLastPermutation_suffix,
    stateBeforeLastPermutation_eq_pad f RATE_256 msg, Functor.map_map, bind_map_left]
  have hearlier : Internal.absorbBlocks f RATE_256 (Internal.laneAt (pad RATE_256 msg))
      (blockCount RATE_256 msg.size - 1) 0 State.zero =
      Internal.absorbBlocks f RATE_256 (Internal.laneAt (padShake RATE_256 msg))
      (blockCount RATE_256 msg.size - 1) 0 State.zero := by
    apply absorbBlocks_congr_read f (rate := RATE_256) (by decide)
    intro i hi hdvd
    obtain ⟨q, rfl⟩ := hdvd
    apply laneAt_congr
    intro j hj
    rw [byteAtOrZero_padShake (by decide)]
    have hne : 0 + 8 * q + j ≠ msg.size := by
      unfold blockCount RATE_256 at hi
      have := Nat.mul_div_le msg.size 136
      omega
    simp only [hne, ↓reduceIte]
  rw [hearlier]
  conv_rhs => rw [hcount, absorbBlocks_add]
  simp only [Nat.zero_add, Internal.absorbBlocks, bind_pure]
  refine congrArg _ (funext fun S => ?_)
  exact congrArg f (absorbBlock_padShake_last S msg)

/-- **SHAKE256/320 over any map of states in a lawful monad is the abstract sponge over it.** -/
theorem shake256_320With_eq_sponge {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : State → m State) (msg : ByteArray) :
    shake256_320With f msg =
      digest320Equiv <$> sponge shakePadding ((0, 0), 0)
        (fun x => spongeEquiv320 <$> f (spongeEquiv320.symm x)) msg := by
  rw [shake256_320With, shakeSpongeAbsorb_eq]
  have squeeze : squeeze320 = digest320Equiv ∘ SpongeState.out ∘ spongeEquiv320 :=
    funext squeeze320_eq_digest320Equiv_out
  rw [squeeze, ← Function.comp_assoc, comp_map, spongeEquiv320_absorbBlocks, spongeEquiv320_zero,
    sponge, Functor.map_map]
  simp only [Nat.zero_add]
  rfl

/-- **The deployed SHAKE256/320 over any permutation is the abstract sponge.** -/
theorem shake256_320With_eq_spongeHash (π : State → State) (msg : ByteArray) :
    Id.run (shake256_320With (fun S => pure (π S)) msg) =
      digest320Equiv (spongeHash shakePadding ((0, 0), 0)
        (fun x => spongeEquiv320 (π (spongeEquiv320.symm x))) msg) :=
  congrArg Id.run (shake256_320With_eq_sponge (m := Id) (fun S => pure (π S)) msg)

/-- SHAKE256/320 over a map of states is the sponge over it, read on states and bytes. -/
theorem shake256_320Over_eq_spongeHash :
    shake256_320Over = fun π msg => digest320Equiv (spongeHash shakePadding ((0, 0), 0)
      (fun a => spongeEquiv320.symm.symm (π (spongeEquiv320.symm a))) msg) :=
  funext fun π => funext fun msg => shake256_320With_eq_spongeHash π msg

/-! ## Tight indifferentiability bound -/

set_option exponentiation.threshold 1600 in
/-- The birthday coefficient fits: `2^-1600 + 2^-1280 + 2^-512 * 2^-1088 ≤ 2^-1024`. -/
private theorem shake256_320_coef_le :
    (1 / 2 ^ 1600 + (1 : ℝ) / 2 ^ 1280) + 1 / ((2 : ℝ) ^ 512 * 2 ^ 1088) ≤
      1 / ((2 : ℝ) ^ 512) ^ 2 := by
  have hsq : ((2 : ℝ) ^ 512) ^ 2 = 2 ^ 1024 := by rw [← pow_mul]
  rw [hsq]
  have h1 : (1 : ℝ) / 2 ^ 1600 ≤ 1 / 2 ^ 1024 * (1 / 4) := by
    rw [one_div_mul_one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have : (2 : ℝ) ^ 1024 * 4 = 2 ^ 1026 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]
    rw [this]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 : (1 : ℝ) / 2 ^ 1280 ≤ 1 / 2 ^ 1024 * (1 / 4) := by
    rw [one_div_mul_one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have : (2 : ℝ) ^ 1024 * 4 = 2 ^ 1026 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]
    rw [this]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 : (1 : ℝ) / ((2 : ℝ) ^ 512 * 2 ^ 1088) = 1 / 2 ^ 1600 := by
    rw [← pow_add]
  have hpos : (0 : ℝ) < 1 / 2 ^ 1024 := by positivity
  linarith

private theorem shake256_320_num_le (N : ℕ) :
    ((N.choose 2 : ℕ) : ℝ≥0∞) / 2 ^ 1600 + ((N.choose 2 : ℕ) : ℝ≥0∞) / 2 ^ 1280 +
      capPot (2 ^ 512) 1 N ≤ spongeBound 1088 512 N := by
  set X : ℝ := 1 / 2 ^ 1600 + (1 : ℝ) / 2 ^ 1280 with hXdef
  have hX0 : 0 ≤ X := by positivity
  have ha1 : (1 : ℝ) ≤ 2 ^ 512 := one_le_pow₀ (by norm_num)
  have hb1 : (1 : ℝ) ≤ 2 ^ 1088 := one_le_pow₀ (by norm_num)
  have hcore :=
    mul_choose_add_one_sub_capProd_le (2 ^ 512) (2 ^ 1088) X ha1 hb1 shake256_320_coef_le N
  have hc0 : (0 : ℝ) ≤ 1 - capProd (2 ^ 512) 1 N := by
    linarith [capProd_le_one (a := 2 ^ 512) (by positivity) 1 N]
  have hL : ENNReal.ofReal (X * (N.choose 2 : ℕ) + (1 - capProd (2 ^ 512) 1 N)) =
      ((N.choose 2 : ℕ) : ℝ≥0∞) / 2 ^ 1600 + ((N.choose 2 : ℕ) : ℝ≥0∞) / 2 ^ 1280 +
        capPot (2 ^ 512) 1 N := by
    have e : X * (N.choose 2 : ℕ) + (1 - capProd (2 ^ 512) 1 N) =
        ((N.choose 2 : ℕ) : ℝ) / 2 ^ 1600 + ((N.choose 2 : ℕ) : ℝ) / 2 ^ 1280 +
          (1 - capProd (2 ^ 512) 1 N) := by
      rw [hXdef]
      generalize (2 : ℝ) ^ 1600 = A
      generalize (2 : ℝ) ^ 1280 = B
      ring
    rw [e, ENNReal.ofReal_add (by positivity) hc0,
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    rfl
  have hS : spongeBound 1088 512 N = ENNReal.ofReal
      (((1 - 1 / 2 ^ 1088) * (N : ℝ) ^ 2 + (1 + 1 / 2 ^ 1088) * N) / (2 * 2 ^ 512)) := by
    rw [spongeBound_eq_ofReal, inv_pow, ← one_div, pow_succ (2 : ℝ) 512,
      mul_comm ((2 : ℝ) ^ 512) 2]
  rw [← hL, hS]
  exact ENNReal.ofReal_le_ofReal hcore

/-- **The product sponge bound of SHAKE256/320 is below the closed form of Bertoni et al.** -/
theorem spongeTightBound_shake256_320_le (N : ℕ) :
    spongeTightBound (2 ^ 1600) (2 ^ 512) (2 ^ 768 * 2 ^ 512) N ≤ spongeBound 1088 512 N := by
  have h := shake256_320_num_le N
  unfold spongeTightBound
  have e1 : ((2 ^ 1600 : ℕ) : ℝ≥0∞) = 2 ^ 1600 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  have e2 : ((2 ^ 512 : ℕ) : ℝ) = 2 ^ 512 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  have e3 : ((2 ^ 768 * 2 ^ 512 : ℕ) : ℝ≥0∞) = 2 ^ 1280 := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
  rw [e1, e2, e3, add_comm (capPot (2 ^ 512) 1 N), ← add_assoc]
  exact h

/-- **Indifferentiability of the abstract sponge carries to SHAKE256/320**, with the same bound. -/
theorem shake256_320_indifferentiable_of_spongeHash {ε : ℕ → ℝ≥0∞}
    (h : Indifferentiable (spongeHash shakePadding (((0, 0), 0) : SpongeState320))
      (fun m => (shakePadding.pad m).length) ε) :
    Indifferentiable (fun π msg => Id.run (shake256_320With (fun S => pure (π S)) msg))
      keccak256Cost ε := by
  have h' := (h.relabel_state spongeEquiv320.symm).relabel_digest digest320Equiv
  rw [← shake256_320Over_eq_spongeHash, shakePadding_length] at h'
  exact h'

/-- **SHAKE256/320 is indifferentiable from a random oracle with the tight sponge bound.** -/
theorem shake256_320_indifferentiable_spongeTightBound :
    Indifferentiable (fun π msg => Id.run (shake256_320With (fun S => pure (π S)) msg))
      keccak256Cost (spongeTightBound (2 ^ 1600) (2 ^ 512) (2 ^ 768 * 2 ^ 512)) := by
  have h := shake256_320_indifferentiable_of_spongeHash
    (indifferentiable_spongeHash_tight shakePadding ((0, 0), 0))
  rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, Fintype.card_eq_nat_card,
    natCard_spongeState320, natCard_bitVec512, Nat.card_prod, natCard_bitVec 768,
    natCard_bitVec512] at h
  exact h

/-- **SHAKE256/320 behaves as a random oracle**, over a uniform permutation.

Its bound is the closed form of Bertoni et al., equation (6), with `r = 1088` and `c = 512`. -/
theorem shake256_320Indifferentiable :
    Indifferentiable (fun π msg => Id.run (shake256_320With (fun S => pure (π S)) msg))
      keccak256Cost (spongeBound 1088 512) :=
  shake256_320_indifferentiable_spongeTightBound.mono spongeTightBound_shake256_320_le

/-- **A random-oracle bound on SHAKE256/320 holds over a uniform permutation.**

A game of cost at most `N` wins with chance at most `δ` plus the closed form of Bertoni et al. -/
theorem shake256_320_realProb_le_spongeBound
    {game : OracleComp (GameSpec State ByteArray (Vector UInt8 DIGEST_LEN_320)) Bool} {N : ℕ}
    (hN : WithinCost keccak256Cost game N) {δ : ℝ≥0∞}
    (hδ : ∀ (σ : Type) (s₀ : σ) (S : QueryImpl (PermSpec State)
      (StateT σ (OracleComp (RomSpec ByteArray (Vector UInt8 DIGEST_LEN_320))))),
      AsksOnce S → romProb (romGame S s₀ game) ≤ δ) :
    realProb (fun π msg => Id.run (shake256_320With (fun S => pure (π S)) msg)) game ≤
      δ + spongeBound 1088 512 N :=
  realProb_le_of_romProb_le shake256_320Indifferentiable hN hδ

end EthLib.Cryptography.Hash.Keccak
