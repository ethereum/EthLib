module

public import EthLib.Cryptography.Proofs.Hash.Keccak.BitsPermutation
public import EthLib.Cryptography.Proofs.Hash.Keccak.Lanes
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import EthLib.Base.Proofs.List

/-!
# Proofs: the Keccak sponge on bytes and on bits

The Keccak implementation pads, absorbs and squeezes byte strings.

The bit model pads, absorbs and squeezes lists of bits.

FIPS 202 Appendix B.1 orders the bits of each byte from least significant to most significant.

This file proves that the two sponges agree in that order for one squeezed block.

FIPS 202 §4 defines the sponge only for rates below 200 bytes, which include those of both hashes.

Keccak-256 and Keccak-512 therefore equal their bit models on every message.
-/

@[expose] public section

namespace EthLib.Cryptography.Models.KeccakBits

open EthLib.Cryptography.Hash

/-! ## Bytes as bits -/

/-- Every byte gives eight bits. -/
theorem byteBits_length (byte : UInt8) : (byteBits byte).length = 8 := by
  simp [byteBits]

/-- A list of bytes gives eight bits for each byte. -/
theorem byteListBits_length (bs : List UInt8) :
    (bs.flatMap byteBits).length = 8 * bs.length :=
  EthLib.Base.length_flatMap_eq_mul fun b _ => byteBits_length b

/-- A byte string gives eight bits for each byte. -/
theorem messageBits_length (msg : ByteArray) : (messageBits msg).length = 8 * msg.size := by
  simpa only [messageBits, Array.length_toList, ByteArray.size] using
    byteListBits_length msg.data.toList

/-- Bit `i` of a list of bytes is bit `i % 8` of byte `i / 8`. -/
theorem byteListBits_get (bs : List UInt8) (i : Nat) (h : i < 8 * bs.length) :
    (bs.flatMap byteBits)[i]'(by rw [byteListBits_length]; exact h) =
      (bs[i / 8]'(by omega)).toNat.testBit (i % 8) := by
  have bit : i % 8 < 8 := Nat.mod_lt i (by decide)
  have read := EthLib.Base.getElem?_flatMap_mul_add bit (xs := bs)
    (fun b _ => byteBits_length b) (i / 8)
  rw [Nat.div_add_mod, List.getElem?_eq_getElem (by rw [byteListBits_length]; exact h),
    List.getElem?_eq_getElem (by omega), Option.bind_some,
    List.getElem?_eq_getElem (by rw [byteBits_length]; exact bit), Option.some.injEq] at read
  simp [read, byteBits]

/-- Bit `i` of a byte string is bit `i % 8` of byte `i / 8`. -/
theorem messageBits_get (msg : ByteArray) (i : Nat) (h : i < 8 * msg.size) :
    (messageBits msg)[i]'(by rw [messageBits_length]; exact h) =
      (msg.data[i / 8]'(by simp only [ByteArray.size] at h; omega)).toNat.testBit (i % 8) := by
  have ht : i < 8 * msg.data.toList.length := by
    simpa only [Array.length_toList, ByteArray.size] using h
  have result := byteListBits_get msg.data.toList i ht
  simp only [Array.getElem_toList] at result
  exact result

/-- Bit `k` of the bits of a byte string is bit `k % 8` of byte `k / 8`, and false past its end. -/
theorem messageBits_getD (msg : ByteArray) (k : Nat) :
    (messageBits msg).getD k false =
      (EthLib.Base.byteAtOrZero msg (k / 8)).toNat.testBit (k % 8) := by
  by_cases hk : k < 8 * msg.size
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [messageBits_length]; exact hk),
      Option.getD_some, messageBits_get msg k hk, EthLib.Base.byteAtOrZero_of_lt (by omega),
      ByteArray.getElem_eq_getElem_data]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [messageBits_length]; omega),
      Option.getD_none, EthLib.Base.byteAtOrZero_of_size_le (by omega)]
    simp

/-- The bits of two joined byte strings are the bits of the first, then of the second. -/
theorem messageBits_append (a b : ByteArray) :
    messageBits (a ++ b) = messageBits a ++ messageBits b := by
  simp only [messageBits, ByteArray.data_append, Array.toList_append, List.flatMap_append]

/-! ## Padding -/

/-- pad10*1 of the model at `rateBits` bits has its length from FIPS 202 Algorithm 9. -/
theorem padding_length (rateBits length : Nat) :
    (padding rateBits length).length =
      ((rateBits - ((length + 2) % rateBits)) % rateBits) + 2 := by
  simp only [padding, List.length_cons, List.length_append, List.length_replicate,
    List.length_nil]

/-- A padding bit at `rateBits` bits is one exactly at the first and at the last position. -/
theorem padding_get (rateBits length i : Nat) (h : i < (padding rateBits length).length) :
    (padding rateBits length)[i] =
      (decide (i = 0) || decide (i + 1 = (padding rateBits length).length)) := by
  cases i with
  | zero => simp [padding]
  | succ j =>
    let n := (rateBits - ((length + 2) % rateBits)) % rateBits
    have bound : j < n + 1 := by
      simp only [padding_length] at h
      dsimp [n]
      omega
    simp only [padding_length]
    unfold padding
    change (List.replicate n false ++ [true])[j]'(by simp; omega) =
      (decide (j + 1 = 0) || decide (j + 1 + 1 = n + 2))
    by_cases hj : j < n
    · simp [hj]
      omega
    · have eq : j = n := by omega
      subst j
      simp

/-- The byte padding at `rate` bytes spells the bits of pad10*1 at `8 * rate` bits. -/
theorem paddingBits_eq {rate : Nat} (hr : 0 < rate) (len : Nat) :
    messageBits (Keccak.padding rate len) = padding (8 * rate) (8 * len) := by
  have hl : (messageBits (Keccak.padding rate len)).length =
      (padding (8 * rate) (8 * len)).length := by
    rw [messageBits_length, Keccak.size_padding, padding_length]
    have hrem : len % rate < rate := Nat.mod_lt len hr
    have hmod : (8 * len + 2) % (8 * rate) = 8 * (len % rate) + 2 := by
      have hd := Nat.div_add_mod len rate
      have hmul : 8 * (rate * (len / rate)) = (8 * rate) * (len / rate) :=
        (Nat.mul_assoc 8 rate (len / rate)).symm
      have heq : 8 * len + 2 = (8 * (len % rate) + 2) + (8 * rate) * (len / rate) := by omega
      rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    have hsub : (8 * rate - (8 * (len % rate) + 2)) % (8 * rate) =
        8 * rate - (8 * (len % rate) + 2) :=
      Nat.mod_eq_of_lt (by omega)
    rw [hsub]
    omega
  apply List.ext_getElem hl
  intro i hi hj
  have hb : i < 8 * (Keccak.padding rate len).size := by simpa [messageBits_length] using hi
  rw [messageBits_get _ i hb, padding_get _ _ i hj]
  have bitBound : i % 8 < 8 := Nat.mod_lt _ (by decide)
  have iByte : i / 8 < rate - len % rate := by
    rw [Keccak.size_padding] at hb
    omega
  have byteEq : (Keccak.padding rate len).data[i / 8]'(by
      simp only [Keccak.padding_data, Array.size_ofFn]
      exact iByte) = Keccak.paddingByte rate len (i / 8) := by
    simp [Keccak.padding_data]
  rw [byteEq, Keccak.paddingByte_testBit _ _ _ _ bitBound]
  have plen : (padding (8 * rate) (8 * len)).length = 8 * (rate - len % rate) := by
    rw [← hl, messageBits_length, Keccak.size_padding]
  -- The first padding bit is bit 0 of byte 0, and the last is bit 7 of the last byte.
  have first : (i / 8 = 0 ∧ i % 8 = 0) ↔ i = 0 := by omega
  have last : (i / 8 + 1 = rate - len % rate ∧ i % 8 = 7) ↔
      i + 1 = (padding (8 * rate) (8 * len)).length := by omega
  simp only [first, last]

/-- The bits of a byte string padded at `rate` bytes are the padded bits of the model. -/
theorem paddedBits_eq {rate : Nat} (hr : 0 < rate) (msg : ByteArray) :
    messageBits (Keccak.pad rate msg) = padded (8 * rate) msg := by
  simp only [Keccak.pad, messageBits_append, padded, messageBits_length, paddingBits_eq hr]

/-- At a rate of `rate` bytes, the model and the lane implementation cut a message alike. -/
theorem padded_blockCount_eq {rate : Nat} (hr : 0 < rate) (msg : ByteArray) :
    (padded (8 * rate) msg).length / (8 * rate) = Keccak.blockCount rate msg.size := by
  rw [← paddedBits_eq hr, messageBits_length, Keccak.size_pad hr, ← Nat.mul_assoc]
  exact Nat.mul_div_right (Keccak.blockCount rate msg.size) (by omega)

/-! ## Absorbing -/

/-- The bits of the block of `rate` bytes from byte `start`, as an `8 * rate`-bit block. -/
def blockBits (rate : Nat) (bytes : ByteArray) (start : Nat) : Block (8 * rate) :=
  Vector.ofFn fun i => (EthLib.Base.byteAtOrZero bytes (start + i.val / 8)).toNat.testBit (i.val % 8)

/-- After absorbing a block, lane `(x, y)` is XORed with block lane `x + 5 * y`. -/
theorem _root_.EthLib.Cryptography.Hash.Keccak.Internal.absorbBlock_lane {rate : Nat}
    (a : Keccak.State) (read : Nat → UInt64) (start : Nat) (x y : Fin 5) :
    (Keccak.Internal.absorbBlock rate a read start).lane x y =
      a.lane x y ^^^ Keccak.Internal.blockLane rate read start (x.val + 5 * y.val) := by
  fin_cases x <;> fin_cases y <;> rfl

/-- Absorbing a `rate`-byte block, for `8 ∣ rate`, equals absorbing its bits. -/
theorem absorbBlock_ofLanes {rate : Nat} (hlanes : 8 ∣ rate)
    (a : Keccak.State) (bytes : ByteArray) (start : Nat) :
    ofLanes (Keccak.Internal.absorbBlock rate a (Keccak.Internal.laneAt bytes) start) =
      absorb (ofLanes a) (blockBits rate bytes start) := by
  obtain ⟨m, rfl⟩ := hlanes
  funext x y z
  have hz := z.isLt
  have hk : x.val + 5 * y.val < 25 := by
    have := x.isLt
    have := y.isLt
    omega
  have address : index x y z = 64 * (x.val + 5 * y.val) + z.val := rfl
  simp only [ofLanes, Keccak.Internal.absorbBlock_lane, UInt64.toBitVec_xor,
    BitVec.getLsbD_xor, absorb, Keccak.Internal.blockLane]
  congr 1
  by_cases hrate : x.val + 5 * y.val < m
  -- A rate lane reads 8 bytes of the block.
  · have inside : index x y z < 8 * (8 * m) := by omega
    simp only [show 8 * (x.val + 5 * y.val) + 8 ≤ 8 * m by omega, ↓reduceIte, dite_eq_left inside,
      Keccak.Internal.laneAt_testBit _ _ _ hz, blockBits, Vector.getElem_ofFn]
    have byte : start + 8 * (x.val + 5 * y.val) + z.val / 8 = start + index x y z / 8 := by
      omega
    have bit : z.val % 8 = index x y z % 8 := by omega
    rw [byte, bit]
  -- A capacity lane is XORed with zero.
  · have outside : ¬ index x y z < 8 * (8 * m) := by omega
    simp only [show ¬ 8 * (x.val + 5 * y.val) + 8 ≤ 8 * m by omega, ↓reduceIte,
      dite_eq_right outside]
    simp

/-- Absorbing `n` blocks of `rate` bytes from byte `start` is absorbing their bits in order. -/
theorem absorbBlocks_ofLanes {rate : Nat} (hlanes : 8 ∣ rate)
    (bytes : ByteArray) (n start : Nat) (a : Keccak.State) :
    ofLanes (Id.run (Keccak.Internal.absorbBlocks (fun S => pure (Keccak.keccakF S)) rate
      (Keccak.Internal.laneAt bytes) n start a)) =
      (List.range n).foldl
        (fun s j => permutation (absorb s (blockBits rate bytes (start + rate * j))))
        (ofLanes a) := by
  induction n generalizing start a with
  | zero => rfl
  | succ n ih =>
    rw [Keccak.Internal.absorbBlocks, Id.run_bind, Id.run_pure, ih, permutation_ofLanes,
      absorbBlock_ofLanes hlanes,
      List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
    simp only [Nat.mul_zero, Nat.add_zero, Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one,
      Nat.add_assoc, Nat.add_comm rate]

/-- Block `i` of the bits padded at `8 * rate` bits is the bits of block `i` of the padded bytes. -/
theorem paddedBlock_eq {rate : Nat} (hr : 0 < rate) (msg : ByteArray)
    (i : Fin ((padded (8 * rate) msg).length / (8 * rate))) :
    paddedBlock (Nat.mul_pos (by decide) hr) msg i =
      blockBits rate (Keccak.pad rate msg) (rate * i.val) := by
  apply Vector.ext
  intro j hj
  have count := padded_blockCount_eq hr msg
  have hi := i.isLt
  have size := Keccak.size_pad hr msg
  have hjByte : j / 8 < rate := by omega
  have hmul : rate * (i.val + 1) ≤ rate * Keccak.blockCount rate msg.size :=
    Nat.mul_le_mul_left rate (by omega)
  rw [Nat.mul_add, Nat.mul_one] at hmul
  have inside : rate * i.val + j / 8 < (Keccak.pad rate msg).size := by omega
  have heq : 8 * rate * i.val + j = j + 8 * (rate * i.val) := by
    rw [Nat.mul_assoc, Nat.add_comm]
  have bitBound : 8 * rate * i.val + j < 8 * (Keccak.pad rate msg).size := by
    have hmul8 : 8 * (rate * i.val + j / 8 + 1) ≤ 8 * (Keccak.pad rate msg).size :=
      Nat.mul_le_mul_left 8 inside
    omega
  have bit := messageBits_get (Keccak.pad rate msg) (8 * rate * i.val + j) bitBound
  simp only [paddedBits_eq hr] at bit
  have byteIndex : (8 * rate * i.val + j) / 8 = rate * i.val + j / 8 := by
    rw [heq, Nat.add_mul_div_left _ _ (by decide), Nat.add_comm]
  have bitIndex : (8 * rate * i.val + j) % 8 = j % 8 := by
    rw [heq, Nat.add_mul_mod_self_left]
  simp only [byteIndex, bitIndex] at bit
  simp only [paddedBlock, blockBits, Vector.getElem_ofFn, EthLib.Base.byteAtOrZero,
    dite_eq_left inside, ByteArray.getElem_eq_getElem_data]
  exact bit

/-- The bits of the zero lane state are the zero state of the model. -/
theorem ofLanes_zero : ofLanes Keccak.State.zero = fun _ _ _ => false := by
  funext x y z
  simp [ofLanes, Keccak.State.lane]

/-- The lane sponge at `rate` bytes absorbs every message to the state of the bit model. -/
theorem absorbAll_eq {rate : Nat} (hr : 0 < rate) (hlanes : 8 ∣ rate) (msg : ByteArray) :
    ofLanes (Id.run (Keccak.Internal.spongeAbsorb (fun S => pure (Keccak.keccakF S)) rate 0x01
        msg.size (Keccak.Internal.laneAt msg))) =
      absorbAll (rateBits := 8 * rate) (Nat.mul_pos (by decide) hr) msg := by
  have values : (List.finRange ((padded (8 * rate) msg).length / (8 * rate))).map Fin.val =
      List.range (Keccak.blockCount rate msg.size) := by
    rw [← padded_blockCount_eq hr]
    apply List.ext_getElem (by simp)
    intro j _ _
    simp
  rw [Keccak.spongeAbsorb_eq, absorbBlocks_ofLanes hlanes, ofLanes_zero, absorbAll, ← values,
    List.foldl_map]
  simp only [Nat.zero_add, paddedBlock_eq hr]

/-! ## Squeezing -/

/-- Byte `m` of a lane, for `m < 8`, holds lane bits `8m` to `8m + 7`. -/
theorem bytesOfLane_bit (v : UInt64) (m j : Nat) (hm : m < 8) (hj : j < 8) :
    ((Keccak.Internal.bytesOfLane v)[m]'(by
      simp [Keccak.Internal.bytesOfLane]; omega)).toBitVec.getLsbD j =
      v.toBitVec.getLsbD (8 * m + j) := by
  -- It is the bit statement of the lane facts, read through the bit vectors.
  have h := Keccak.testBit_getD_bytesOfLane v m j hm hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
    (by simp [Keccak.Internal.bytesOfLane]; omega), Option.getD_some] at h
  exact h

/-- Squeezed byte `i` is byte `i % 8` of lane `(i / 8, 0)`. -/
private theorem squeeze_get (a : Keccak.State) (i : Fin 32) :
    (Keccak.Internal.squeeze256 a)[i] =
      (Keccak.Internal.bytesOfLane (a.lane ⟨i.val / 8, by omega⟩ 0))[i.val % 8]'(by
        simp [Keccak.Internal.bytesOfLane]
        omega) := by
  fin_cases i <;> rfl

/-- Squeezed Keccak-512 byte `i` is byte `i % 8` of lane `((i / 8) % 5, i / 40)`. -/
private theorem squeeze512_get (a : Keccak.State) (i : Fin 64) :
    (Keccak.Internal.squeeze512 a)[i] =
      (Keccak.Internal.bytesOfLane
        (a.lane ⟨(i.val / 8) % 5, by omega⟩ ⟨i.val / 40, by omega⟩))[i.val % 8]'(by
          simp [Keccak.Internal.bytesOfLane]
          omega) := by
  fin_cases i <;> rfl

/-- Pack eight bits into a byte, the first bit lowest. -/
private def pack8 (a b c d e f g h : Bool) : UInt8 :=
  UInt8.ofNat ((if a then 1 else 0) + (if b then 2 else 0) + (if c then 4 else 0) +
    (if d then 8 else 0) + (if e then 16 else 0) + (if f then 32 else 0) +
    (if g then 64 else 0) + (if h then 128 else 0))

/-- Each bit of a packed byte is the bit packed at its position. -/
private theorem pack8_bit : ∀ (a b c d e f g h : Bool) (i : Fin 8),
    (pack8 a b c d e f g h).toBitVec.getLsbD i.val = (#v[a, b, c, d, e, f, g, h])[i] := by
  decide +kernel

/-- A conditional addition is the addition of a conditional term. -/
private theorem carry (p : Bool) (n w : Nat) :
    (if p then n + w else n) = n + (if p then w else 0) := by
  cases p <;> simp

/-- An output byte of the model packs its eight state bits, the lowest first. -/
private theorem outputPack (s : State) (i : Nat) :
    outputByte s i = pack8 (stateBit s (8 * i + 0)) (stateBit s (8 * i + 1))
      (stateBit s (8 * i + 2)) (stateBit s (8 * i + 3)) (stateBit s (8 * i + 4))
      (stateBit s (8 * i + 5)) (stateBit s (8 * i + 6)) (stateBit s (8 * i + 7)) := by
  simp only [outputByte, pack8, List.range_succ, List.range_zero, List.foldl_append,
    List.foldl_cons, List.foldl_nil, carry, Nat.pow_zero, Nat.pow_succ, Nat.reduceMul,
    Nat.zero_add, Nat.add_zero]

/-- Bit `j` of an output byte of the model is state bit `8 * i + j`. -/
private theorem outputByte_bit (s : State) (i j : Nat) (hj : j < 8) :
    (outputByte s i).toBitVec.getLsbD j = stateBit s (8 * i + j) := by
  rw [outputPack, pack8_bit _ _ _ _ _ _ _ _ ⟨j, hj⟩]
  interval_cases j <;> rfl

/-- Output byte `i` of a lane state (`i < 200`) is byte `i % 8` of lane `((i / 8) % 5, i / 40)`. -/
theorem outputByte_ofLanes (a : Keccak.State) {i : Nat} (hi : i < 200) :
    outputByte (ofLanes a) i =
      (Keccak.Internal.bytesOfLane
        (a.lane ⟨(i / 8) % 5, by omega⟩ ⟨i / 40, by omega⟩))[i % 8]'(by
          simp [Keccak.Internal.bytesOfLane]
          omega) := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [outputByte_bit _ _ _ hj, bytesOfLane_bit _ _ _ (by omega) hj]
  -- Output bit `8 i + j` lies in lane `((i / 8) mod 5, i / 40)`, at bit `8 (i mod 8) + j`.
  have hdiv : (8 * i + j) / 64 = i / 8 := by omega
  have hx : xy ((8 * i + j) / 64 % 5) = ⟨(i / 8) % 5, by omega⟩ :=
    Fin.ext (by simp only [xy, hdiv, Nat.mod_mod])
  have hy : xy ((8 * i + j) / 64 / 5) = ⟨i / 40, by omega⟩ :=
    Fin.ext (by simp only [xy, hdiv]; omega)
  have hz : (8 * i + j) % 64 = 8 * (i % 8) + j := by omega
  simp only [stateBit, ofLanes, zcoord, hx, hy, hz]

/-- Output byte `i` of the bits of a lane state, for `i < 200`, is byte `i` of that state. -/
theorem outputByte_eq_byte (a : Keccak.State) {i : Nat} (hi : i < 200) :
    outputByte (ofLanes a) i = a.byte i := by
  have get := Keccak.getD_bytesOfLane (a.lane ⟨(i / 8) % 5, by omega⟩ ⟨i / 40, by omega⟩) (i % 8)
    (Nat.mod_lt _ (by decide))
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
    (by simp [Keccak.Internal.bytesOfLane]; omega), Option.getD_some] at get
  -- Lane `((i / 8) % 5, i / 40)` is lane `i / 8`.
  have lane : a.lane ⟨(i / 8) % 5, by omega⟩ ⟨i / 40, by omega⟩ = a.getD (i / 8) := by
    rw [Keccak.State.lane_eq_get, ← Keccak.State.getD_val, Keccak.laneIndex_val]
    congr 1
    show (i / 8) % 5 + 5 * (i / 40) = i / 8
    omega
  rw [outputByte_ofLanes a hi, get, lane, Keccak.State.byte]

/-- Each of the first 32 output bytes of the model is the squeezed Keccak-256 byte. -/
theorem outputByte_eq_squeeze (a : Keccak.State) (i : Fin 32) :
    outputByte (ofLanes a) i.val = (Keccak.Internal.squeeze256 a)[i] := by
  rw [outputByte_ofLanes a (by omega), squeeze_get]
  have hx : (⟨(i.val / 8) % 5, by omega⟩ : Fin 5) = ⟨i.val / 8, by omega⟩ :=
    Fin.ext (by simp; omega)
  have hy : (⟨i.val / 40, by omega⟩ : Fin 5) = 0 :=
    Fin.ext (by simp; omega)
  simp only [hx, hy]

/-- Each of the first 64 output bytes of the model is the squeezed Keccak-512 byte. -/
theorem outputByte_eq_squeeze512 (a : Keccak.State) (i : Fin 64) :
    outputByte (ofLanes a) i.val = (Keccak.Internal.squeeze512 a)[i] := by
  rw [outputByte_ofLanes a (by omega), squeeze512_get]

/-! ## The hashes -/

/-- A squeeze of the first `outBytes` output bytes of the absorbed state is the bit sponge. -/
theorem sponge_eq_of_squeeze
    -- A rate in bytes and an output length in bytes.
    {rate outBytes : Nat}
    -- The rate is positive.
    (hr : 0 < rate)
    -- The rate is a multiple of 8 bytes, a whole number of lanes.
    (hlanes : 8 ∣ rate)
    -- The output fits in one rate block.
    (hout : outBytes ≤ rate)
    -- A squeeze of `outBytes` bytes from a state.
    (sq : Keccak.State → Vector UInt8 outBytes)
    -- Byte `i` of the squeeze is output byte `i` of the state in the bit model.
    (hsq : ∀ (a : Keccak.State) (i : Fin outBytes), (sq a)[i] = outputByte (ofLanes a) i.val)
    -- A message.
    (msg : ByteArray) :
    -- The squeeze reads the state that absorbs `msg` at this rate, with the suffix byte `0x01`.
    sq (Id.run (Keccak.Internal.spongeAbsorb (fun S => pure (Keccak.keccakF S)) rate 0x01 msg.size
      (Keccak.Internal.laneAt msg))) =
      -- It gives the bit sponge of `msg` at a rate of `8 * rate` bits.
      sponge (rateBits := 8 * rate) (Nat.mul_pos (by decide) hr) (Nat.mul_le_mul_left 8 hout)
        msg := by
  apply Vector.ext
  intro i hi
  have out := hsq
    (Id.run (Keccak.Internal.spongeAbsorb (fun S => pure (Keccak.keccakF S)) rate 0x01 msg.size
      (Keccak.Internal.laneAt msg)))
    ⟨i, hi⟩
  simp only [Fin.getElem_fin, absorbAll_eq hr hlanes] at out
  -- The output fits in one rate block, so FIPS 202 Algorithm 8 stops before another permutation.
  simpa only [sponge, squeezeBytes, Vector.getElem_ofFn] using out

/-- Byte `i` of the Keccak-256 digest of the model is output byte `i` of the absorbed state. -/
theorem keccak256_getElem (msg : ByteArray) (i : Nat) (h : i < 32) :
    (keccak256 msg)[i] = outputByte (absorbAll (rateBits := 1088) (by decide) msg) i := by
  simp only [keccak256, sponge, squeezeBytes, Vector.getElem_ofFn]

/-- Byte `i` of the Keccak-512 digest of the model is output byte `i` of the absorbed state. -/
theorem keccak512_getElem (msg : ByteArray) (i : Nat) (h : i < 64) :
    (keccak512 msg)[i] = outputByte (absorbAll (rateBits := 576) (by decide) msg) i := by
  simp only [keccak512, sponge, squeezeBytes, Vector.getElem_ofFn]

/-- The lane implementation of Keccak-256 equals the bit model, for every message. -/
theorem keccak256_eq (msg : ByteArray) : Keccak.keccak256 msg = keccak256 msg := by
  simpa only [Keccak.keccak256_eq_squeeze256, Keccak.RATE_256, Keccak.DIGEST_LEN_256, keccak256]
    using
    sponge_eq_of_squeeze (rate := 136) (outBytes := Keccak.DIGEST_LEN_256) (by decide) ⟨17, rfl⟩
      (by decide) Keccak.Internal.squeeze256
      (fun a i => (outputByte_eq_squeeze a i).symm) msg

/-- The lane implementation of Keccak-512 equals the bit model, for every message. -/
theorem keccak512_eq (msg : ByteArray) : Keccak.keccak512 msg = keccak512 msg := by
  simpa only [Keccak.keccak512, Keccak.RATE_512, Keccak.DIGEST_LEN_512, keccak512] using
    sponge_eq_of_squeeze (rate := 72) (outBytes := Keccak.DIGEST_LEN_512) (by decide) ⟨9, rfl⟩
      (by decide) Keccak.Internal.squeeze512
      (fun a i => (outputByte_eq_squeeze512 a i).symm) msg

end EthLib.Cryptography.Models.KeccakBits
