module

public import EthLib.Cryptography.Proofs.Models.Rfc7914
public import EthLib.Cryptography.Proofs.Hash.Scrypt
import EthLib.Base.Proofs.Word32
import EthLib.Base.Proofs.Bytes
import EthLib.Base.Proofs.ByteOrder
import Mathlib.Tactic.IntervalCases

/-!
# Proofs: scrypt equals the model of RFC 7914

Salsa20/8 Core, scryptBlockMix, scryptROMix and scrypt equal the model of [RFC 7914][rfc].

ROMix and scrypt accept exactly within the bounds of §2, and then return what the model returns.

The model's PBKDF2 runs with HMAC-SHA-256 of the code as its pseudorandom function.

[rfc]: https://www.rfc-editor.org/rfc/rfc7914#section-3
-/

@[expose] public section

open EthLib.Cryptography.Models

namespace EthLib.Cryptography.Hash.Scrypt

open EthLib.Base (rotl32 uint32OfBytes uint32Byte byteArray_eq_of_toList
  repeat_apply_eq_repeat_succ)

/-! ## Words and the double round -/

/-- Word `i` of a state. -/
def State.get (s : State) : Fin 16 → UInt32
  | 0 => s.x0 | 1 => s.x1 | 2 => s.x2 | 3 => s.x3 | 4 => s.x4 | 5 => s.x5 | 6 => s.x6
  | 7 => s.x7 | 8 => s.x8 | 9 => s.x9 | 10 => s.x10 | 11 => s.x11 | 12 => s.x12
  | 13 => s.x13 | 14 => s.x14 | _ => s.x15

/-- The state with word `t` replaced by `v`. -/
def State.set (s : State) (t : Fin 16) (v : UInt32) : State :=
  match t with
  | 0 => { s with x0 := v } | 1 => { s with x1 := v } | 2 => { s with x2 := v }
  | 3 => { s with x3 := v } | 4 => { s with x4 := v } | 5 => { s with x5 := v }
  | 6 => { s with x6 := v } | 7 => { s with x7 := v } | 8 => { s with x8 := v }
  | 9 => { s with x9 := v } | 10 => { s with x10 := v } | 11 => { s with x11 := v }
  | 12 => { s with x12 := v } | 13 => { s with x13 := v } | 14 => { s with x14 := v }
  | _ => { s with x15 := v }

private theorem State.get_set (s : State) (t i : Fin 16) (v : UInt32) :
    (s.set t v).get i = if i = t then v else s.get i := by
  obtain ⟨t, ht⟩ := t
  obtain ⟨i, hi⟩ := i
  interval_cases t <;> interval_cases i <;> rfl

/-- The state of the code as the model's array `x`, word by word. -/
def State.toModel (s : State) : Rfc7914.State :=
  fun i => (s.get i).toNat

/-- `R` of the model is the code's roll, for a shift below 32. -/
private theorem toNat_rotl32_eq_R (x : UInt32) (k : Nat) (hk : k < 32) :
    (rotl32 x (UInt32.ofNat k)).toNat = Rfc7914.R x.toNat k := by
  have hkn : (UInt32.ofNat k).toNat = k := by
    rw [UInt32.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  rw [EthLib.Base.toNat_rotl32 _ _ (by omega), hkn, Rfc7914.R]

/-- One line `x[t] ^= R(x[a] + x[b], k)` of the model is that line on the code's words. -/
private theorem step_toModel (s : State) (t a b : Fin 16) (k : Nat) (hk : k < 32) :
    Rfc7914.step s.toModel t a b k =
      (s.set t (s.get t ^^^ rotl32 (s.get a + s.get b) (UInt32.ofNat k))).toModel := by
  funext i
  simp only [Rfc7914.step, State.toModel, State.get_set]
  split
  · rw [UInt32.toNat_xor, toNat_rotl32_eq_R _ _ hk, UInt32.toNat_add]
    rfl
  · rfl

/-- The double round of the code is the body of the loop of RFC 7914 §3. -/
theorem toModel_doubleRound (s : State) :
    (doubleRound s).toModel = Rfc7914.doubleRound s.toModel := by
  simp only [Rfc7914.doubleRound, step_toModel _ _ _ _ _ (by decide : 7 < 32),
    step_toModel _ _ _ _ _ (by decide : 9 < 32), step_toModel _ _ _ _ _ (by decide : 13 < 32),
    step_toModel _ _ _ _ _ (by decide : 18 < 32)]
  cases s
  rfl

/-- `n` double rounds of the code are `n` passes of the loop of RFC 7914 §3. -/
theorem toModel_rounds (n : Nat) (s : State) :
    (rounds n s).toModel = Nat.repeat Rfc7914.doubleRound n s.toModel := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [rounds, ih, toModel_doubleRound, repeat_apply_eq_repeat_succ]

/-- The core of the code adds each input word after the rounds, `out[i] = x[i] + in[i]`. -/
theorem toModel_salsa208Core (s : State) :
    (salsa208Core s).toModel =
      fun i => Rfc7914.add (Nat.repeat Rfc7914.doubleRound 4 s.toModel i) (s.toModel i) := by
  rw [← toModel_rounds]
  funext ⟨i, hi⟩
  simp only [State.toModel, Rfc7914.add]
  interval_cases i <;> simp [salsa208Core, State.get, UInt32.toNat_add]

/-! ## Words as octets -/

/-- The four octets of a word, least significant first, are the model's octets of its number. -/
private theorem uint32Bytes_eq_leBytes (w : UInt32) :
    [uint32Byte w 0, uint32Byte w 1, uint32Byte w 2, uint32Byte w 3] =
      Rfc7914.leBytes 4 w.toNat := by
  have hw := w.toNat_lt
  simp only [Rfc7914.leBytes, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;>
    simp [uint32Byte, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
      Nat.toUInt8, Nat.div_div_eq_div_mul]

/-- The model reads the four octets of a word back as its number. -/
private theorem leNum_uint32Bytes (w : UInt32) :
    Rfc7914.leNum [uint32Byte w 0, uint32Byte w 1, uint32Byte w 2, uint32Byte w 3] = w.toNat := by
  have h := EthLib.Base.toNat_uint32OfBytes (uint32Byte w 0) (uint32Byte w 1) (uint32Byte w 2)
    (uint32Byte w 3)
  rw [EthLib.Base.uint32OfBytes_uint32Byte] at h
  simp only [Rfc7914.leNum, h]
  omega

/-- An octet of the exclusive or of two words is the exclusive or of their octets. -/
private theorem uint32Byte_xor (a b : UInt32) (k : Nat) :
    uint32Byte (a ^^^ b) k = uint32Byte a k ^^^ uint32Byte b k := by
  apply UInt8.toBitVec_inj.mp
  simp [uint32Byte, BitVec.ushiftRight_xor_distrib, BitVec.setWidth_xor]

/-- The serialized state is each word in four octets, least significant first. -/
theorem State.toList_bytes (s : State) :
    s.bytes.data.toList =
      (List.finRange 16).flatMap fun i => Rfc7914.leBytes 4 (s.toModel i) := by
  simp only [State.toModel, ← uint32Bytes_eq_leBytes]
  cases s
  rfl

/-- The model reads word `i` of the serialized state as word `i` of the state. -/
theorem State.leNum_bytes (s : State) (i : Fin 16) :
    Rfc7914.leNum ((s.bytes.data.toList.drop (4 * i.val)).take 4) = s.toModel i := by
  obtain ⟨i, hi⟩ := i
  cases s
  interval_cases i <;> simp [State.bytes, State.toModel, State.get, leNum_uint32Bytes]

/-- The serialized exclusive or of two states is the exclusive or of their octets. -/
theorem State.toList_bytes_xor (s t : State) :
    (s.xor t).bytes.data.toList = Rfc7914.xorOctets s.bytes.data.toList t.bytes.data.toList := by
  cases s
  cases t
  simp [State.bytes, State.xor, Rfc7914.xorOctets, uint32Byte_xor]

/-- The words read from 64 octets, serialized again, are those octets. -/
theorem State.toList_bytes_ofBytes (bytes : ByteArray) (start : Nat)
    (whole : start + 64 ≤ bytes.size) :
    (State.ofBytes bytes start whole).bytes.data.toList =
      (bytes.data.toList.drop start).take 64 := by
  apply List.ext_getElem
  · simp [State.bytes]
    omega
  intro k _ hk
  have hk : k < 64 := by simp at hk; omega
  simp only [List.getElem_take, List.getElem_drop, Array.getElem_toList]
  interval_cases k <;>
    simp [State.bytes, State.ofBytes, EthLib.Base.uint32Byte_uint32OfBytes,
      ByteArray.getElem_eq_getElem_data]

/-! ## Salsa20/8 Core -/

/-- The core of the code on a state is the model's Salsa20/8 Core on its octets, RFC 7914 §3. -/
theorem salsa208Core_eq_spec (s : State) :
    Rfc7914.salsa s.bytes.data.toList = (salsa208Core s).bytes.data.toList := by
  simp only [Rfc7914.salsa, State.leNum_bytes]
  rw [State.toList_bytes (salsa208Core s), toModel_salsa208Core]

/-- Salsa20/8 of the code accepts exactly 64 octets, and then returns the model's Salsa20/8 Core.

That holds for every input, RFC 7914 §3. -/
theorem salsa208_eq_ok_iff_spec (input output : ByteArray) :
    salsa208 input = .ok output ↔
      input.size = 64 ∧ output.data.toList = Rfc7914.salsa input.data.toList := by
  unfold salsa208
  split
  · rename_i whole
    have same := State.toList_bytes_ofBytes input 0 (by omega)
    rw [List.drop_zero, List.take_of_length_le (by simp; omega)] at same
    rw [← same, salsa208Core_eq_spec, Except.ok.injEq]
    exact ⟨fun h => ⟨whole, by rw [← h]⟩,
      fun h => (byteArray_eq_of_toList h.2).symm⟩
  · rename_i whole
    simp [whole]

/-! ## scryptBlockMix -/

/-- The blocks `Y[j]` of §4 from the block `i` of `B` on, after `X`. -/
private def ys (B X : List UInt8) (i : Nat) : Nat → List UInt8
  | 0 => Rfc7914.salsa (Rfc7914.xorOctets X (Rfc7914.block64 B i))
  | j + 1 => Rfc7914.salsa (Rfc7914.xorOctets (ys B X i j) (Rfc7914.block64 B (i + j + 1)))

/-- After its first block, the sequence starts again from that block. -/
private theorem ys_succ (B X : List UInt8) (i : Nat) :
    ∀ j, ys B X i (j + 1) = ys B (ys B X i 0) (i + 1) j
  | 0 => rfl
  | j + 1 => by
    show Rfc7914.salsa (Rfc7914.xorOctets (ys B X i (j + 1)) _) =
      Rfc7914.salsa (Rfc7914.xorOctets (ys B (ys B X i 0) (i + 1) j) _)
    rw [ys_succ B X i j, show i + (j + 1) + 1 = i + 1 + j + 1 by omega]

/-- The loop of the code collects the blocks at even and odd positions, each in order. -/
private theorem blockMixLoop_toList (input : ByteArray) :
    ∀ (count i : Nat) (whole : 64 * i + 64 * count ≤ input.size) (previous : State)
      (even odd : ByteArray),
      (blockMixLoop input count i whole previous even odd).data.toList =
        even.data.toList ++
          ((List.range count).filter fun j => (i + j) % 2 == 0).flatMap
            (ys input.data.toList previous.bytes.data.toList i) ++
          (odd.data.toList ++
            ((List.range count).filter fun j => (i + j) % 2 == 1).flatMap
              (ys input.data.toList previous.bytes.data.toList i))
  | 0, _, _, _, _, _ => by simp [blockMixLoop]
  | count + 1, i, whole, previous, even, odd => by
    let next := salsa208Core (previous.xor (State.ofBytes input (64 * i) (by omega)))
    -- The block that the code computes is the model's first block from `i`.
    have first : next.bytes.data.toList = ys input.data.toList previous.bytes.data.toList i 0 := by
      rw [← salsa208Core_eq_spec, State.toList_bytes_xor, State.toList_bytes_ofBytes]
      rfl
    have shift : ∀ j, ys input.data.toList previous.bytes.data.toList i (j + 1) =
        ys input.data.toList next.bytes.data.toList (i + 1) j := by
      intro j
      rw [ys_succ, first]
    have parity : ∀ j, i + 1 + j = i + (j + 1) := fun j => by omega
    rw [List.range_succ_eq_map]
    by_cases h : i % 2 = 0
    · have loop : blockMixLoop input (count + 1) i whole previous even odd =
          blockMixLoop input count (i + 1) (by omega) next (even ++ next.bytes) odd := by
        simp [blockMixLoop, h, next]
      rw [loop, blockMixLoop_toList input count (i + 1)]
      simp [h, ← first, ByteArray.data_append, List.filter_map, List.flatMap_map,
        Function.comp_def, shift, parity]
    · have loop : blockMixLoop input (count + 1) i whole previous even odd =
          blockMixLoop input count (i + 1) (by omega) next even (odd ++ next.bytes) := by
        simp [blockMixLoop, h, next]
      rw [loop, blockMixLoop_toList input count (i + 1)]
      have h1 : i % 2 = 1 := by omega
      simp [h1, ← first, ByteArray.data_append, List.filter_map, List.flatMap_map,
        Function.comp_def, shift, parity]

/-- From `X = B[2 * r - 1]` and block 0, the sequence is the model's `Y`, RFC 7914 §4. -/
private theorem ys_eq_blockMixY (r : Nat) (B : List UInt8) :
    ∀ j, ys B (Rfc7914.block64 B (2 * r - 1)) 0 j = Rfc7914.blockMixY r B j
  | 0 => rfl
  | j + 1 => by
    rw [ys, ys_eq_blockMixY r B j, Rfc7914.blockMixY, Nat.zero_add]

/-- The positions below `2 * r` of one parity `b` are `2 k + b`, for `k` below `r`. -/
private theorem filter_range_parity (b : Nat) (hb : b < 2) :
    ∀ r, ((List.range (2 * r)).filter fun j => (0 + j) % 2 == b) =
      (List.range r).map fun k => 2 * k + b
  | 0 => by simp
  | r + 1 => by
    rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega, List.range_succ, List.range_succ,
      List.filter_append, List.filter_append, filter_range_parity b hb r, List.range_succ,
      List.map_append]
    interval_cases b <;> simp

/-- BlockMix of the code is the model's scryptBlockMix, RFC 7914 §4. -/
theorem blockMixCore_eq_spec (r : Nat) (positive : 0 < r) (input : MixBlock r) :
    (blockMixCore r positive input).val.data.toList =
      Rfc7914.blockMix r input.val.data.toList := by
  have size := input.property
  have previous := State.toList_bytes_ofBytes input.val (128 * r - 64) (by omega)
  have last : List.take 64 (List.drop (128 * r - 64) input.val.data.toList) =
      Rfc7914.block64 input.val.data.toList (2 * r - 1) := by
    rw [Rfc7914.block64, show 128 * r - 64 = 64 * (2 * r - 1) by omega]
  simp only [blockMixCore, blockMixLoop_toList, ByteArray.data_empty, Array.toList_empty,
    List.nil_append]
  rw [previous, last, filter_range_parity 0 (by decide), filter_range_parity 1 (by decide),
    List.flatMap_map, List.flatMap_map]
  simp only [Nat.add_zero, ys_eq_blockMixY]
  rfl

/-- BlockMix of the code accepts exactly `128 * r` octets for a positive `r`.

It then returns the model's scryptBlockMix, RFC 7914 §4. -/
theorem blockMix_eq_ok_iff_spec (input output : ByteArray) (r : Nat) :
    blockMix input r = .ok output ↔
      0 < r ∧ input.size = 128 * r ∧
        output.data.toList = Rfc7914.blockMix r input.data.toList := by
  unfold blockMix
  by_cases positive : 0 < r
  · by_cases whole : input.size = 128 * r
    · simp only [positive, whole, dite_true, Except.ok.injEq, true_and]
      rw [← blockMixCore_eq_spec r positive ⟨input, whole⟩]
      exact ⟨fun h => by rw [h], fun h => (byteArray_eq_of_toList h).symm⟩
    · simp [positive, whole]
  · simp [positive]

/-! ## scryptROMix -/

/-- Step 2 of the model stores `V[j]` as BlockMix applied `j` times to the input. -/
private theorem fill_getD (r : Nat) :
    ∀ (count : Nat) (X : List UInt8) (j : Nat), j < count →
      (Rfc7914.romixFill r count X).1.getD j [] = Nat.repeat (Rfc7914.blockMix r) j X
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, 0, _ => rfl
  | count + 1, X, j + 1, h => by
    simp only [Rfc7914.romixFill, List.getD_cons_succ]
    rw [fill_getD r count _ j (by omega), repeat_apply_eq_repeat_succ]

/-- Step 2 of the model ends with BlockMix applied `count` times to the input. -/
private theorem fill_snd (r : Nat) :
    ∀ (count : Nat) (X : List UInt8),
      (Rfc7914.romixFill r count X).2 = Nat.repeat (Rfc7914.blockMix r) count X
  | 0, _ => rfl
  | count + 1, X => by
    rw [Rfc7914.romixFill, fill_snd r count, repeat_apply_eq_repeat_succ]

/-- Step 3 of the model repeats its pass `count` times. -/
private theorem read_eq_repeat (r N : Nat) (V : List (List UInt8)) :
    ∀ (count : Nat) (X : List UInt8),
      Rfc7914.romixRead r N V count X = Nat.repeat
        (fun X => Rfc7914.blockMix r (Rfc7914.xorOctets X (V.getD (Rfc7914.integerify r X % N) [])))
        count X
  | 0, _ => rfl
  | count + 1, X => by
    rw [Rfc7914.romixRead, read_eq_repeat r N V count, repeat_apply_eq_repeat_succ]

/-- The exclusive or of the code over two strings of one length is the model's. -/
private theorem toList_xorByteArray {a b : ByteArray} (h : a.size = b.size) :
    (EthLib.Base.xorByteArray a b).data.toList =
      Rfc7914.xorOctets a.data.toList b.data.toList := by
  apply List.ext_getElem
  · simp [Rfc7914.xorOctets, EthLib.Base.xorByteArray_size, h]
  intro j hj _
  have hj : j < a.size := by simpa [EthLib.Base.xorByteArray_size] using hj
  have byte := EthLib.Base.byteAtOrZero_xorByteArray a b j
  simp only [EthLib.Base.byteAtOrZero, hj, (show j < b.size by omega),
    (show j < (EthLib.Base.xorByteArray a b).size by rw [EthLib.Base.xorByteArray_size]; exact hj),
    dite_true, ite_true] at byte
  simpa [Rfc7914.xorOctets, ByteArray.getElem_eq_getElem_data] using byte

/-- The model reads octets as the code's fold from the last octet down. -/
private theorem leNum_eq_foldr (l : List UInt8) :
    Rfc7914.leNum l = l.foldr (fun byte acc => byte.toNat + 256 * acc) 0 := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [Rfc7914.leNum, ih]

/-- Integerify of the code is the model's, RFC 7914 §5. -/
private theorem integerify_eq_model (r : Nat) (x : MixBlock r) :
    integerify r x = Rfc7914.integerify r x.val.data.toList := by
  have size := x.property
  rw [integerify, EthLib.Base.ByteOrder.ofLE_eq_foldr, Rfc7914.integerify, leNum_eq_foldr,
    Rfc7914.block64]
  simp [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
  by_cases zero : r = 0
  · subst zero
    have empty : (↑x : ByteArray).data.toList = [] :=
      List.eq_nil_of_length_eq_zero (by simpa using size)
    simp [empty]
  · rw [show 128 * r - (128 * r - 64) = 64 by omega, show 64 * (2 * r - 1) = 128 * r - 64 by omega]

/-- A map that turns each step of one iteration into a step of another turns the iterations too. -/
private theorem repeat_map {α β : Type} {f : α → α} {g : β → β} (φ : α → β)
    (step : ∀ a, φ (f a) = g (φ a)) :
    ∀ (n : Nat) (a : α), φ (Nat.repeat f n a) = Nat.repeat g n (φ a)
  | 0, _ => rfl
  | n + 1, a => by
    show φ (f (Nat.repeat f n a)) = g (Nat.repeat g n (φ a))
    rw [step, repeat_map φ step n a]

/-- ROMix of the code is the model's scryptROMix, RFC 7914 §5. -/
theorem romixCore_eq_spec (r : Nat) (positive : 0 < r) (n : Nat) (nonzero : 0 < n)
    (input : MixBlock r) :
    (romixCore r positive n nonzero input).val.data.toList =
      Rfc7914.romix r n input.val.data.toList := by
  have mix :=
    repeat_map (fun x : MixBlock r => x.val.data.toList) (blockMixCore_eq_spec r positive)
  rw [romixCore_eq_repeat, Rfc7914.romix, read_eq_repeat, fill_snd]
  -- Step 3 reads `V[j]`, BlockMix applied `j` times to the input, at `j` below `N`.
  have stored : (fun X => Rfc7914.blockMix r (Rfc7914.xorOctets X
        ((Rfc7914.romixFill r n input.val.data.toList).1.getD (Rfc7914.integerify r X % n) []))) =
      fun X => Rfc7914.blockMix r (Rfc7914.xorOctets X
        (Nat.repeat (Rfc7914.blockMix r) (Rfc7914.integerify r X % n) input.val.data.toList)) :=
    funext fun X => by rw [fill_getD r n _ _ (Nat.mod_lt _ nonzero)]
  rw [stored, repeat_map (fun x : MixBlock r => x.val.data.toList), mix]
  intro x
  rw [blockMixCore_eq_spec, toList_xorByteArray
    (by rw [x.property,
      (Nat.repeat (blockMixCore r positive) (integerify r x % n) input).property]),
    mix, integerify_eq_model]

/-- ROMix of the code accepts exactly a positive `r`, a cost `N` of RFC 7914 §2, `128 * r` octets.

It then returns the model's scryptROMix, RFC 7914 §5. -/
theorem romix_eq_ok_iff_spec (input output : ByteArray) (n r : Nat) :
    romix input n r = .ok output ↔
      0 < r ∧ (1 < n ∧ n.isPowerOfTwo ∧ n < 2 ^ (16 * r)) ∧ input.size = 128 * r ∧
        output.data.toList = Rfc7914.romix r n input.data.toList := by
  rw [← validCost_iff]
  by_cases positive : 0 < r
  · by_cases cost : validCost n r = true
    · by_cases whole : input.size = 128 * r
      · rw [romix_eq positive cost whole, Except.ok.injEq,
          ← romixCore_eq_spec r positive n (by have := (validCost_iff.mp cost).1; omega)
            ⟨input, whole⟩]
        exact ⟨fun h => ⟨positive, cost, whole, by rw [h]⟩,
          fun h => (byteArray_eq_of_toList h.2.2.2).symm⟩
      · unfold romix
        simp [positive, cost, whole]
    · unfold romix
      simp [positive, cost]
  · unfold romix
    simp [positive]

/-! ## PBKDF2 with one iteration -/

/-- `Hmac.hmacSha256` of the code on octet lists, the pseudorandom function that the model takes. -/
def hmacSha256List (key message : List UInt8) : List UInt8 :=
  (Hmac.hmacSha256 ⟨key.toArray⟩ ⟨message.toArray⟩).toList

/-- The code's little-endian octets are the model's. -/
private theorem toList_toLE_eq_leBytes : ∀ (n x : Nat),
    (EthLib.Base.ByteOrder.toLE n x).toList = Rfc7914.leBytes n x
  | 0, _ => rfl
  | n + 1, x => by
    rw [EthLib.Base.ByteOrder.toList_toLE_succ, toList_toLE_eq_leBytes n, Rfc7914.leBytes,
      Nat.toUInt8, UInt8.ofNat_mod_size]

/-- The blocks of the code with one iteration are the model's `PRF (P, S || INT (i))`. -/
private theorem toList_blocks (password salt : ByteArray) :
    ∀ (count index : Nat) (out : ByteArray), index + count ≤ 2 ^ 32 →
      (Pbkdf2.blocks Hmac.SHA256 password salt 1 count index out).data.toList =
        out.data.toList ++ (List.range count).flatMap fun k =>
          hmacSha256List password.data.toList (salt.data.toList ++ Rfc7914.int4 (index + k))
  | 0, _, _, _ => by simp [Pbkdf2.blocks]
  | count + 1, index, out, h => by
    rw [Pbkdf2.blocks, toList_blocks password salt count (index + 1) _ (by omega),
      List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    have index32 : (UInt32.ofNat index).toNat = index := by
      rw [UInt32.toNat_ofNat']
      exact Nat.mod_eq_of_lt (by omega)
    simp only [ByteArray.data_append, Array.toList_append, List.append_assoc, Nat.add_zero,
      show ∀ k, index + 1 + k = index + (k + 1) from fun k => by omega]
    congr 2
    -- The salt and `INT (i)`, four octets most significant first.
    have arg : salt ++ ⟨(EthLib.Base.ByteOrder.toBE 4 index).toArray⟩ =
        ⟨(salt.data.toList ++ Rfc7914.int4 index).toArray⟩ :=
      byteArray_eq_of_toList (by
        simp only [ByteArray.data_append, Array.toList_append, Rfc7914.int4,
          ← toList_toLE_eq_leBytes, ← EthLib.Base.ByteOrder.toList_toBE]
        rfl)
    simp only [Pbkdf2.block, Pbkdf2.prf, index32, arg, hmacSha256List]
    rfl

/-- The code's longest PBKDF2-HMAC-SHA-256 output is the bound of RFC 7914 §2, `(2^32 - 1) * hLen`.

There `hLen` is 32. -/
theorem MAX_LENGTH_eq_spec : Pbkdf2.MAX_LENGTH = (2 ^ 32 - 1) * 32 := rfl

/-- PBKDF2-HMAC-SHA-256 of the code with one iteration is the model's, RFC 8018 §5.2.

It accepts exactly the output lengths of §5.2 and the inputs that SHA-256 admits. -/
theorem pbkdf2Sha256_one_eq_ok_iff_spec (password salt key : ByteArray) (length : Nat) :
    Pbkdf2.pbkdf2Sha256 password salt 1 length = .ok key ↔
      (0 < length ∧ length ≤ (2 ^ 32 - 1) * 32 ∧ password.size < 2 ^ 61 ∧
        64 + salt.size + 4 < 2 ^ 61) ∧
      key.data.toList =
        Rfc7914.pbkdf2One hmacSha256List password.data.toList salt.data.toList length := by
  rw [Pbkdf2.pbkdf2Sha256, Pbkdf2.derive_eq_ok_iff]
  simp only [Pbkdf2.maxLength, Hmac.SHA256, Sha256.DIGEST_SIZE_BYTES,
    Sha256.BLOCK_SIZE_BYTES, Nat.one_pos, true_and]
  -- Within the bounds the code takes the first `dkLen` octets of `l = CEIL (dkLen / 32)` blocks.
  have computed : 0 < length → length ≤ (2 ^ 32 - 1) * 32 →
      ((Pbkdf2.blocks Hmac.SHA256 password salt 1 ((length + 32 - 1) / 32) 1
        ByteArray.empty).extract 0 length).data.toList =
      Rfc7914.pbkdf2One hmacSha256List password.data.toList salt.data.toList length := by
    intro _ long
    rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop, List.drop_zero,
      Nat.sub_zero, toList_blocks password salt _ 1 _ (by omega), Rfc7914.pbkdf2One]
    simp only [ByteArray.data_empty, Array.toList_empty, List.nil_append,
      show (length + 32 - 1) / 32 = (length + 31) / 32 by omega, Nat.add_comm 1]
  constructor
  · rintro ⟨bounds, rfl⟩
    exact ⟨bounds, computed bounds.1 bounds.2.1⟩
  · rintro ⟨bounds, listed⟩
    exact ⟨bounds, byteArray_eq_of_toList (listed.trans (computed bounds.1 bounds.2.1).symm)⟩

/-! ## scrypt -/

/-- Octets `s` to `s + c` of a string are the model's slice of its list. -/
private theorem toList_extract (b : ByteArray) (s c : Nat) :
    (b.extract s (s + c)).data.toList = (b.data.toList.drop s).take c := by
  rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
    Nat.add_sub_cancel_left]

/-- A list of `p` pieces of `c` values each is the join of those pieces. -/
private theorem eq_flatMap_pieces {α : Type} (c : Nat) :
    ∀ (p : Nat) (l : List α), l.length = c * p →
      l = (List.range p).flatMap fun k => (l.drop (c * k)).take c
  | 0, l, h => by simpa using h
  | p + 1, l, h => by
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    have rest := eq_flatMap_pieces c p (l.drop c) (by simp [h, Nat.mul_succ])
    conv_lhs => rw [← List.take_append_drop c l, rest]
    simp only [Nat.mul_zero, List.drop_zero, List.drop_drop,
      show ∀ k, c + c * k = c * (k + 1) from fun k => by rw [Nat.mul_succ, Nat.add_comm]]

/-- scrypt of the code accepts exactly the parameters of RFC 7914 §2 and what SHA-256 admits.

It then returns the model's scrypt of §6, with HMAC-SHA-256 of the code as its PRF. -/
theorem scrypt_eq_ok_iff_spec (password salt key : ByteArray) (n r p length : Nat) :
    scrypt password salt n r p length = .ok key ↔
      (0 < r ∧ (1 < n ∧ n.isPowerOfTwo ∧ n < 2 ^ (16 * r)) ∧
        0 < p ∧ p * 128 * r ≤ (2 ^ 32 - 1) * 32 ∧ 0 < length ∧ length ≤ (2 ^ 32 - 1) * 32 ∧
        password.size < 2 ^ 61 ∧ 64 + salt.size + 4 < 2 ^ 61) ∧
      key.data.toList = Rfc7914.scrypt hmacSha256List password.data.toList salt.data.toList n r p
        length := by
  -- Every derivation that succeeds returns the model's key.
  have derived : ∀ {key : ByteArray}, scrypt password salt n r p length = .ok key →
      key.data.toList = Rfc7914.scrypt hmacSha256List password.data.toList salt.data.toList n r p
        length := by
    intro key h
    obtain ⟨expanded, mixed, h1, size, h2, h3⟩ := scrypt_steps h
    have B := ((pbkdf2Sha256_one_eq_ok_iff_spec password salt expanded _).mp h1).2
    rw [((pbkdf2Sha256_one_eq_ok_iff_spec password mixed key length).mp h3).2, Rfc7914.scrypt,
      ← B]
    congr 1
    -- Step 2: block `k` of the mixed octets is scryptROMix of block `k` of the expanded ones.
    rw [eq_flatMap_pieces (128 * r) p mixed.data.toList (by simpa using size)]
    simp only [List.flatMap_def]
    refine congrArg List.flatten (List.map_congr_left fun k member => ?_)
    have mixedBlock := ((romix_eq_ok_iff_spec _ _ n r).mp (h2 k (List.mem_range.mp member))).2.2.2
    rwa [toList_extract, toList_extract] at mixedBlock
  constructor
  · intro h
    exact ⟨MAX_LENGTH_eq_spec ▸ scrypt_ok_iff.mp ⟨key, h⟩, derived h⟩
  · rintro ⟨bounds, listed⟩
    obtain ⟨key', h⟩ := scrypt_ok_iff.mpr (MAX_LENGTH_eq_spec ▸ bounds)
    rw [byteArray_eq_of_toList (listed.trans (derived h).symm)]
    exact h

end EthLib.Cryptography.Hash.Scrypt
