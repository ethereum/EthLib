module

public import EthLib.Cryptography.Hash.Padding
import EthLib.Base.Proofs.List

/-!
# Proofs: Merkle-Damgård padding

A padded message is whole blocks, with the fewest zeros that make it so.

It keeps the message, then holds the byte `0x80`, the zeros and the length bytes.

The facts on its size and on its last bytes hold for any length bytes of the declared size.

The last section reads the padding on bit strings, as FIPS 180-4 states it.
-/

@[expose] public section

namespace EthLib.Cryptography.Hash.Padding

/-- Padding adds the `0x80` byte, the zeros, and the length bytes. -/
theorem size_pad (B L : Nat) (lengthBytes : Nat → ByteArray) (message : ByteArray) :
    (pad B L lengthBytes message).size =
      message.size + 1 + paddingZeros B L message.size + (lengthBytes message.size).size := by
  simp only [pad, ByteArray.size_append, ByteArray.size_push]
  simp only [ByteArray.size, Array.size_replicate]

/-- Padding adds the `0x80` byte, the zeros, and the `L` length bytes. -/
theorem pad_size {B L : Nat} {lengthBytes : Nat → ByteArray}
    (sized : ∀ n, (lengthBytes n).size = L) (message : ByteArray) :
    (pad B L lengthBytes message).size = message.size + 1 + paddingZeros B L message.size + L := by
  rw [size_pad, sized]

/-- Padding adds fewer than a block of zeros. -/
theorem paddingZeros_lt {B : Nat} (positive : 0 < B) (L size : Nat) : paddingZeros B L size < B :=
  Nat.mod_lt _ positive

/-- A padded message is whole blocks. -/
theorem pad_size_mod {B L : Nat} (positive : 0 < B) {lengthBytes : Nat → ByteArray}
    (sized : ∀ n, (lengthBytes n).size = L) (message : ByteArray) :
    (pad B L lengthBytes message).size % B = 0 := by
  rw [pad_size sized]
  unfold paddingZeros
  have := Nat.mod_lt (message.size + 1 + L) positive
  rcases Nat.eq_zero_or_pos ((message.size + 1 + L) % B) with zero | pos
  · rw [zero, Nat.sub_zero, Nat.mod_self, Nat.add_zero]
    exact zero
  · rw [Nat.mod_eq_of_lt (by omega : B - (message.size + 1 + L) % B < B)]
    have split := Nat.div_add_mod (message.size + 1 + L) B
    have : message.size + 1 + (B - (message.size + 1 + L) % B) + L =
        B * ((message.size + 1 + L) / B + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    rw [this, Nat.mul_mod_right]

/-- No fewer zeros would fill whole blocks. -/
theorem paddingZeros_minimal {B : Nat} (positive : 0 < B) (L size zeros : Nat)
    (complete : (size + 1 + zeros + L) % B = 0) : paddingZeros B L size ≤ zeros := by
  unfold paddingZeros
  have lt := Nat.mod_lt (size + 1 + L) positive
  -- `zeros + (size + 1 + L)` is a multiple of `B`, so `zeros` is `-(size + 1 + L)` modulo `B`.
  have cong : (zeros + (size + 1 + L) % B) % B = 0 := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [show zeros + (size + 1 + L) = size + 1 + zeros + L by omega]
    exact complete
  rcases Nat.eq_zero_or_pos ((size + 1 + L) % B) with zero | pos
  · rw [zero, Nat.sub_zero, Nat.mod_self]; exact Nat.zero_le _
  · rw [Nat.mod_eq_of_lt (by omega : B - (size + 1 + L) % B < B)]
    -- `zeros` is `B - r` plus a multiple of `B`.
    have h := Nat.div_add_mod (zeros + (size + 1 + L) % B) B
    rw [cong, Nat.add_zero] at h
    rcases Nat.eq_zero_or_pos ((zeros + (size + 1 + L) % B) / B) with q | q
    · rw [q, Nat.mul_zero] at h; omega
    · have : B ≤ B * ((zeros + (size + 1 + L) % B) / B) := Nat.le_mul_of_pos_right _ q
      omega

/-- Padding keeps every byte of the message where it was. -/
theorem pad_prefix (B L : Nat) (lengthBytes : Nat → ByteArray) (message : ByteArray) (i : Nat)
    (within : i < message.size) :
    (pad B L lengthBytes message)[i]'(by rw [size_pad]; omega) = message[i] := by
  -- Name the bound, so it unfolds together with the padded message.
  have bound : i < (pad B L lengthBytes message).size := by rw [size_pad]; omega
  change (pad B L lengthBytes message)[i]'bound = message[i]
  unfold pad at bound ⊢
  rw [ByteArray.getElem_append_left (by simp; omega),
    ByteArray.getElem_append_left (by simp; omega)]
  exact Array.getElem_push_lt within

/-- The byte after the message is `0x80`. -/
theorem pad_delimiter (B L : Nat) (lengthBytes : Nat → ByteArray) (message : ByteArray) :
    (pad B L lengthBytes message)[message.size]'(by rw [size_pad]; omega) = 0x80 := by
  -- Name the bound, so it unfolds together with the padded message.
  have bound : message.size < (pad B L lengthBytes message).size := by rw [size_pad]; omega
  change (pad B L lengthBytes message)[message.size]'bound = 0x80
  unfold pad at bound ⊢
  rw [ByteArray.getElem_append_left (by simp; omega), ByteArray.getElem_append_left (by simp)]
  exact Array.getElem_push_eq

/-- Every byte between `0x80` and the length is zero. -/
theorem pad_zero (B L : Nat) (lengthBytes : Nat → ByteArray) (message : ByteArray) (i : Nat)
    (within : i < paddingZeros B L message.size) :
    (pad B L lengthBytes message)[message.size + 1 + i]'(by rw [size_pad]; omega) = 0 := by
  have zeroSize : (ByteArray.mk (Array.replicate (paddingZeros B L message.size) 0)).size =
      paddingZeros B L message.size := Array.size_replicate
  -- Name the bound, so it unfolds together with the padded message.
  have bound : message.size + 1 + i < (pad B L lengthBytes message).size := by
    rw [size_pad]; omega
  change (pad B L lengthBytes message)[message.size + 1 + i]'bound = 0
  unfold pad at bound ⊢
  rw [ByteArray.getElem_append_left
    (by simp only [ByteArray.size_append, ByteArray.size_push, zeroSize]; omega)]
  rw [ByteArray.getElem_append_right (by simp)]
  exact Array.getElem_replicate _

/-- The last `L` bytes are the length. -/
theorem pad_length_suffix {B L : Nat} {lengthBytes : Nat → ByteArray}
    (sized : ∀ n, (lengthBytes n).size = L) (message : ByteArray) :
    (pad B L lengthBytes message).extract ((pad B L lengthBytes message).size - L)
      (pad B L lengthBytes message).size = lengthBytes message.size := by
  have zeroSize : (ByteArray.mk (Array.replicate (paddingZeros B L message.size) 0)).size =
      paddingZeros B L message.size := Array.size_replicate
  rw [pad_size sized]
  unfold pad
  apply ByteArray.extract_append_eq_right
  · simp only [ByteArray.size_append, ByteArray.size_push, zeroSize]
    omega
  · simp only [ByteArray.size_append, ByteArray.size_push, sized, zeroSize]


/-! ## The padding in bits

FIPS 180-4 states the padding on bit strings, and reads each byte most significant bit first.

The statements below read the byte arrays as those bit strings.
-/

/-- The bits of one byte, most significant first, FIPS 180-4 §3.1. -/
def byteBits (byte : UInt8) : List Bool := (List.range 8).reverse.map byte.toNat.testBit

/-- The bits of a byte string, FIPS 180-4 §3.1: its bytes in order, most significant bit first. -/
def messageBits (bytes : ByteArray) : List Bool := bytes.toList.flatMap byteBits

/--
The padding of a message of `ℓ` bits, FIPS 180-4 §5.1, for blocks of `blockBits` bits.

It appends the bit 1, `k` zero bits, then the low `lengthBits` bits of `ℓ`, most significant first.

It is the padding of §5.1 only when `0 < lengthBits ≤ blockBits`.
-/
def bitPad (blockBits lengthBits : Nat) (M : List Bool) : List Bool :=
  let ℓ := M.length
  -- `k` is the least solution of `ℓ + 1 + k ≡ blockBits - lengthBits (mod blockBits)`.
  --
  -- The solutions repeat every block, so the least one is below `blockBits`.
  let k := ((List.range blockBits).find? fun k =>
    (ℓ + 1 + k) % blockBits = blockBits - lengthBits).getD 0
  M ++ [true] ++ List.replicate k false ++ (List.range lengthBits).reverse.map ℓ.testBit

/-- The loop that lists a byte array reads the array from the index on. -/
private theorem toList_loop (b : ByteArray) (i : Nat) (r : List UInt8) :
    ByteArray.toList.loop b i r = r.reverse ++ b.data.toList.drop i := by
  fun_induction ByteArray.toList.loop b i r with
  | case1 i r h ih =>
    rw [ih]
    have : i < b.data.toList.length := by simpa using h
    rw [List.drop_eq_getElem_cons this]
    have inside : i < b.data.size := h
    simp [ByteArray.get!]
    exact getElem!_pos b.data i inside
  | case2 i r h =>
    simp at h
    simp [List.drop_eq_nil_of_le (show b.data.toList.length ≤ i by simpa using h)]

/-- The list of a byte array is the list of its bytes. -/
private theorem toList_eq (b : ByteArray) : b.toList = b.data.toList := by
  simp [ByteArray.toList, toList_loop]

/-- The zero byte is eight zero bits. -/
theorem byteBits_zero : byteBits 0 = List.replicate 8 false := by
  simp [byteBits, List.range_succ]

/-- A byte has eight bits. -/
@[simp] theorem byteBits_length (byte : UInt8) : (byteBits byte).length = 8 := by
  simp [byteBits]

/-- Bit `r` from the left of a byte is bit `7 - r` of its value. -/
theorem byteBits_getElem (byte : UInt8) (r : Nat) (h : r < (byteBits byte).length) :
    (byteBits byte)[r] = byte.toNat.testBit (7 - r) := by
  simp [byteBits]

/-- The bits of a byte string are the bits of its bytes, in order. -/
theorem messageBits_eq (b : ByteArray) : messageBits b = b.data.toList.flatMap byteBits := by
  rw [messageBits, toList_eq]

/-- Each byte contributes eight bits. -/
theorem flatMap_byteBits_length (l : List UInt8) : (l.flatMap byteBits).length = 8 * l.length :=
  EthLib.Base.length_flatMap_eq_mul fun b _ => byteBits_length b

/-- Bit `j` of a list of bytes is a bit of byte `j / 8`. -/
theorem flatMap_byteBits_getElem (l : List UInt8) (j : Nat) (h : j < (l.flatMap byteBits).length) :
    (l.flatMap byteBits)[j] =
      (l[j / 8]'(by rw [flatMap_byteBits_length] at h; omega)).toNat.testBit (7 - j % 8) := by
  have bit : j % 8 < 8 := Nat.mod_lt j (by decide)
  have read := EthLib.Base.getElem?_flatMap_mul_add bit (xs := l) (fun b _ => byteBits_length b)
    (j / 8)
  rw [Nat.div_add_mod, List.getElem?_eq_getElem h, List.getElem?_eq_getElem
    (by rw [flatMap_byteBits_length] at h; omega), Option.bind_some,
    List.getElem?_eq_getElem (by rw [byteBits_length]; exact bit), Option.some.injEq] at read
  rw [read, byteBits_getElem]

/-- The bits of two byte strings put end to end are their bits put end to end. -/
theorem messageBits_append (a b : ByteArray) :
    messageBits (a ++ b) = messageBits a ++ messageBits b := by
  simp [messageBits_eq, List.flatMap_append]

/-- Appending a byte appends its eight bits. -/
theorem messageBits_push (a : ByteArray) (x : UInt8) :
    messageBits (a.push x) = messageBits a ++ byteBits x := by
  simp [messageBits_eq]

/-- A byte string of `n` bytes has `8 n` bits. -/
theorem messageBits_length (b : ByteArray) : (messageBits b).length = 8 * b.size := by
  rw [messageBits_eq, flatMap_byteBits_length]
  simp

/-- Bit `j` of a byte string is bit `7 - j % 8` of byte `j / 8`. -/
theorem messageBits_getElem (b : ByteArray) (j : Nat) (h : j < (messageBits b).length) :
    (messageBits b)[j] =
      (b[j / 8]'(by rw [messageBits_length] at h; omega)).toNat.testBit (7 - j % 8) := by
  simp only [messageBits_eq] at h ⊢
  rw [flatMap_byteBits_getElem]
  rfl

/-- `n` zero bytes are `8 n` zero bits. -/
theorem messageBits_replicate_zero (n : Nat) :
    messageBits ⟨Array.replicate n 0⟩ = List.replicate (8 * n) false := by
  induction n with
  | zero => simp [messageBits_eq]
  | succ n ih =>
    simp [messageBits_eq, List.replicate_succ, List.flatMap_cons, byteBits_zero] at ih ⊢
    rw [ih, show 8 * (n + 1) = 8 + 8 * n by omega, ← List.replicate_append_replicate]
    rfl


/-- The byte `0x80` is the bit 1 and seven zero bits, FIPS 180-4 §5.1. -/
theorem byteBits_delimiter : byteBits 0x80 = true :: List.replicate 7 false := by
  decide

/-- The message, the byte `0x80`, the zeros and the length fill whole blocks. -/
theorem paddingZeros_whole {B : Nat} (positive : 0 < B) (L size : Nat) :
    (size + 1 + paddingZeros B L size + L) % B = 0 := by
  have sized : ∀ _ : Nat, (ByteArray.mk (Array.replicate L 0)).size = L := fun _ => by
    simp [ByteArray.size]
  have whole := pad_size_mod positive (lengthBytes := fun _ => ⟨Array.replicate L 0⟩) sized
    ⟨Array.replicate size 0⟩
  rw [pad_size sized] at whole
  simpa [ByteArray.size] using whole

/--
After the bit 1, `k` zero bits meet the congruence of FIPS 180-4 §5.1 exactly when `k = 7 + 8 z`.

Here `z` is a count of zero bytes that brings the padded message to whole blocks.
-/
private theorem bits_congruence_iff {B L : Nat} (nonempty : 0 < L) (fits : L < B) (size k : Nat) :
    (8 * size + 1 + k) % (8 * B) = 8 * B - 8 * L ↔
      k % 8 = 7 ∧ (size + 1 + k / 8 + L) % B = 0 := by
  constructor
  · intro meets
    have split := Nat.div_add_mod (8 * size + 1 + k) (8 * B)
    rw [meets] at split
    generalize (8 * size + 1 + k) / (8 * B) = q at split
    -- The bits before the length are `8 B q + 8 (B - L)`, a multiple of eight.
    have product : 8 * B * q = 8 * (B * q) := Nat.mul_assoc 8 B q
    refine ⟨by omega, ?_⟩
    have blocks : size + 1 + k / 8 + L = B * (q + 1) := by
      rw [Nat.mul_succ]
      omega
    rw [blocks, Nat.mul_mod_right]
  · rintro ⟨seven, whole⟩
    have split := Nat.div_add_mod (size + 1 + k / 8 + L) B
    rw [whole, Nat.add_zero] at split
    generalize (size + 1 + k / 8 + L) / B = m at split
    cases m with
    | zero => omega
    | succ m =>
      rw [Nat.mul_succ] at split
      -- The bits before the length are `m` blocks of `8 B` bits, then `8 B - 8 L` bits.
      have total : 8 * size + 1 + k = 8 * B - 8 * L + 8 * B * m := by
        have product : 8 * B * m = 8 * (B * m) := Nat.mul_assoc 8 B m
        omega
      rw [total, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- The congruence of FIPS 180-4 §5.1 first holds at `7` plus eight bits per zero byte. -/
theorem find_paddingBits {B L : Nat} (nonempty : 0 < L) (fits : L < B) (size : Nat) :
    ((List.range (8 * B)).find? fun k => (8 * size + 1 + k) % (8 * B) = 8 * B - 8 * L).getD 0 =
      7 + 8 * paddingZeros B L size := by
  have positive : 0 < B := by omega
  have below : paddingZeros B L size < B := paddingZeros_lt positive L size
  have found : (List.range (8 * B)).find? (fun k => decide ((8 * size + 1 + k) % (8 * B) =
      8 * B - 8 * L)) = some (7 + 8 * paddingZeros B L size) := by
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨?_, 7 + 8 * paddingZeros B L size, by simp; omega, by simp, ?_⟩
    · rw [decide_eq_true_eq, bits_congruence_iff nonempty fits]
      refine ⟨by omega, ?_⟩
      rw [show (7 + 8 * paddingZeros B L size) / 8 = paddingZeros B L size by omega]
      exact paddingZeros_whole positive L size
    · intro j smaller
      simp only [List.getElem_range, Bool.not_eq_true', decide_eq_false_iff_not]
      rw [bits_congruence_iff nonempty fits]
      -- Fewer zero bits would mean fewer zero bytes that fill whole blocks.
      rintro ⟨seven, whole⟩
      have least := paddingZeros_minimal positive L size (j / 8) whole
      omega
  rw [found]
  rfl

/--
The padded bytes are the padded bits of FIPS 180-4 §5.1.

The length bytes must hold the low `8 L` bits of the bit length, most significant first.

So the statement needs no bound on the message.
-/
theorem pad_bits {B L : Nat} {lengthBytes : Nat → ByteArray} (nonempty : 0 < L) (fits : L < B)
    (length : ∀ size, messageBits (lengthBytes size) =
      (List.range (8 * L)).reverse.map (8 * size).testBit)
    (message : ByteArray) :
    messageBits (pad B L lengthBytes message) = bitPad (8 * B) (8 * L) (messageBits message) := by
  unfold bitPad
  simp only [messageBits_length, find_paddingBits nonempty fits]
  -- The message, the delimiter byte, the zero bytes and the length are the four parts.
  simp only [pad, messageBits_append, messageBits_push, messageBits_replicate_zero, length,
    byteBits_delimiter]
  rw [← List.replicate_append_replicate]
  simp [List.append_assoc]

end EthLib.Cryptography.Hash.Padding
