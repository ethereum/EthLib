module

public import EthLib.Cryptography.Hash.Padding

/-!
# Proofs: Merkle-Damgård padding

A padded message is whole blocks, with the fewest zeros that make it so.

It keeps the message, then holds the byte `0x80`, the zeros and the length bytes.

The facts on its size and on its last bytes hold for any length bytes of the declared size.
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

end EthLib.Cryptography.Hash.Padding
