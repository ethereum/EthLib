module

public import EthLib.Cryptography.Hash.Keccak.Unpad
public import EthLib.Cryptography.Proofs.Hash.Keccak.Basic
import EthLib.Base.Proofs.ByteList

/-!
# Proofs: unpadding inverts the padding of Keccak

Unpadding a padded message gives the message back, at every positive rate.

Unpadding succeeds only on a padded message, so it inverts the padding exactly on padded strings.
-/

@[expose] public section

namespace EthLib.Cryptography.Hash.Keccak

/-- The bytes of a padded message are its message bytes, then its padding bytes. -/
private theorem toList_pad (rate : Nat) (msg : ByteArray) :
    (pad rate msg).toList = msg.toList ++
      List.ofFn fun i : Fin (rate - msg.size % rate) => paddingByte rate msg.size i := by
  simp [EthLib.Base.toList_eq_data_toList, pad, padding_data]

/-- A single padding byte is `0x81`. -/
private theorem ofFn_paddingByte_one {rate len : Nat} (hk : rate - len % rate = 1) :
    (List.ofFn fun i : Fin (rate - len % rate) => paddingByte rate len i) = [0x81] := by
  simp only [paddingByte]
  generalize rate - len % rate = k at hk ⊢
  subst hk
  rfl

/-- The padding of a message has one byte, or two bytes or more, at a positive rate. -/
private theorem paddingSize_eq_one_or_add_two {rate : Nat} (hr : 0 < rate) (len : Nat) :
    rate - len % rate = 1 ∨ ∃ m, rate - len % rate = m + 2 := by
  have := Nat.mod_lt len hr
  rcases h : rate - len % rate with _ | _ | m
  · omega
  · exact .inl rfl
  · exact .inr ⟨m, rfl⟩

/-- Two or more padding bytes are a byte `0x01`, zero bytes, and a last byte `0x80`. -/
private theorem ofFn_paddingByte {rate len m : Nat} (hk : rate - len % rate = m + 2) :
    (List.ofFn fun i : Fin (rate - len % rate) => paddingByte rate len i) =
      0x01 :: List.replicate m 0 ++ [0x80] := by
  simp only [paddingByte]
  generalize rate - len % rate = k at hk ⊢
  subst hk
  apply List.ext_getElem (by simp)
  intro i h1 h2
  rw [List.getElem_ofFn]
  -- Byte 0 is `0x01`, since the last byte comes later.
  --
  -- Byte `i + 1` is zero before the last byte and `0x80` at it.
  rcases i with _ | i
  · simp
  · simp only [List.cons_append, List.length_cons, List.length_append,
      List.length_replicate] at h2
    simp only [List.cons_append, List.getElem_cons_succ, List.getElem_append,
      List.length_replicate]
    split <;> simp_all; split_ifs <;> first | rfl | omega

/-- A string that unpads to a message is that message, padded. -/
theorem pad_eq_of_unpad_eq_some {rate : Nat} {padded msg : ByteArray}
    (h : unpad rate padded = some msg) : pad rate msg = padded := by
  dsimp only [unpad] at h
  split at h
  · cases h
    assumption
  · cases h

/-- At a positive rate, the padding read from the end of a padded message has its true size. -/
theorem trailingPaddingSize_pad {rate : Nat} (hr : 0 < rate) (msg : ByteArray) :
    trailingPaddingSize (pad rate msg) = rate - msg.size % rate := by
  unfold trailingPaddingSize
  rw [toList_pad, List.reverse_append]
  rcases paddingSize_eq_one_or_add_two hr msg.size with h | ⟨m, h⟩
  · rw [ofFn_paddingByte_one h, h]
    rfl
  · rw [ofFn_paddingByte h, h]
    simp [List.reverse_replicate]

/-- **Unpadding a padded message gives the message**, at every positive rate. -/
theorem unpad_pad {rate : Nat} (hr : 0 < rate) (msg : ByteArray) :
    unpad rate (pad rate msg) = some msg := by
  -- Stripping the padding bytes read from the end leaves the message.
  have stripped : (pad rate msg).extract 0
      ((pad rate msg).size - trailingPaddingSize (pad rate msg)) = msg := by
    rw [trailingPaddingSize_pad hr]
    exact ByteArray.extract_append_eq_left (by simp [pad])
  simp [unpad, stripped]

/-- **A string unpads to a message exactly when it is that message, padded**, at a positive rate. -/
theorem unpad_eq_some_iff {rate : Nat} (hr : 0 < rate) (padded msg : ByteArray) :
    unpad rate padded = some msg ↔ pad rate msg = padded :=
  ⟨pad_eq_of_unpad_eq_some, fun h => h ▸ unpad_pad hr msg⟩

end EthLib.Cryptography.Hash.Keccak
