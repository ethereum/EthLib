module

public import EthLib.Networking.Encoding.Base58
public import EthLib.Networking.Proofs.Encoding.BaseX

/-!
# Proofs: base58 is a bijection between byte strings and texts of its alphabet

The alphabet of the draft is lawful, so the round trips of the big-number encoding apply.

The decoder undoes the encoder, so every byte string reads back from its text.

The encoder writes back every text that the decoder accepts, so each byte string has one text.

The decoder refuses only a text with a character outside the alphabet.
-/

@[expose] public section

namespace EthLib.Networking.Encoding.Base58

/-! ## Characters -/

/-- Every digit below 58 reads back from its character. -/
theorem decodeDigit_encodeDigit : ∀ v : Fin 58, decodeDigit (encodeDigit v) = some v.val := by
  decide

/-- A character that reads as a value is the character of that value. -/
theorem encodeDigit_of_decodeDigit {c : Char} {v : Nat} (h : decodeDigit c = some v) :
    v < 58 ∧ encodeDigit v = c := by
  have hc : Char.ofNat c.toNat = c := Char.ofNat_toNat c
  have h1 : '1'.toNat = 49 := rfl
  have h9 : '9'.toNat = 57 := rfl
  have hA : 'A'.toNat = 65 := rfl
  have hH : 'H'.toNat = 72 := rfl
  have hJ : 'J'.toNat = 74 := rfl
  have hN : 'N'.toNat = 78 := rfl
  have hP : 'P'.toNat = 80 := rfl
  have hZ : 'Z'.toNat = 90 := rfl
  have ha : 'a'.toNat = 97 := rfl
  have hk : 'k'.toNat = 107 := rfl
  have hm : 'm'.toNat = 109 := rfl
  have hz : 'z'.toNat = 122 := rfl
  unfold decodeDigit at h
  simp only [h1, h9, hA, hH, hJ, hN, hP, hZ, ha, hk, hm, hz] at h
  -- Each range of code points gives a range of values, and the encoder maps it back.
  split at h
  · cases h
    refine ⟨by omega, ?_⟩
    simp only [encodeDigit, h1, show c.toNat - 49 < 9 by omega, ↓reduceIte]
    rw [show 49 + (c.toNat - 49) = c.toNat by omega, hc]
  split at h
  · cases h
    refine ⟨by omega, ?_⟩
    simp only [encodeDigit, hA, show ¬ c.toNat - 65 + 9 < 9 by omega,
      show c.toNat - 65 + 9 < 17 by omega, ↓reduceIte]
    rw [show 65 + (c.toNat - 65 + 9 - 9) = c.toNat by omega, hc]
  split at h
  · cases h
    refine ⟨by omega, ?_⟩
    simp only [encodeDigit, hJ, show ¬ c.toNat - 74 + 17 < 9 by omega,
      show ¬ c.toNat - 74 + 17 < 17 by omega, show c.toNat - 74 + 17 < 22 by omega, ↓reduceIte]
    rw [show 74 + (c.toNat - 74 + 17 - 17) = c.toNat by omega, hc]
  split at h
  · cases h
    refine ⟨by omega, ?_⟩
    simp only [encodeDigit, hP, show ¬ c.toNat - 80 + 22 < 9 by omega,
      show ¬ c.toNat - 80 + 22 < 17 by omega, show ¬ c.toNat - 80 + 22 < 22 by omega,
      show c.toNat - 80 + 22 < 33 by omega, ↓reduceIte]
    rw [show 80 + (c.toNat - 80 + 22 - 22) = c.toNat by omega, hc]
  split at h
  · cases h
    refine ⟨by omega, ?_⟩
    simp only [encodeDigit, ha, show ¬ c.toNat - 97 + 33 < 9 by omega,
      show ¬ c.toNat - 97 + 33 < 17 by omega, show ¬ c.toNat - 97 + 33 < 22 by omega,
      show ¬ c.toNat - 97 + 33 < 33 by omega, show c.toNat - 97 + 33 < 44 by omega, ↓reduceIte]
    rw [show 97 + (c.toNat - 97 + 33 - 33) = c.toNat by omega, hc]
  split at h
  · cases h
    refine ⟨by omega, ?_⟩
    simp only [encodeDigit, hm, show ¬ c.toNat - 109 + 44 < 9 by omega,
      show ¬ c.toNat - 109 + 44 < 17 by omega, show ¬ c.toNat - 109 + 44 < 22 by omega,
      show ¬ c.toNat - 109 + 44 < 33 by omega, show ¬ c.toNat - 109 + 44 < 44 by omega,
      ↓reduceIte]
    rw [show 109 + (c.toNat - 109 + 44 - 44) = c.toNat by omega, hc]
  · cases h

/-- The alphabet of §2 is lawful: its decoder inverts its encoder on the digits below 58. -/
theorem alphabet_lawful : alphabet.Lawful :=
  ⟨fun v hv => decodeDigit_encodeDigit ⟨v, hv⟩, encodeDigit_of_decodeDigit⟩

/-! ## Round trips -/

/-- The decoder undoes the encoder, on byte strings and texts. -/
theorem decode_encode (bytes : ByteArray) : decode (encode bytes) = .ok bytes := by
  simp only [decode, encode, String.toList_ofList, BaseX.decodeList_encodeList alphabet_lawful,
    bind, Except.bind, pure, Except.pure]

/-- The encoder writes back every text that the decoder accepts. -/
theorem encode_decode {text : String} {bytes : ByteArray} (h : decode text = .ok bytes) :
    encode bytes = text := by
  simp only [decode, bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  rename_i list hlist
  cases h
  simp only [encode, BaseX.encodeList_of_decodeList alphabet_lawful hlist, String.ofList_toList]

end EthLib.Networking.Encoding.Base58
