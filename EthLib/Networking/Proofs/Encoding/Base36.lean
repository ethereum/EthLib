module

public import EthLib.Networking.Encoding.Base36
public import EthLib.Networking.Proofs.Encoding.BaseX

/-!
# Proofs: base36 is a bijection between byte strings and lowercase texts of its alphabet

The lowercase alphabet is lawful, so the round trips of the big-number encoding apply.

Its characters are digits and lowercase letters, so a text raised to uppercase lowers back.
-/

@[expose] public section

namespace EthLib.Networking.Encoding.Base36

/-! ## Characters -/

/-- Every digit below 36 reads back from its character. -/
theorem decodeDigit_encodeDigit : ∀ v : Fin 36, decodeDigit (encodeDigit v) = some v.val := by
  decide

/-- A character that reads as a value is the character of that value. -/
theorem encodeDigit_of_decodeDigit {c : Char} {v : Nat} (h : decodeDigit c = some v) :
    v < 36 ∧ encodeDigit v = c := by
  have hc : Char.ofNat c.toNat = c := Char.ofNat_toNat c
  have h0 : '0'.toNat = 48 := rfl
  have h9 : '9'.toNat = 57 := rfl
  have ha : 'a'.toNat = 97 := rfl
  have hz : 'z'.toNat = 122 := rfl
  unfold decodeDigit at h
  simp only [h0, h9, ha, hz] at h
  -- Each range of code points gives a range of values, and the encoder maps it back.
  split at h
  · cases h
    refine ⟨by omega, ?_⟩
    simp only [encodeDigit, h0, show c.toNat - 48 < 10 by omega, ↓reduceIte]
    rw [show 48 + (c.toNat - 48) = c.toNat by omega, hc]
  split at h
  · cases h
    refine ⟨by omega, ?_⟩
    simp only [encodeDigit, ha, show ¬ c.toNat - 97 + 10 < 10 by omega, ↓reduceIte]
    rw [show 97 + (c.toNat - 97 + 10 - 10) = c.toNat by omega, hc]
  · cases h

/-- The lowercase alphabet is lawful: its decoder inverts its encoder on the digits below 36. -/
theorem alphabet_lawful : alphabet.Lawful :=
  ⟨fun v hv => decodeDigit_encodeDigit ⟨v, hv⟩, encodeDigit_of_decodeDigit⟩

/-! ## Letter case -/

/-- The character of a digit is a decimal digit or a lowercase letter. -/
private theorem toLower_encodeDigit :
    ∀ v : Fin 36, (encodeDigit v).toLower = encodeDigit v ∧
      (encodeDigit v).toUpper.toLower = encodeDigit v := by
  decide

/-- Every character of an encoding is already lowercase, and lowers back from uppercase. -/
theorem toLower_of_mem_encodeList {c : Char} {bytes : List UInt8}
    (h : c ∈ BaseX.encodeList alphabet bytes) : c.toLower = c ∧ c.toUpper.toLower = c := by
  obtain ⟨v, hv, rfl⟩ := BaseX.exists_of_mem_encodeList h
  exact toLower_encodeDigit ⟨v, hv⟩

end EthLib.Networking.Encoding.Base36
