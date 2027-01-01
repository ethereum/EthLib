module

public import EthLib.Base.Base64

/-!
# Proofs: base64 is a bijection between byte strings and accepted texts

The decoder undoes the encoder, so every byte string reads back from its text.

The encoder writes back every text that the decoder accepts, so each byte string has one text.

Both hold group by group, because each six-bit value and its character determine each other.
-/

@[expose] public section

namespace EthLib.Base.Base64

/-- Every six-bit value reads back from its character. -/
theorem decodeSextet_encodeSextet : ∀ v : Fin 64, decodeSextet (encodeSextet v) = some v := by
  decide

/-- The character of a six-bit value reads back as that value. -/
theorem readSextet_encodeSextet {position : Nat} (v : Fin 64) :
    readSextet position (encodeSextet v) = .ok v.val := by
  simp only [readSextet, decodeSextet_encodeSextet v]

/-- A byte is the byte of its value. -/
private theorem ofNat_eq (b : UInt8) (n : Nat) (h : n = b.toNat) : UInt8.ofNat n = b := by
  rw [h, UInt8.ofNat_toNat]

/-- The decoder undoes the encoder, three bytes at a time. -/
theorem decodeList_encodeList {start : Nat} :
    (bytes : List UInt8) → decodeList start (encodeList bytes) = .ok bytes
  | b0 :: b1 :: b2 :: rest => by
    have h0 := b0.toNat_lt
    have h1 := b1.toNat_lt
    have h2 := b2.toNat_lt
    -- The 24 bits of the group, and its four sextets.
    generalize hn : b0.toNat * 2 ^ 16 + b1.toNat * 2 ^ 8 + b2.toNat = n
    simp only [encodeList, decodeList, hn, readSextet_encodeSextet, Fin.val_ofNat,
      decodeList_encodeList rest, bind, Except.bind, pure, Except.pure]
    rw [ofNat_eq b0 _ (by omega), ofNat_eq b1 _ (by omega), ofNat_eq b2 _ (by omega)]
  | [b0, b1] => by
    have h0 := b0.toNat_lt
    have h1 := b1.toNat_lt
    -- The 16 bits of the group, then two zero bits.
    generalize hn : b0.toNat * 2 ^ 16 + b1.toNat * 2 ^ 8 = n
    simp only [encodeList, decodeList, hn, readSextet_encodeSextet, Fin.val_ofNat,
      bind, Except.bind, pure, Except.pure]
    -- The two unused bits are zero.
    rw [ite_eq_left (by omega)]
    rw [ofNat_eq b0 _ (by omega), ofNat_eq b1 _ (by omega)]
  | [b0] => by
    have h0 := b0.toNat_lt
    -- The 8 bits of the byte, then four zero bits.
    generalize hn : b0.toNat * 2 ^ 16 = n
    simp only [encodeList, decodeList, hn, readSextet_encodeSextet, Fin.val_ofNat,
      bind, Except.bind, pure, Except.pure]
    -- The four unused bits are zero.
    rw [ite_eq_left (by omega)]
    rw [ofNat_eq b0 _ (by omega)]
  | [] => rfl

/-- Every character of an encoding is the character of a six-bit value. -/
theorem exists_of_mem_encodeList {c : Char} {bytes : List UInt8} (h : c ∈ encodeList bytes) :
    ∃ v : Fin 64, encodeSextet v = c := by
  match bytes, h with
  | _ :: _ :: _ :: _, h =>
    simp only [encodeList, List.mem_cons] at h
    rcases h with rfl | rfl | rfl | rfl | h
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact exists_of_mem_encodeList h
  | [_, _], h =>
    simp only [encodeList, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  | [_], h =>
    simp only [encodeList, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> exact ⟨_, rfl⟩
  | [], h => simp [encodeList] at h

/-- A byte string has its bits in characters, six bits each, rounded up. -/
theorem length_encodeList :
    (bytes : List UInt8) → (encodeList bytes).length = (4 * bytes.length + 2) / 3
  | _ :: _ :: _ :: rest => by
    simp only [encodeList, List.length_cons, length_encodeList rest]
    omega
  | [_, _] => by simp [encodeList]
  | [_] => by simp [encodeList]
  | [] => by simp [encodeList]

/-- The decoder undoes the encoder: every byte string reads back from its text. -/
theorem decode_encode (bytes : ByteArray) : decode (encode bytes) = .ok bytes := by
  simp only [decode, encode, String.toList_ofList, decodeList_encodeList, bind, Except.bind,
    pure, Except.pure]

/-! ## The decoder accepts only what the encoder writes -/

/-- A character that reads as a value is the character of that value. -/
theorem encodeSextet_of_decodeSextet {c : Char} {v : Fin 64} (h : decodeSextet c = some v) :
    encodeSextet v = c := by
  -- The code points of the ends of the three ranges, as numerals for `omega`.
  have hA : 'A'.toNat = 65 := rfl
  have hZ : 'Z'.toNat = 90 := rfl
  have ha : 'a'.toNat = 97 := rfl
  have hz : 'z'.toNat = 122 := rfl
  have h0 : '0'.toNat = 48 := rfl
  have h9 : '9'.toNat = 57 := rfl
  have hc : Char.ofNat c.toNat = c := Char.ofNat_toNat c
  unfold decodeSextet at h
  -- The uppercase letters.
  by_cases rA : 'A'.toNat ≤ c.toNat ∧ c.toNat ≤ 'Z'.toNat
  · rw [dite_eq_left rA] at h
    cases h
    rw [hA, hZ] at rA
    simp only [encodeSextet, hA, show c.toNat - 65 < 26 by omega, ↓reduceIte]
    rw [show 65 + (c.toNat - 65) = c.toNat by omega, hc]
  rw [dite_eq_right rA] at h
  -- The lowercase letters.
  by_cases ra : 'a'.toNat ≤ c.toNat ∧ c.toNat ≤ 'z'.toNat
  · rw [dite_eq_left ra] at h
    cases h
    rw [ha, hz] at ra
    simp only [encodeSextet, ha, show ¬ c.toNat - 97 + 26 < 26 by omega,
      show c.toNat - 97 + 26 < 52 by omega, ↓reduceIte]
    rw [show 97 + (c.toNat - 97 + 26 - 26) = c.toNat by omega, hc]
  rw [dite_eq_right ra] at h
  -- The digits.
  by_cases r0 : '0'.toNat ≤ c.toNat ∧ c.toNat ≤ '9'.toNat
  · rw [dite_eq_left r0] at h
    cases h
    rw [h0, h9] at r0
    simp only [encodeSextet, h0, show ¬ c.toNat - 48 + 52 < 26 by omega,
      show ¬ c.toNat - 48 + 52 < 52 by omega, show c.toNat - 48 + 52 < 62 by omega, ↓reduceIte]
    rw [show 48 + (c.toNat - 48 + 52 - 52) = c.toNat by omega, hc]
  rw [dite_eq_right r0] at h
  -- The two symbols.
  by_cases rm : c = '-'
  · rw [ite_eq_left rm] at h
    cases h
    exact rm.symm
  rw [ite_eq_right rm] at h
  by_cases ru : c = '_'
  · rw [ite_eq_left ru] at h
    cases h
    exact ru.symm
  rw [ite_eq_right ru] at h
  cases h

/-- A character reads as a six-bit value exactly when it is the character of that value.

So the characters of the 64 values are the characters that the decoder accepts. -/
theorem decodeSextet_eq_some_iff {c : Char} {v : Fin 64} :
    decodeSextet c = some v ↔ encodeSextet v = c := by
  constructor
  · exact encodeSextet_of_decodeSextet
  · rintro rfl
    exact decodeSextet_encodeSextet v

/-- Two six-bit values with the same character are equal. -/
theorem encodeSextet_injective : Function.Injective encodeSextet := fun v w h =>
  Option.some.inj (by rw [← decodeSextet_encodeSextet v, h, decodeSextet_encodeSextet])

/-- A character that reads as a value is the character of that value, which is below 64. -/
theorem encodeSextet_of_readSextet {position : Nat} {c : Char} {v : Nat}
    (h : readSextet position c = .ok v) :
    ∃ hv : v < 64, encodeSextet ⟨v, hv⟩ = c := by
  unfold readSextet at h
  split at h
  · rename_i s hs
    cases h
    exact ⟨s.isLt, encodeSextet_of_decodeSextet hs⟩
  · cases h

/-- The six-bit value cut from `x` is `v` when the low six bits of `x` are `v`. -/
private theorem ofNat_eq_mk {x v : Nat} (hv : v < 64) (hx : x % 64 = v) :
    Fin.ofNat 64 x = ⟨v, hv⟩ :=
  Fin.ext (by simp only [Fin.val_ofNat, hx])

/-- The value of a byte written from `k`. -/
private theorem toNat_ofNat (k : Nat) : (UInt8.ofNat k).toNat = k % 256 := UInt8.toNat_ofNat'

/-- Three bytes cut from 24 bits encode as the four sextets of those bits. -/
private theorem encodeList_three (n : Nat) (hn : n < 2 ^ 24) (rest : List UInt8) :
    encodeList (UInt8.ofNat (n / 2 ^ 16) :: UInt8.ofNat (n / 2 ^ 8 % 256) :: UInt8.ofNat (n % 256)
      :: rest)
      = encodeSextet (Fin.ofNat 64 (n / 2 ^ 18)) :: encodeSextet (Fin.ofNat 64 (n / 2 ^ 12)) ::
        encodeSextet (Fin.ofNat 64 (n / 2 ^ 6)) :: encodeSextet (Fin.ofNat 64 n) ::
          encodeList rest := by
  simp only [encodeList, toNat_ofNat]
  rw [show n / 2 ^ 16 % 256 * 2 ^ 16 + n / 2 ^ 8 % 256 % 256 * 2 ^ 8 + n % 256 % 256 = n
    by omega]

/-- Two bytes cut from 24 bits whose low 8 bits are zero encode as three sextets. -/
private theorem encodeList_two (n : Nat) (hn : n < 2 ^ 24) (hz : n % 2 ^ 8 = 0) :
    encodeList [UInt8.ofNat (n / 2 ^ 16), UInt8.ofNat (n / 2 ^ 8 % 256)]
      = [encodeSextet (Fin.ofNat 64 (n / 2 ^ 18)), encodeSextet (Fin.ofNat 64 (n / 2 ^ 12)),
        encodeSextet (Fin.ofNat 64 (n / 2 ^ 6))] := by
  simp only [encodeList, toNat_ofNat]
  rw [show n / 2 ^ 16 % 256 * 2 ^ 16 + n / 2 ^ 8 % 256 % 256 * 2 ^ 8 = n by omega]

/-- One byte cut from 24 bits whose low 16 bits are zero encodes as two sextets. -/
private theorem encodeList_one (n : Nat) (hn : n < 2 ^ 24) (hz : n % 2 ^ 16 = 0) :
    encodeList [UInt8.ofNat (n / 2 ^ 16)]
      = [encodeSextet (Fin.ofNat 64 (n / 2 ^ 18)), encodeSextet (Fin.ofNat 64 (n / 2 ^ 12))] := by
  simp only [encodeList, toNat_ofNat]
  rw [show n / 2 ^ 16 % 256 * 2 ^ 16 = n by omega]

/-- The encoder writes back every list of characters that the decoder accepts. -/
theorem encodeList_decodeList {start : Nat} :
    (text : List Char) → (bytes : List UInt8) → decodeList start text = .ok bytes →
      encodeList bytes = text
  | c0 :: c1 :: c2 :: c3 :: rest, bytes, h => by
    simp only [decodeList, bind, Except.bind, pure, Except.pure] at h
    split at h; · cases h
    rename_i s0 h0
    split at h; · cases h
    rename_i s1 h1
    split at h; · cases h
    rename_i s2 h2
    split at h; · cases h
    rename_i s3 h3
    split at h; · cases h
    rename_i tail ht
    cases h
    obtain ⟨l0, e0⟩ := encodeSextet_of_readSextet h0
    obtain ⟨l1, e1⟩ := encodeSextet_of_readSextet h1
    obtain ⟨l2, e2⟩ := encodeSextet_of_readSextet h2
    obtain ⟨l3, e3⟩ := encodeSextet_of_readSextet h3
    rw [encodeList_three _ (by omega), encodeList_decodeList rest tail ht]
    -- Each sextet comes back from the 24 bits.
    rw [ofNat_eq_mk l0 (show (s0 * 2 ^ 18 + s1 * 2 ^ 12 + s2 * 2 ^ 6 + s3) / 2 ^ 18 % 64 = s0
        by omega),
      ofNat_eq_mk l1 (show (s0 * 2 ^ 18 + s1 * 2 ^ 12 + s2 * 2 ^ 6 + s3) / 2 ^ 12 % 64 = s1
        by omega),
      ofNat_eq_mk l2 (show (s0 * 2 ^ 18 + s1 * 2 ^ 12 + s2 * 2 ^ 6 + s3) / 2 ^ 6 % 64 = s2
        by omega),
      ofNat_eq_mk l3 (show (s0 * 2 ^ 18 + s1 * 2 ^ 12 + s2 * 2 ^ 6 + s3) % 64 = s3 by omega),
      e0, e1, e2, e3]
  | [c0, c1, c2], bytes, h => by
    simp only [decodeList, bind, Except.bind, pure, Except.pure] at h
    split at h; · cases h
    rename_i s0 h0
    split at h; · cases h
    rename_i s1 h1
    split at h; · cases h
    rename_i s2 h2
    split at h
    · rename_i hz
      cases h
      obtain ⟨l0, e0⟩ := encodeSextet_of_readSextet h0
      obtain ⟨l1, e1⟩ := encodeSextet_of_readSextet h1
      obtain ⟨l2, e2⟩ := encodeSextet_of_readSextet h2
      rw [encodeList_two _ (by omega) hz]
      rw [ofNat_eq_mk l0 (show (s0 * 2 ^ 18 + s1 * 2 ^ 12 + s2 * 2 ^ 6) / 2 ^ 18 % 64 = s0
          by omega),
        ofNat_eq_mk l1 (show (s0 * 2 ^ 18 + s1 * 2 ^ 12 + s2 * 2 ^ 6) / 2 ^ 12 % 64 = s1
          by omega),
        ofNat_eq_mk l2 (show (s0 * 2 ^ 18 + s1 * 2 ^ 12 + s2 * 2 ^ 6) / 2 ^ 6 % 64 = s2
          by omega),
        e0, e1, e2]
    · cases h
  | [c0, c1], bytes, h => by
    simp only [decodeList, bind, Except.bind, pure, Except.pure] at h
    split at h; · cases h
    rename_i s0 h0
    split at h; · cases h
    rename_i s1 h1
    split at h
    · rename_i hz
      cases h
      obtain ⟨l0, e0⟩ := encodeSextet_of_readSextet h0
      obtain ⟨l1, e1⟩ := encodeSextet_of_readSextet h1
      rw [encodeList_one _ (by omega) hz]
      rw [ofNat_eq_mk l0 (show (s0 * 2 ^ 18 + s1 * 2 ^ 12) / 2 ^ 18 % 64 = s0 by omega),
        ofNat_eq_mk l1 (show (s0 * 2 ^ 18 + s1 * 2 ^ 12) / 2 ^ 12 % 64 = s1 by omega), e0, e1]
    · cases h
  | [_], _, h => by cases h
  | [], bytes, h => by
    simp only [decodeList, pure, Except.pure] at h
    cases h
    rfl

/-- The encoder writes back every text that the decoder accepts. -/
theorem encode_decode (text : String) (bytes : ByteArray) (h : decode text = .ok bytes) :
    encode bytes = text := by
  simp only [decode, bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  rename_i list hlist
  cases h
  simp only [encode, encodeList_decodeList _ _ hlist, String.ofList_toList]

end EthLib.Base.Base64
