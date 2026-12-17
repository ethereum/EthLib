module

public import EthLib.Networking.Encoding.Base58
public import EthLib.Base.Proofs.ByteOrder

/-!
# Proofs: base58 is a bijection between byte strings and texts of its alphabet

The decoder undoes the encoder, so every byte string reads back from its text.

The encoder writes back every text that the decoder accepts, so each byte string has one text.
-/

@[expose] public section

namespace EthLib.Networking.Encoding.Base58

open EthLib.Base

/-! ## Characters and numbers -/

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

/-- The character `1` is the digit 0, and no other digit below 58. -/
theorem encodeDigit_eq_one_iff {v : Nat} (hv : v < 58) : encodeDigit v = '1' ↔ v = 0 := by
  constructor
  · intro h
    have := decodeDigit_encodeDigit ⟨v, hv⟩
    rw [h] at this
    exact (Option.some.inj this).symm
  · rintro rfl
    rfl

/-- The digits of a positive number: those of its quotient by 58, then its remainder. -/
theorem digits_of_ne_zero {n : Nat} (h : n ≠ 0) :
    digits n = digits (n / 58) ++ [encodeDigit (n % 58)] := by
  rw [digits]
  simp only [h, ↓reduceIte]

/-- Reading characters in two parts reads the first part, then the second from its value. -/
theorem value_append (start acc : Nat) (xs ys : List Char) :
    value start acc (xs ++ ys) =
      (value start acc xs).bind fun a => value (start + xs.length) a ys := by
  induction xs generalizing start acc with
  | nil => simp [value, pure, Except.pure, Except.bind]
  | cons c rest ih =>
    simp only [List.cons_append, value, List.length_cons]
    cases decodeDigit c with
    | none => simp [throw, throwThe, MonadExceptOf.throw, Except.bind]
    | some v =>
      simp only [Except.bind]
      rw [ih]
      simp only [Nat.add_assoc, Nat.add_comm 1]
      cases value (start + 1) (acc * 58 + v) rest <;> rfl

/-- The digits of a number read back as that number, after `acc`. -/
theorem value_digits (start acc n : Nat) :
    value start acc (digits n) = .ok (acc * 58 ^ (digits n).length + n) := by
  induction n using Nat.strongRecOn generalizing start acc with
  | ind n ih =>
    by_cases h : n = 0
    · subst h
      simp [digits, value, pure, Except.pure]
    · have hlt : n / 58 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h) (by omega)
      rw [digits_of_ne_zero h, value_append, ih _ hlt]
      have hd := decodeDigit_encodeDigit ⟨n % 58, Nat.mod_lt n (by omega)⟩
      simp only [Except.bind, value, hd, pure, Except.pure, List.length_append,
        List.length_singleton, Nat.pow_succ]
      congr 1
      have := Nat.div_add_mod n 58
      generalize 58 ^ (digits (n / 58)).length = p
      rw [Nat.add_mul, Nat.mul_assoc]
      generalize acc * (p * 58) = q
      omega

/-- The digits of a number do not start with `1`, the digit 0. -/
theorem head_digits_ne_one (n : Nat) : ∀ c ∈ (digits n).head?, c ≠ '1' := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n = 0
    · subst h
      simp [digits]
    · rw [digits_of_ne_zero h]
      by_cases hq : n / 58 = 0
      · -- One digit, `n` itself, which is not 0.
        have hn : n % 58 = n := Nat.mod_eq_of_lt (by omega)
        rw [hq]
        simp only [digits, ↓reduceIte, List.nil_append, List.head?_cons, Option.mem_def,
          Option.some.injEq, forall_eq', ne_eq]
        rw [encodeDigit_eq_one_iff (Nat.mod_lt n (by omega)), hn]
        exact h
      · -- The highest digit is the highest digit of the quotient.
        have hne : digits (n / 58) ≠ [] := by
          rw [digits_of_ne_zero hq]
          simp
        obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne
        have := ih (n / 58) (Nat.div_lt_self (Nat.pos_of_ne_zero h) (by omega))
        rw [hx] at this ⊢
        simpa using this

/-- The characters that read as a number, with no leading `1`, are the digits of that number. -/
theorem digits_of_value {start : Nat} {chars : List Char} {n : Nat}
    (h : value start 0 chars = .ok n) (hhead : ∀ c ∈ chars.head?, c ≠ '1') :
    digits n = chars := by
  obtain ⟨l, rfl⟩ : ∃ l, chars = l.reverse := ⟨chars.reverse, by simp⟩
  induction l generalizing n with
  | nil =>
    simp only [List.reverse_nil, value, pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp [digits]
  | cons c front ih =>
    rw [List.reverse_cons] at h hhead ⊢
    rw [value_append] at h
    cases hf : value start 0 front.reverse with
    | error e => simp [hf, Except.bind] at h
    | ok m =>
      simp only [hf, Except.bind, value] at h
      cases hc : decodeDigit c with
      | none => simp [hc, throw, throwThe, MonadExceptOf.throw] at h
      | some v =>
        simp only [hc, pure, Except.pure, Except.ok.injEq] at h
        subst h
        obtain ⟨hv, henc⟩ := encodeDigit_of_decodeDigit hc
        -- The front has no leading `1` either, so it is the digits of its value.
        have hfront : ∀ d ∈ front.reverse.head?, d ≠ '1' := by
          cases hfr : front.reverse with
          | nil => simp
          | cons d rest => simpa [hfr] using hhead
        have ihm := ih hf hfront
        -- The number is not zero.
        --
        -- A nonempty front is positive, and a lone character other than `1` is a positive digit.
        have hpos : m * 58 + v ≠ 0 := by
          cases hfr : front.reverse with
          | nil =>
            have hc1 : c ≠ '1' := by simpa [hfr] using hhead
            have : v ≠ 0 := fun h0 => hc1 (by rw [← henc, h0]; rfl)
            omega
          | cons d rest =>
            have : m ≠ 0 := fun h0 => by
              rw [h0, hfr] at ihm
              simp [digits] at ihm
            omega
        rw [digits_of_ne_zero hpos, show (m * 58 + v) / 58 = m by omega,
          show (m * 58 + v) % 58 = v by omega, ihm, henc]

/-! ## Leading zeros -/

/-- A run of `k` copies of `a`, then a list that does not start with `a`, splits at `k`. -/
private theorem takeWhile_replicate_append {α : Type} [BEq α] [LawfulBEq α] (a : α) (k : Nat)
    {rest : List α} (h : ∀ b ∈ rest.head?, b ≠ a) :
    (List.replicate k a ++ rest).takeWhile (· == a) = List.replicate k a ∧
      (List.replicate k a ++ rest).dropWhile (· == a) = rest := by
  induction k with
  | zero =>
    cases rest with
    | nil => simp
    | cons b rest =>
      have hb : b ≠ a := h b (by simp)
      simp [hb]
  | succ k ih =>
    simp [List.replicate_succ, ih.1, ih.2]

/-- The leading run of copies of `a` in a list is a replicate of `a`. -/
private theorem takeWhile_beq_eq_replicate {α : Type} [BEq α] [LawfulBEq α] (a : α)
    (l : List α) :
    l.takeWhile (· == a) = List.replicate (l.takeWhile (· == a)).length a := by
  apply List.eq_replicate_iff.mpr
  refine ⟨rfl, fun b hb => ?_⟩
  simpa using List.all_eq_true.mp (List.all_takeWhile (p := (· == a)) (l := l)) b hb

/-- After its leading run, a list does not start with `a`. -/
private theorem head_dropWhile_beq_ne {α : Type} [BEq α] [LawfulBEq α] (a : α) (l : List α) :
    ∀ b ∈ (l.dropWhile (· == a)).head?, b ≠ a := by
  intro b hb
  have := List.head?_dropWhile_not (· == a) l
  rw [Option.mem_def] at hb
  rw [hb] at this
  simpa using this

/-- A leading zero byte is a leading `1`. -/
theorem encodeList_cons_zero (bytes : List UInt8) :
    encodeList (0 :: bytes) = '1' :: encodeList bytes := by
  simp [encodeList, List.replicate_succ]

/-! ## Round trips -/

/-- The decoder undoes the encoder. -/
theorem decodeList_encodeList (bytes : List UInt8) :
    decodeList (encodeList bytes) = .ok bytes := by
  have hrest := head_dropWhile_beq_ne (0 : UInt8) bytes
  -- The bytes are their leading zero bytes, then the rest.
  have hbytes : List.replicate (bytes.takeWhile (· == 0)).length 0
      ++ bytes.dropWhile (· == 0) = bytes := by
    rw [← takeWhile_beq_eq_replicate 0 bytes]
    exact List.takeWhile_append_dropWhile
  -- The digits of the rest do not start with `1`, so the decoder counts the `1` of the zeros.
  obtain ⟨htake, hdrop⟩ := takeWhile_replicate_append '1' (bytes.takeWhile (· == 0)).length
    (head_digits_ne_one (ByteOrder.ofBE (bytes.dropWhile (· == 0))))
  simp only [decodeList, encodeList, htake, hdrop, List.length_replicate, value_digits,
    Nat.zero_mul, Nat.zero_add, bind, Except.bind, pure, Except.pure]
  -- The rest has no leading zero byte, so its number takes as many bytes.
  rw [ByteOrder.toList_toBE_ofBE_of_length (ByteOrder.byteLength_ofBE hrest).symm, hbytes]

/-- The encoder writes back every list of characters that the decoder accepts. -/
theorem encodeList_of_decodeList {chars : List Char} {bytes : List UInt8}
    (h : decodeList chars = .ok bytes) : encodeList bytes = chars := by
  unfold decodeList at h
  cases hv : value (chars.takeWhile (· == '1')).length 0 (chars.dropWhile (· == '1')) with
  | error e => simp [hv, bind, Except.bind] at h
  | ok n =>
    simp only [hv, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    subst h
    obtain ⟨htake, hdrop⟩ := takeWhile_replicate_append (0 : UInt8)
      (chars.takeWhile (· == '1')).length
      (ByteOrder.head_toBE_byteLength_ne_zero n)
    have hdigits := digits_of_value hv (head_dropWhile_beq_ne '1' chars)
    simp only [encodeList, htake, hdrop, List.length_replicate, ByteOrder.ofBE_toBE_byteLength,
      hdigits]
    rw [← takeWhile_beq_eq_replicate '1' chars]
    exact List.takeWhile_append_dropWhile

/-- The decoder undoes the encoder, on byte strings and texts. -/
theorem decode_encode (bytes : ByteArray) : decode (encode bytes) = .ok bytes := by
  simp only [decode, encode, String.toList_ofList, decodeList_encodeList, bind, Except.bind,
    pure, Except.pure]

/-- The encoder writes back every text that the decoder accepts. -/
theorem encode_decode {text : String} {bytes : ByteArray} (h : decode text = .ok bytes) :
    encode bytes = text := by
  simp only [decode, bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  rename_i list hlist
  cases h
  simp only [encode, encodeList_of_decodeList hlist, String.ofList_toList]

end EthLib.Networking.Encoding.Base58
