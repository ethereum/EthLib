module

public import EthLib.Networking.Encoding.BaseX
public import EthLib.Base.Proofs.ByteOrder
public import EthLib.Base.Proofs.List

/-!
# Proofs: a big-number encoding is a bijection between byte strings and texts of its alphabet

The alphabet must be lawful: its decoder inverts its encoder on the digits below the radix.

The decoder undoes the encoder, so every byte string reads back from its text.

The encoder writes back every text that the decoder accepts, so each byte string has one text.

The decoder refuses a text only at a character outside the alphabet, so it accepts all others.
-/

@[expose] public section

namespace EthLib.Networking.Encoding.BaseX

open EthLib.Base

/-- An alphabet whose decoder inverts its encoder on the digits below the radix. -/
structure Alphabet.Lawful (A : Alphabet) : Prop where
  /-- Every digit below the radix reads back from its character. -/
  decodeDigit_encodeDigit : ∀ v < A.radix, A.decodeDigit (A.encodeDigit v) = some v
  /-- A character that reads as a value is the character of that value, below the radix. -/
  encodeDigit_of_decodeDigit :
    ∀ {c : Char} {v : Nat}, A.decodeDigit c = some v → v < A.radix ∧ A.encodeDigit v = c

variable {A : Alphabet}

/-! ## Characters and numbers -/

/-- The radix is positive. -/
private theorem radix_pos (A : Alphabet) : 0 < A.radix := by
  have := A.two_le_radix
  omega

/-- The digits in front of a list are the digits of the number, then the list. -/
private theorem digitsOnto_eq_append (n : Nat) (acc : List Char) :
    digitsOnto A n acc = digits A n ++ acc := by
  induction n using Nat.strongRecOn generalizing acc with
  | ind n ih =>
    by_cases h : n = 0
    · subst h
      rw [digits, digitsOnto.eq_def A 0 acc, digitsOnto.eq_def A 0 []]
      simp
    · have hlt : n / A.radix < n := Nat.div_lt_self (Nat.pos_of_ne_zero h) A.two_le_radix
      rw [digits, digitsOnto.eq_def A n acc, digitsOnto.eq_def A n []]
      simp only [h, ↓reduceIte]
      rw [ih _ hlt, ih _ hlt]
      simp

/-- The digits of a positive number: those of its quotient by the radix, then its remainder. -/
theorem digits_of_ne_zero {n : Nat} (h : n ≠ 0) :
    digits A n = digits A (n / A.radix) ++ [A.encodeDigit (n % A.radix)] := by
  rw [digits, digitsOnto.eq_def A n []]
  simp only [h, ↓reduceIte]
  rw [digitsOnto_eq_append]

/-- Zero has no digits. -/
theorem digits_zero : digits A 0 = [] := by
  rw [digits, digitsOnto.eq_def A 0 []]
  simp

/-- Reading characters in two parts reads the first part, then the second from its value. -/
private theorem value_append (start acc : Nat) (xs ys : List Char) :
    value A start acc (xs ++ ys) =
      (value A start acc xs).bind fun a => value A (start + xs.length) a ys := by
  induction xs generalizing start acc with
  | nil => simp [value, pure, Except.pure, Except.bind]
  | cons c rest ih =>
    simp only [List.cons_append, value, List.length_cons]
    cases A.decodeDigit c with
    | none => simp [throw, throwThe, MonadExceptOf.throw, Except.bind]
    | some v =>
      simp only [Except.bind]
      rw [ih]
      simp only [Nat.add_assoc, Nat.add_comm 1]
      cases value A (start + 1) (acc * A.radix + v) rest <;> rfl

/-- The digits of a number read back as that number, after `acc`. -/
private theorem value_digits (hA : A.Lawful) (start acc n : Nat) :
    value A start acc (digits A n) = .ok (acc * A.radix ^ (digits A n).length + n) := by
  induction n using Nat.strongRecOn generalizing start acc with
  | ind n ih =>
    by_cases h : n = 0
    · subst h
      simp [digits_zero, value, pure, Except.pure]
    · have hlt : n / A.radix < n := Nat.div_lt_self (Nat.pos_of_ne_zero h) A.two_le_radix
      rw [digits_of_ne_zero h, value_append, ih _ hlt]
      have hd := hA.decodeDigit_encodeDigit (n % A.radix) (Nat.mod_lt n (radix_pos A))
      simp only [Except.bind, value, hd, pure, Except.pure, List.length_append,
        List.length_singleton, Nat.pow_succ]
      congr 1
      rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc, Nat.div_add_mod']

/-- Two digits below the radix with one character are one digit. -/
private theorem encodeDigit_inj (hA : A.Lawful) {v w : Nat} (hv : v < A.radix) (hw : w < A.radix)
    (h : A.encodeDigit v = A.encodeDigit w) : v = w := by
  have := hA.decodeDigit_encodeDigit v hv
  rw [h, hA.decodeDigit_encodeDigit w hw] at this
  exact (Option.some.inj this).symm

/-- The digits of a number do not start with the zero digit. -/
private theorem head_digits_ne_zero (hA : A.Lawful) (n : Nat) :
    ∀ c ∈ (digits A n).head?, c ≠ A.encodeDigit 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n = 0
    · subst h
      simp [digits_zero]
    · have hlt : n / A.radix < n := Nat.div_lt_self (Nat.pos_of_ne_zero h) A.two_le_radix
      rw [digits_of_ne_zero h]
      by_cases hq : n / A.radix = 0
      · -- One digit, `n` itself, which is not 0.
        have hn : n < A.radix := by
          rcases Nat.lt_or_ge n A.radix with hn | hn
          · exact hn
          · exact absurd hq (Nat.ne_of_gt (Nat.div_pos hn (radix_pos A)))
        rw [hq, digits_zero, List.nil_append, Nat.mod_eq_of_lt hn]
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq']
        exact fun he => h (encodeDigit_inj hA hn (radix_pos A) he)
      · -- The highest digit is the highest digit of the quotient.
        have hne : digits A (n / A.radix) ≠ [] := by
          rw [digits_of_ne_zero hq]
          simp
        obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne
        have := ih (n / A.radix) hlt
        rw [hx] at this ⊢
        simpa using this

/-- The characters that read as a number, with no leading zero digit, are its digits. -/
private theorem digits_of_value (hA : A.Lawful) {start : Nat} {chars : List Char} {n : Nat}
    (h : value A start 0 chars = .ok n) (hhead : ∀ c ∈ chars.head?, c ≠ A.encodeDigit 0) :
    digits A n = chars := by
  obtain ⟨l, rfl⟩ : ∃ l, chars = l.reverse := ⟨chars.reverse, by simp⟩
  induction l generalizing n with
  | nil =>
    simp only [List.reverse_nil, value, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact digits_zero
  | cons c front ih =>
    rw [List.reverse_cons] at h hhead ⊢
    rw [value_append] at h
    cases hf : value A start 0 front.reverse with
    | error e => simp [hf, Except.bind] at h
    | ok m =>
      simp only [hf, Except.bind, value] at h
      cases hc : A.decodeDigit c with
      | none => simp [hc, throw, throwThe, MonadExceptOf.throw] at h
      | some v =>
        simp only [hc, pure, Except.pure, Except.ok.injEq] at h
        subst h
        obtain ⟨hv, henc⟩ := hA.encodeDigit_of_decodeDigit hc
        -- The front has no leading zero digit either, so it is the digits of its value.
        have hfront : ∀ d ∈ front.reverse.head?, d ≠ A.encodeDigit 0 := by
          cases hfr : front.reverse with
          | nil => simp
          | cons d rest => simpa [hfr] using hhead
        have ihm := ih hf hfront
        -- The number is not zero.
        --
        -- A nonempty front is positive, and a lone character other than zero is a positive digit.
        have hpos : m * A.radix + v ≠ 0 := by
          cases hfr : front.reverse with
          | nil =>
            have hc0 : c ≠ A.encodeDigit 0 := by simpa [hfr] using hhead
            have : v ≠ 0 := fun h0 => hc0 (by rw [← henc, h0])
            omega
          | cons d rest =>
            have : m ≠ 0 := fun h0 => by
              rw [h0, hfr, digits_zero] at ihm
              simp at ihm
            have := Nat.mul_pos (Nat.pos_of_ne_zero this) (radix_pos A)
            omega
        have hdiv : (m * A.radix + v) / A.radix = m := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (radix_pos A), Nat.div_eq_of_lt hv,
            Nat.zero_add]
        have hmod : (m * A.radix + v) % A.radix = v := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]
        rw [digits_of_ne_zero hpos, hdiv, hmod, ihm, henc]

/-- Every character of the digits of a number is the character of a digit below the radix. -/
private theorem exists_of_mem_digits {c : Char} (n : Nat) (h : c ∈ digits A n) :
    ∃ v < A.radix, A.encodeDigit v = c := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n = 0
    · subst hn
      simp [digits_zero] at h
    · rw [digits_of_ne_zero hn, List.mem_append, List.mem_singleton] at h
      rcases h with h | rfl
      · exact ih _ (Nat.div_lt_self (Nat.pos_of_ne_zero hn) A.two_le_radix) h
      · exact ⟨n % A.radix, Nat.mod_lt n (radix_pos A), rfl⟩

/-! ## Characters of a text -/

/-- Every character of an encoding is the character of a digit below the radix. -/
theorem exists_of_mem_encodeList {c : Char} {bytes : List UInt8} (h : c ∈ encodeList A bytes) :
    ∃ v < A.radix, A.encodeDigit v = c := by
  rw [encodeList, List.mem_append] at h
  rcases h with h | h
  · exact ⟨0, radix_pos A, (List.eq_of_mem_replicate h).symm⟩
  · exact exists_of_mem_digits _ h

/-- A leading zero byte is a leading zero digit. -/
theorem encodeList_cons_zero (bytes : List UInt8) :
    encodeList A (0 :: bytes) = A.encodeDigit 0 :: encodeList A bytes := by
  simp [encodeList, List.replicate_succ]

/-- A number below the radix to the power `k` has at most `k` digits. -/
theorem length_digits_le {n k : Nat} (h : n < A.radix ^ k) : (digits A n).length ≤ k := by
  induction k generalizing n with
  | zero =>
    obtain rfl : n = 0 := by simpa using h
    simp [digits_zero]
  | succ k ih =>
    by_cases h0 : n = 0
    · simp [h0, digits_zero]
    · rw [digits_of_ne_zero h0, List.length_append, List.length_singleton]
      have hq : n / A.radix < A.radix ^ k :=
        (Nat.div_lt_iff_lt_mul (radix_pos A)).mpr (by rwa [← Nat.pow_succ])
      have := ih hq
      omega

/-- The digits of a number start with the digits of its quotient by a power of the radix. -/
theorem digits_div_pow_prefix (n k : Nat) : digits A (n / A.radix ^ k) <+: digits A n := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine List.IsPrefix.trans ?_ ih
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    by_cases h : n / A.radix ^ k = 0
    · rw [h, Nat.zero_div, digits_zero]
      exact List.nil_prefix
    · rw [digits_of_ne_zero h]
      exact List.prefix_append _ _

/-- A text has at most one character per byte, plus `k` digits when `256 ^ size ≤ radix ^ k`. -/
theorem length_encodeList_le {bytes : List UInt8} {k : Nat}
    (hk : 256 ^ bytes.length ≤ A.radix ^ k) : (encodeList A bytes).length ≤ bytes.length + k := by
  have hzeros : (bytes.takeWhile (· == 0)).length ≤ bytes.length :=
    (List.takeWhile_sublist _).length_le
  have hrest : 256 ^ (bytes.dropWhile (· == 0)).length ≤ 256 ^ bytes.length :=
    Nat.pow_le_pow_right (by omega) (List.dropWhile_sublist _).length_le
  have hdigits := length_digits_le (A := A)
    (Nat.lt_of_lt_of_le (ByteOrder.ofBE_lt (bytes.dropWhile (· == 0))) (Nat.le_trans hrest hk))
  simp only [encodeList, List.length_append, List.length_replicate]
  omega

/-- A value refused at a position holds a character outside the alphabet there. -/
private theorem value_eq_error {i start acc : Nat} {c : Char} {chars : List Char}
    (h : value A start acc chars = .error (.invalidChar i c)) :
    start ≤ i ∧ chars[i - start]? = some c ∧ A.decodeDigit c = none := by
  induction chars generalizing start acc with
  | nil => simp [value, pure, Except.pure] at h
  | cons d rest ih =>
    simp only [value] at h
    cases hd : A.decodeDigit d with
    | none =>
      simp only [hd, throw, throwThe, MonadExceptOf.throw, Except.error.injEq,
        BaseXError.invalidChar.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [hd]
    | some v =>
      simp only [hd] at h
      obtain ⟨hle, hget, hnone⟩ := ih h
      refine ⟨by omega, ?_, hnone⟩
      rw [show i - start = (i - (start + 1)) + 1 by omega, List.getElem?_cons_succ]
      exact hget

/-- A refused text has a character outside the alphabet at the position of the error. -/
theorem decodeList_eq_error {start i : Nat} {chars : List Char} {c : Char}
    (h : decodeList A start chars = .error (.invalidChar i c)) :
    start ≤ i ∧ chars[i - start]? = some c ∧ A.decodeDigit c = none := by
  unfold decodeList at h
  generalize hz : (chars.takeWhile (· == A.encodeDigit 0)).length = zeros at h
  cases hv : value A (start + zeros) 0 (chars.dropWhile (· == A.encodeDigit 0)) with
  | ok n => simp [hv, bind, Except.bind, pure, Except.pure] at h
  | error e =>
    simp only [hv, bind, Except.bind, Except.error.injEq] at h
    subst h
    obtain ⟨hle, hget, hnone⟩ := value_eq_error hv
    refine ⟨by omega, ?_, hnone⟩
    -- The text is its leading zero digits, then the rest that the value reads.
    rw [← List.takeWhile_append_dropWhile (p := (· == A.encodeDigit 0)) (l := chars),
      List.getElem?_append_right (by omega), hz,
      show i - start - zeros = i - (start + zeros) by omega]
    exact hget

/-- A text whose characters are all in the alphabet is accepted. -/
theorem exists_decodeList_eq_ok {start : Nat} {chars : List Char}
    (h : ∀ c ∈ chars, A.decodeDigit c ≠ none) : ∃ bytes, decodeList A start chars = .ok bytes := by
  cases hd : decodeList A start chars with
  | ok bytes => exact ⟨bytes, rfl⟩
  | error e =>
    cases e with
    | invalidChar i c =>
      obtain ⟨-, hget, hnone⟩ := decodeList_eq_error hd
      exact absurd hnone (h c (List.mem_of_getElem? hget))

/-! ## Round trips -/

/-- The decoder undoes the encoder. -/
theorem decodeList_encodeList (hA : A.Lawful) (start : Nat) (bytes : List UInt8) :
    decodeList A start (encodeList A bytes) = .ok bytes := by
  have hrest : ∀ b ∈ (bytes.dropWhile (· == 0)).head?, b ≠ 0 := fun b hb => by
    have := List.head?_dropWhile_not (· == (0 : UInt8)) bytes
    rw [Option.mem_def.mp hb] at this
    simpa using this
  -- The bytes are their leading zero bytes, then the rest.
  have hbytes : List.replicate (bytes.takeWhile (· == 0)).length 0
      ++ bytes.dropWhile (· == 0) = bytes := by
    rw [← List.takeWhile_beq_eq_replicate 0 bytes]
    exact List.takeWhile_append_dropWhile
  -- The digits of the rest do not start with zero, so the decoder counts the zeros of the bytes.
  have hall : ∀ a ∈ List.replicate (bytes.takeWhile (· == 0)).length (A.encodeDigit 0),
      (a == A.encodeDigit 0) = true := fun a ha => by simp [List.eq_of_mem_replicate ha]
  have hstop : ∀ a ∈ (digits A (ByteOrder.ofBE (bytes.dropWhile (· == 0)))).head?,
      (a == A.encodeDigit 0) = false := fun a ha => by
    simpa using head_digits_ne_zero hA _ a ha
  simp only [decodeList, encodeList, List.takeWhile_append_of_head? hall hstop,
    List.dropWhile_append_of_head? hall hstop, List.length_replicate, value_digits hA,
    Nat.zero_mul, Nat.zero_add, bind, Except.bind, pure, Except.pure]
  -- The rest has no leading zero byte, so its number takes as many bytes.
  rw [ByteOrder.toList_toBE_ofBE_of_length (ByteOrder.byteLength_ofBE hrest).symm, hbytes]

/-- The encoder writes back every list of characters that the decoder accepts. -/
theorem encodeList_of_decodeList (hA : A.Lawful) {start : Nat} {chars : List Char}
    {bytes : List UInt8} (h : decodeList A start chars = .ok bytes) :
    encodeList A bytes = chars := by
  unfold decodeList at h
  cases hv : value A (start + (chars.takeWhile (· == A.encodeDigit 0)).length) 0
      (chars.dropWhile (· == A.encodeDigit 0)) with
  | error e => simp [hv, bind, Except.bind] at h
  | ok n =>
    simp only [hv, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    subst h
    have hall : ∀ a ∈ List.replicate (chars.takeWhile (· == A.encodeDigit 0)).length (0 : UInt8),
        (a == 0) = true := fun a ha => by simp [List.eq_of_mem_replicate ha]
    have hstop : ∀ a ∈ (ByteOrder.toBE (ByteOrder.byteLength n) n).toList.head?,
        (a == 0) = false := fun a ha => by
      simpa using ByteOrder.head_toBE_byteLength_ne_zero n a ha
    have hhead : ∀ c ∈ (chars.dropWhile (· == A.encodeDigit 0)).head?, c ≠ A.encodeDigit 0 :=
      fun c hc => by
        have := List.head?_dropWhile_not (· == A.encodeDigit 0) chars
        rw [Option.mem_def.mp hc] at this
        simpa using this
    have hdigits := digits_of_value hA hv hhead
    simp only [encodeList, List.takeWhile_append_of_head? hall hstop,
      List.dropWhile_append_of_head? hall hstop, List.length_replicate,
      ByteOrder.ofBE_toBE_byteLength, hdigits]
    rw [← List.takeWhile_beq_eq_replicate (A.encodeDigit 0) chars]
    exact List.takeWhile_append_dropWhile

/-- A positive digit below the radix has a one-character representation. -/
private theorem digits_of_lt_radix {v : Nat} (lt : v < A.radix) (nonzero : v ≠ 0) :
    digits A v = [A.encodeDigit v] := by
  rw [digits_of_ne_zero nonzero, Nat.div_eq_of_lt lt, digits_zero, Nat.mod_eq_of_lt lt]
  rfl

/-- Encoding the minimal big-endian bytes of a positive number produces its base-radix digits. -/
private theorem encodeList_toBE_byteLength {v : Nat} (nonzero : v ≠ 0) :
    encodeList A (ByteOrder.toBE (ByteOrder.byteLength v) v).toList = digits A v := by
  have length : (ByteOrder.toBE (ByteOrder.byteLength v) v).toList.length =
      ByteOrder.byteLength v := ByteOrder.length_toList_toBE _ _
  have pos : 0 < ByteOrder.byteLength v := ByteOrder.byteLength_pos nonzero
  obtain ⟨head, rest, split⟩ : ∃ head rest,
      (ByteOrder.toBE (ByteOrder.byteLength v) v).toList = head :: rest := by
    cases eq : (ByteOrder.toBE (ByteOrder.byteLength v) v).toList with
    | nil =>
      simp [eq] at length
      omega
    | cons head rest => exact ⟨head, rest, rfl⟩
  have headNeZero : head ≠ 0 :=
    ByteOrder.head_toBE_byteLength_ne_zero v head (by rw [split]; simp)
  have beqFalse : (head == (0 : UInt8)) = false := by simp [headNeZero]
  simp [encodeList, split, beqFalse]
  rw [← split, ByteOrder.ofBE_toBE_byteLength]

/-- Decoding a single character other than the zero digit yields its big-endian bytes. -/
private theorem decodeList_singleton {c : Char} {d : Nat}
    (neZero : c ≠ A.encodeDigit 0) (decoded : A.decodeDigit c = some d) :
    decodeList A 0 [c] = .ok (ByteOrder.toBE (ByteOrder.byteLength d) d).toList := by
  have beqFalse : (c == A.encodeDigit 0) = false := by simp [neZero]
  simp [decodeList, value, beqFalse, decoded, bind, Except.bind, pure, Except.pure]

/-- Decoding the two-digit representation of the radix yields its big-endian bytes. -/
private theorem decodeList_pair_one_zero {d1 d0 : Nat}
    (neZero : A.encodeDigit 1 ≠ A.encodeDigit 0)
    (decoded1 : A.decodeDigit (A.encodeDigit 1) = some d1)
    (decoded0 : A.decodeDigit (A.encodeDigit 0) = some d0) :
    decodeList A 0 [A.encodeDigit 1, A.encodeDigit 0] =
      .ok (ByteOrder.toBE (ByteOrder.byteLength (d1 * A.radix + d0))
        (d1 * A.radix + d0)).toList := by
  have beqFalse : (A.encodeDigit 1 == A.encodeDigit 0) = false := by simp [neZero]
  simp [decodeList, value, beqFalse, decoded1, decoded0, bind, Except.bind, pure, Except.pure]

/-- An alphabet is lawful exactly when both round trips hold. -/
theorem Alphabet.lawful_iff_roundtrip :
    -- The alphabet is lawful.
    A.Lawful ↔
      -- The decoder undoes the encoder on every byte string.
      (∀ bytes, decodeList A 0 (encodeList A bytes) = .ok bytes) ∧
        -- The encoder writes back every character list that the decoder accepts.
        ∀ chars bytes, decodeList A 0 chars = .ok bytes → encodeList A bytes = chars := by
  constructor
  · intro hA
    exact ⟨fun bytes => decodeList_encodeList hA 0 bytes,
      fun _ _ decoded => encodeList_of_decodeList hA decoded⟩
  · rintro ⟨decodes, encodes⟩
    have twoLe : 2 ≤ A.radix := A.two_le_radix
    -- Every positive digit below the radix reads back and differs from the zero digit.
    have posDigit : ∀ v : Nat, 0 < v → v < A.radix →
        A.decodeDigit (A.encodeDigit v) = some v ∧ A.encodeDigit v ≠ A.encodeDigit 0 := by
      intro v pos lt
      have roundtrip := decodes (ByteOrder.toBE (ByteOrder.byteLength v) v).toList
      rw [encodeList_toBE_byteLength (Nat.pos_iff_ne_zero.mp pos),
        digits_of_lt_radix lt (Nat.pos_iff_ne_zero.mp pos)] at roundtrip
      by_cases sameZero : A.encodeDigit v = A.encodeDigit 0
      · rw [sameZero] at roundtrip
        simp [decodeList, value, bind, Except.bind, pure, Except.pure] at roundtrip
        have valEq := congrArg ByteOrder.ofBE roundtrip
        rw [ByteOrder.ofBE_toBE_byteLength] at valEq
        have zeroVal : ByteOrder.ofBE [0] = 0 := ByteOrder.ofBE_eq_zero_iff.mpr (by simp)
        rw [zeroVal] at valEq
        omega
      · refine ⟨?_, sameZero⟩
        cases decoded : A.decodeDigit (A.encodeDigit v) with
        | none =>
          have beqFalse : (A.encodeDigit v == A.encodeDigit 0) = false := by simp [sameZero]
          simp [decodeList, value, beqFalse, decoded, bind, Except.bind,
            throw, throwThe, MonadExceptOf.throw] at roundtrip
        | some d =>
          rw [decodeList_singleton sameZero decoded] at roundtrip
          have valEq := congrArg ByteOrder.ofBE (Except.ok.inj roundtrip)
          rw [ByteOrder.ofBE_toBE_byteLength, ByteOrder.ofBE_toBE_byteLength] at valEq
          rw [valEq]
    have decodeEncode : ∀ v < A.radix, A.decodeDigit (A.encodeDigit v) = some v := by
      intro v lt
      by_cases zero : v = 0
      · subst zero
        obtain ⟨decoded1, neZero⟩ := posDigit 1 (by omega) (by omega)
        have roundtrip := decodes (ByteOrder.toBE (ByteOrder.byteLength A.radix) A.radix).toList
        have radixDigits : digits A A.radix = [A.encodeDigit 1, A.encodeDigit 0] := by
          rw [digits_of_ne_zero (by omega : A.radix ≠ 0), Nat.div_self (by omega),
            Nat.mod_self, digits_of_lt_radix (by omega) (by omega)]
          rfl
        rw [encodeList_toBE_byteLength (by omega : A.radix ≠ 0), radixDigits] at roundtrip
        cases decoded0 : A.decodeDigit (A.encodeDigit 0) with
        | none =>
          have beqFalse : (A.encodeDigit 1 == A.encodeDigit 0) = false := by simp [neZero]
          simp [decodeList, value, beqFalse, decoded1, decoded0, bind, Except.bind,
            throw, throwThe, MonadExceptOf.throw] at roundtrip
        | some d0 =>
          rw [decodeList_pair_one_zero neZero decoded1 decoded0] at roundtrip
          have valEq := congrArg ByteOrder.ofBE (Except.ok.inj roundtrip)
          rw [ByteOrder.ofBE_toBE_byteLength, ByteOrder.ofBE_toBE_byteLength] at valEq
          have d0Zero : d0 = 0 := by omega
          subst d0Zero
          rfl
      · exact (posDigit v (Nat.pos_of_ne_zero zero) lt).1
    refine ⟨decodeEncode, fun {c} {v} decoded => ?_⟩
    by_cases sameZero : c = A.encodeDigit 0
    · have decoded0 := decodeEncode 0 (by omega)
      rw [sameZero] at decoded
      rw [decoded0] at decoded
      have vZero : v = 0 := (Option.some.inj decoded).symm
      subst vZero
      exact ⟨by omega, sameZero.symm⟩
    · have single := decodeList_singleton sameZero decoded
      have encoded := encodes [c] _ single
      by_cases vZero : v = 0
      · subst vZero
        simp [encodeList, digits_zero] at encoded
      · rw [encodeList_toBE_byteLength vZero] at encoded
        have lt : v < A.radix := by
          rcases Nat.lt_or_ge v A.radix with lt | ge
          · exact lt
          · have quotNeZero : v / A.radix ≠ 0 :=
              Nat.pos_iff_ne_zero.mp (Nat.div_pos ge (by omega))
            rw [digits_of_ne_zero vZero] at encoded
            have lenEq := congrArg List.length encoded
            simp only [List.length_append, List.length_singleton] at lenEq
            have nonEmpty : (digits A (v / A.radix)).length ≠ 0 := by
              rw [digits_of_ne_zero quotNeZero]
              simp
            omega
        rw [digits_of_lt_radix lt vZero] at encoded
        exact ⟨lt, (List.cons.inj encoded).1⟩

end EthLib.Networking.Encoding.BaseX
