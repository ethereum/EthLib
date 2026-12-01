module

/-!
# `Base.Proofs.Digits`

Facts about decimal digit characters, `Nat.toDigits 10` and `Nat.ofDigitChars 10`.

A positive number has no leading zero, and a digit list without one is the form of its value.

Left folds of decimal digits agree with `Nat.ofDigitChars 10`.
-/

@[expose] public section

namespace EthLib.Base

/-- A digit character is the character of its value, which is below ten. -/
theorem digitChar_of_isDigit {c : Char} (digit : c.isDigit = true) :
    c.toNat - 48 < 10 ∧ (c.toNat - 48).digitChar = c := by
  have bounds := Char.isDigit_iff_toNat.mp digit
  have zero : '0'.toNat = 48 := rfl
  have nine : '9'.toNat = 57 := rfl
  refine ⟨by omega, Char.toNat_inj.mp ?_⟩
  rw [Nat.toNat_digitChar_of_lt_ten (by omega)]
  omega

/-- A positive natural number has no leading zero among its decimal digits. -/
theorem head?_toDigits_ne_zero (n : Nat) (hn : 0 < n) :
    (Nat.toDigits 10 n).head? ≠ some '0' := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [Nat.toDigits_eq_ite (by decide)]
    split
    · simp
      omega
    · have h := ih (n / 10) (by omega) (by omega)
      rw [List.head?_append]
      cases hd : Nat.toDigits 10 (n / 10) with
      | nil => exact absurd hd Nat.toDigits_ne_nil
      | cons d ds => simpa [hd] using h

/-- The decimal form of a positive number starts with a digit other than `0`. -/
theorem exists_cons_toDigits_of_pos (n : Nat) (hn : 0 < n) :
    ∃ first rest, Nat.toDigits 10 n = first :: rest ∧ first ≠ '0' := by
  obtain ⟨first, rest, eq⟩ := List.exists_cons_of_ne_nil (Nat.toDigits_ne_nil (b := 10) (n := n))
  refine ⟨first, rest, eq, fun h => head?_toDigits_ne_zero n hn ?_⟩
  simp [eq, h]

/-- A digit other than `0`, then digits, read as a positive number. -/
theorem ofDigitChars_pos {first : Char} {rest : List Char} (digit : first.isDigit = true)
    (ne : first ≠ '0') : 0 < Nat.ofDigitChars 10 (first :: rest) 0 := by
  have ⟨_, back⟩ := digitChar_of_isDigit digit
  have pos : 0 < first.toNat - 48 := by
    rcases Nat.eq_zero_or_pos (first.toNat - 48) with zero | pos
    · exact absurd (by rw [← back, zero]; simp) ne
    · exact pos
  rw [Nat.ofDigitChars_cons, Nat.ofDigitChars_eq_ofDigitChars_zero]
  have : 0 < 10 ^ rest.length := Nat.pow_pos (by decide)
  have : 0 < 10 ^ rest.length * (10 * 0 + (first.toNat - '0'.toNat)) :=
    Nat.mul_pos this (by simpa using pos)
  omega

/-- A decimal form stays one when a digit is written after it. -/
private theorem toDigits_ofDigitChars_append {front : List Char} {last : Char}
    (positive : 0 < Nat.ofDigitChars 10 front 0)
    (decimal : Nat.toDigits 10 (Nat.ofDigitChars 10 front 0) = front)
    (digit : last.isDigit = true) :
    Nat.toDigits 10 (Nat.ofDigitChars 10 (front ++ [last]) 0) = front ++ [last] := by
  have ⟨small, back⟩ := digitChar_of_isDigit digit
  rw [Nat.ofDigitChars_append, Nat.ofDigitChars_cons, Nat.ofDigitChars_nil,
    show last.toNat - '0'.toNat = last.toNat - 48 from rfl,
    ← Nat.toDigits_append_toDigits (by decide) positive small, decimal,
    Nat.toDigits_of_lt_base small, back]

/-- Digits after a decimal form of a positive number make a decimal form again. -/
private theorem toDigits_ofDigitChars_of_front :
    ∀ (rest front : List Char), 0 < Nat.ofDigitChars 10 front 0 →
      Nat.toDigits 10 (Nat.ofDigitChars 10 front 0) = front → (∀ c ∈ rest, c.isDigit = true) →
        Nat.toDigits 10 (Nat.ofDigitChars 10 (front ++ rest) 0) = front ++ rest
  | [], front, _, decimal, _ => by rw [List.append_nil, decimal]
  | last :: rest, front, positive, decimal, digits => by
    have grown := toDigits_ofDigitChars_append positive decimal (digits last (by simp))
    have larger : 0 < Nat.ofDigitChars 10 (front ++ [last]) 0 := by
      rw [Nat.ofDigitChars_append, Nat.ofDigitChars_cons, Nat.ofDigitChars_nil]
      have := Nat.mul_le_mul_left 10 positive
      omega
    have step := toDigits_ofDigitChars_of_front rest (front ++ [last]) larger grown
      fun c mem => digits c (by simp [mem])
    simpa using step

/-- A digit other than `0`, then digits, is the decimal form of the number they write. -/
theorem toDigits_ofDigitChars {first : Char} {rest : List Char}
    (digit : first.isDigit = true) (ne : first ≠ '0') (digits : ∀ c ∈ rest, c.isDigit = true) :
    Nat.toDigits 10 (Nat.ofDigitChars 10 (first :: rest) 0) = first :: rest := by
  have ⟨small, back⟩ := digitChar_of_isDigit digit
  have single : Nat.toDigits 10 (Nat.ofDigitChars 10 [first] 0) = [first] := by
    simp only [Nat.ofDigitChars_cons, Nat.ofDigitChars_nil, Nat.mul_zero, Nat.zero_add]
    rw [show first.toNat - '0'.toNat = first.toNat - 48 from rfl, Nat.toDigits_of_lt_base small,
      back]
  have := toDigits_ofDigitChars_of_front rest [first] (ofDigitChars_pos (rest := []) digit ne)
    single digits
  simpa using this

/-- A nonempty list of digits with no leading zero is the decimal form of its value. -/
theorem toDigits_ofDigitChars_of_no_leading_zero {cs : List Char} (hne : cs ≠ [])
    (digits : ∀ c ∈ cs, c.isDigit = true)
    (noLead : ¬(1 < cs.length ∧ cs.head? = some '0')) :
    Nat.toDigits 10 (Nat.ofDigitChars 10 cs 0) = cs := by
  rcases cs with _ | ⟨first, rest⟩
  · exact absurd rfl hne
  · by_cases hzero : first = '0'
    · subst hzero
      rcases rest with _ | ⟨second, more⟩
      · simp [Nat.ofDigitChars_cons]
      · exact absurd ⟨by simp, rfl⟩ noLead
    · exact toDigits_ofDigitChars (digits first (by simp)) hzero
        fun c hc => digits c (by simp [hc])

/-- Folding decimal digits with `acc * 10 + digit` gives `Nat.ofDigitChars 10`. -/
theorem foldl_decimal_eq_ofDigitChars (l : List Char) (init : Nat) :
    l.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) init = Nat.ofDigitChars 10 l init := by
  induction l generalizing init with
  | nil => simp [Nat.ofDigitChars_nil]
  | cons c l ih => rw [List.foldl_cons, Nat.ofDigitChars_cons, ih, Nat.mul_comm]

/-- Folding decimal digits with `10 * acc + digit` gives `Nat.ofDigitChars 10`. -/
theorem foldl_ten_mul_decimal_eq_ofDigitChars (l : List Char) (init : Nat) :
    l.foldl (fun acc c => 10 * acc + (c.toNat - '0'.toNat)) init = Nat.ofDigitChars 10 l init := by
  induction l generalizing init with
  | nil => simp [Nat.ofDigitChars_nil]
  | cons c l ih => rw [List.foldl_cons, Nat.ofDigitChars_cons, ih]

end EthLib.Base
