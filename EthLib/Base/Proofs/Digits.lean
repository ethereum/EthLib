module

/-!
# Decimal digits

Lean writes a natural number as the list of its decimal digit characters, and reads one back.

These facts relate the two directions, for the readers that parse a number in decimal.

A positive number starts with a digit other than zero.

A nonempty list of digit characters without a leading zero is the decimal form of its value.

Reading the digits of a number as a running value gives the number back.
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

/-- A digit character is the character of some value below ten. -/
theorem exists_digitChar {c : Char} (digit : c.isDigit = true) :
    ∃ d, d < 10 ∧ c = d.digitChar := by
  obtain ⟨lt, back⟩ := digitChar_of_isDigit digit
  exact ⟨c.toNat - 48, lt, back.symm⟩

/-- The decimal form of a positive number starts with a digit other than `0`. -/
theorem toDigits_head_ne_zero :
    ∀ n, 0 < n → ∃ first rest, Nat.toDigits 10 n = first :: rest ∧ first ≠ '0' := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro positive
    by_cases small : n < 10
    · exact ⟨n.digitChar, [], Nat.toDigits_of_lt_base small, by
        simp only [ne_eq, Nat.digitChar_eq_zero]
        omega⟩
    · obtain ⟨first, rest, eq, ne⟩ := ih (n / 10) (by omega) (by omega)
      refine ⟨first, rest ++ [(n % 10).digitChar], ?_, ne⟩
      rw [Nat.toDigits_of_base_le (by decide) (by omega), eq, List.cons_append]

/-- The decimal form of a positive number has no leading zero among its digits. -/
theorem head?_toDigits_ne_zero (n : Nat) (positive : 0 < n) :
    (Nat.toDigits 10 n).head? ≠ some '0' := by
  obtain ⟨first, rest, eq, ne⟩ := toDigits_head_ne_zero n positive
  rw [eq]
  simpa using ne

/-- Characters that start with a digit other than `0` read as a positive number. -/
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

/-- Reading a list of decimal digits as a running value is the core decimal reader.

Each step shifts the value by one place and adds the digit. -/
theorem foldl_decimal (l : List Char) (init : Nat) :
    l.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) init = Nat.ofDigitChars 10 l init := by
  induction l generalizing init with
  | nil => simp [Nat.ofDigitChars_nil]
  | cons c l ih => rw [List.foldl_cons, Nat.ofDigitChars_cons, ih, Nat.mul_comm]

/-- Reading the decimal digits of a number as a running value gives the number. -/
theorem foldl_toDigits (n : Nat) :
    (Nat.toDigits 10 n).foldl (fun acc c => 10 * acc + (c.toNat - 48)) 0 = n := by
  show (Nat.toDigits 10 n).foldl (fun acc c => 10 * acc + (c.toNat - '0'.toNat)) 0 = n
  rw [← Nat.ofDigitChars_eq_foldl, Nat.ofDigitChars_ten_toDigits]

end EthLib.Base
