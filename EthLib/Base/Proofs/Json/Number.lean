module

public import EthLib.Base.Proofs.Json.Text
public import EthLib.Base.Proofs.Digits
import EthLib.Base.Proofs.List

/-!
# Proofs: the decimal digits of a JSON number

The decimal digits of a natural number are digits of the grammar of RFC 8259 §6.

They read back as that number, and a positive number has no leading zero.

So the reader takes exactly those digits as the integer part of a number.

`EndsNumber` says that the next character continues no number.

The reader of a number stops before such a character.
-/

@[expose] public section

namespace EthLib.Base.Json

/-- The next character continues no number: no digit, no decimal point and no exponent letter.

The end of the text continues none either. -/
def EndsNumber (rest : List Char) : Prop :=
  ∀ c ∈ rest.head?, digit c = false ∧ c ≠ '.' ∧ c ≠ 'e' ∧ c ≠ 'E'

/-- A decimal digit of a natural number is a digit of the grammar. -/
theorem digit_of_mem_toDigits {c : Char} {n : Nat} (h : c ∈ Nat.toDigits 10 n) :
    digit c = true := by
  have := Nat.isDigit_of_mem_toDigits (by decide) (by decide) h
  simp only [Char.isDigit, digit, Bool.and_eq_true, decide_eq_true_eq] at this ⊢
  exact this

/-- The reader gives decimal digits their value in base 10, after any value read before them. -/
theorem foldl_digitStep_eq_ofDigitChars {l : List Char} (h : ∀ c ∈ l, digit c = true)
    (init : Nat) : l.foldl digitStep init = Nat.ofDigitChars 10 l init := by
  induction l generalizing init with
  | nil => simp
  | cons c l ih =>
    have hc := h c (by simp)
    simp only [digit, Bool.and_eq_true, decide_eq_true_eq] at hc
    have : '0'.toNat ≤ c.toNat := hc.1
    rw [List.foldl_cons, Nat.ofDigitChars_cons, digitStep, Nat.add_sub_assoc this]
    exact ih (fun d hd => h d (by simp [hd])) _

/-- The decimal digits of a natural number have that number as their value. -/
theorem foldl_digitStep_toDigits (n : Nat) : (Nat.toDigits 10 n).foldl digitStep 0 = n := by
  rw [foldl_digitStep_eq_ofDigitChars (fun c h => digit_of_mem_toDigits h),
    Nat.ofDigitChars_ten_toDigits]

/-- The decimal digits of a natural number are the run of digits that a non-digit ends. -/
theorem takeWhile_toDigits (n : Nat) (X : List Char) (hX : ∀ c ∈ X.head?, digit c = false) :
    (Nat.toDigits 10 n ++ X).takeWhile digit = Nat.toDigits 10 n :=
  List.takeWhile_append_of_head? (fun _ h => digit_of_mem_toDigits h) hX

/-- The characters left after the decimal digits of a natural number start at the non-digit. -/
theorem dropWhile_toDigits (n : Nat) (X : List Char) (hX : ∀ c ∈ X.head?, digit c = false) :
    (Nat.toDigits 10 n ++ X).dropWhile digit = X :=
  List.dropWhile_append_of_head? (fun _ h => digit_of_mem_toDigits h) hX

end EthLib.Base.Json
