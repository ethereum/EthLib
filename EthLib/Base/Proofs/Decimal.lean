module

public import EthLib.Base.Decimal
public import EthLib.Base.Proofs.Digits

/-!
# Proofs: canonical decimal numbers

A text reads as a number exactly when it is the decimal form of that number, below the bound.
-/

@[expose] public section

namespace EthLib.Base

/-- The decimal form of a number below the bound reads back as that number. -/
theorem parseCanonicalDecimal_toDigits {bound n : Nat} (h : n < bound) :
    parseCanonicalDecimal bound (Nat.toDigits 10 n) = some n := by
  simpa [parseCanonicalDecimal, foldl_toDigits] using h

/-- A text reads as a number exactly when it is the decimal form of that number, below the bound. -/
theorem parseCanonicalDecimal_eq_some_iff {bound n : Nat} {digits : List Char} :
    parseCanonicalDecimal bound digits = some n ↔ n < bound ∧ Nat.toDigits 10 n = digits := by
  constructor
  · intro h
    simp only [parseCanonicalDecimal] at h
    split at h
    · rename_i hv
      cases h
      exact hv
    · cases h
  · rintro ⟨hlt, rfl⟩
    exact parseCanonicalDecimal_toDigits hlt

end EthLib.Base
