module

public import EthLib.Base.HexDigits

/-!
# Proofs: the number that digits in base 16 write

Reading the digits by halves gives the number that reading them one by one gives.
-/

@[expose] public section

namespace EthLib.Base

/-- Reading digits in base 16 after a value shifts that value by one place per digit. -/
theorem foldl_shift (a : Nat) (digits : List Nat) :
    digits.foldl (fun n d => 16 * n + d) a =
      a * 16 ^ digits.length + digits.foldl (fun n d => 16 * n + d) 0 := by
  induction digits generalizing a with
  | nil => simp
  | cons d digits ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, ih (16 * 0 + d), Nat.pow_succ]
    simp only [Nat.mul_zero, Nat.zero_add, Nat.add_mul]
    rw [Nat.mul_comm 16 a, Nat.mul_assoc, Nat.mul_comm 16]
    omega

/-- Reading the digits by halves gives the number that reading them one by one gives.

It holds for any values, so digits need not be below 16. -/
theorem ofHexDigits_eq (digits : List Nat) :
    ofHexDigits digits = digits.foldl (fun n d => 16 * n + d) 0 := by
  induction digits using ofHexDigits.induct with
  | case1 digits h =>
    rw [ofHexDigits]
    simp only [h, ↓reduceIte]
  | case2 digits h ih1 ih2 =>
    rw [ofHexDigits]
    simp only [h, ↓reduceIte]
    rw [ih1, ih2, Nat.shiftLeft_eq]
    conv => rhs; rw [← List.take_append_drop (digits.length - digits.length / 2) digits,
      List.foldl_append, foldl_shift (List.foldl _ 0 _), List.length_drop]
    have hk : digits.length - (digits.length - digits.length / 2) = digits.length / 2 := by omega
    rw [hk, Nat.pow_mul]

end EthLib.Base
