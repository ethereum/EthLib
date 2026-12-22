module

public import EthLib.Base.Proofs.MapM
public import EthLib.Base.Uint64

/-!
# Proofs: `Uint64`

A checked operation succeeds exactly when the exact result fits in 64 bits.

It then returns that result.

The integer square root is the floor of the square root, the largest `x` with `x^2 ≤ n`.
-/

@[expose] public section

namespace EthLib.Base.Uint64

/-- Every natural number below `2^64` is the value of a 64-bit integer. -/
theorem exists_toNat_eq {n : Nat} (h : n < 2 ^ 64) : ∃ a : UInt64, a.toNat = n :=
  ⟨UInt64.ofNatLT n h, rfl⟩

/-- The sum succeeds exactly when it is below `2^64`, and then it is the sum on `Nat`. -/
theorem addChecked_ok_iff {a b c : UInt64} :
    addChecked a b = .ok c ↔ a.toNat + b.toNat < 2 ^ 64 ∧ c.toNat = a.toNat + b.toNat := by
  unfold addChecked
  split
  · -- Without overflow, the sum modulo `2^64` is the sum itself.
    rename_i h
    simp only [Except.ok.injEq, h, true_and]
    rw [← UInt64.toNat_inj, UInt64.toNat_add, Nat.mod_eq_of_lt h, eq_comm]
  · rename_i h
    simp only [reduceCtorEq, false_iff, not_and]
    omega

/-- A checked sum fails exactly when the sum on `Nat` is at least `2^64`.

Its only error is overflow. -/
theorem addChecked_error_iff {a b : UInt64} {fault : ArithError} :
    addChecked a b = .error fault ↔ fault = .overflow ∧ 2 ^ 64 ≤ a.toNat + b.toNat := by
  unfold addChecked
  split
  · rename_i fits
    simp only [reduceCtorEq, Nat.not_le_of_lt fits, and_false]
  · rename_i tooLarge
    simp only [Except.error.injEq, Nat.le_of_not_lt tooLarge, and_true, eq_comm]

/-- A sum below `2^64` succeeds, and it returns the wrapping sum. -/
theorem addChecked_of_lt {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) :
    addChecked a b = .ok (a + b) :=
  addChecked_ok_iff.mpr ⟨h, toNat_add_of_lt h⟩

/-- A sum from zero succeeds, and it returns the other term. -/
theorem addChecked_zero_left (a : UInt64) : addChecked 0 a = .ok a :=
  addChecked_ok_iff.mpr ⟨by simpa using a.toNat_lt, by simp⟩

/-- A 64-bit integer that is nonzero on naturals is nonzero. -/
theorem ne_zero_of_neZero_toNat {n : UInt64} [NeZero n.toNat] : n ≠ 0 :=
  fun zero => NeZero.ne n.toNat (by rw [zero]; rfl)

/-- The conversion returns an integer exactly when the integer has the value `n`. -/
theorem ofNat?_eq_some_iff {n : Nat} {a : UInt64} : ofNat? n = some a ↔ n = a.toNat := by
  unfold ofNat?
  split
  · rename_i h
    rw [Option.some.injEq]
    constructor
    · rintro rfl
      rfl
    · intro value
      exact UInt64.toNat_inj.mp value
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    intro value
    exact h (value ▸ a.toNat_lt)

/-- The conversion returns none exactly from `2^64` on. -/
theorem ofNat?_eq_none_iff {n : Nat} : ofNat? n = none ↔ 2 ^ 64 ≤ n := by
  unfold ofNat?
  split
  · rename_i h
    simp only [reduceCtorEq, false_iff, Nat.not_le]
    exact h
  · rename_i h
    simp only [true_iff]
    omega

/-- The conversion of the value of a 64-bit integer returns that integer. -/
theorem ofNat?_toNat (a : UInt64) : ofNat? a.toNat = some a :=
  ofNat?_eq_some_iff.mpr rfl

/-- The conversion succeeds exactly below `2^64`, and then it keeps the value. -/
theorem ofNatChecked_ok_iff {n : Nat} {a : UInt64} :
    ofNatChecked n = .ok a ↔ n < 2 ^ 64 ∧ a.toNat = n := by
  unfold ofNatChecked
  split
  · rename_i b converted
    rw [Except.ok.injEq]
    have value := ofNat?_eq_some_iff.mp converted
    constructor
    · rintro rfl
      exact ⟨value ▸ b.toNat_lt, value.symm⟩
    · intro ⟨_, same⟩
      exact UInt64.toNat_inj.mp (same.trans value).symm
  · rename_i converted
    simp only [reduceCtorEq, false_iff, not_and]
    have := ofNat?_eq_none_iff.mp converted
    omega

/-- The checked conversion overflows exactly when the number is at least `2^64`. -/
theorem ofNatChecked_error_iff {n : Nat} {fault : ArithError} :
    ofNatChecked n = .error fault ↔ fault = .overflow ∧ 2 ^ 64 ≤ n := by
  rw [← ofNat?_eq_none_iff, ofNatChecked]
  cases ofNat? n <;> simp [eq_comm]

/-- A number below `2^64` keeps its value as a 64-bit integer. -/
theorem toNat_toUInt64 {n : Nat} (h : n < 2 ^ 64) : n.toUInt64.toNat = n := by
  rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' h]

/-- A number below the value of a 64-bit integer stays below it as a 64-bit integer. -/
theorem toUInt64_lt_of_lt {n : Nat} {count : UInt64} (below : n < count.toNat) :
    n.toUInt64 < count := by
  rw [UInt64.lt_iff_toNat_lt, toNat_toUInt64 (Nat.lt_trans below (UInt64.toNat_lt _))]
  exact below

/-- A remainder is at most the number divided. -/
theorem mod_le (a b : UInt64) : a % b ≤ a := by
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_mod]
  exact Nat.mod_le _ _

/-- Rounding down to a multiple commutes with the conversion to a natural number. -/
theorem toNat_sub_mod (a b : UInt64) : (a - a % b).toNat = a.toNat - a.toNat % b.toNat := by
  rw [UInt64.toNat_sub_of_le _ _ (mod_le a b), UInt64.toNat_mod]

/-- Below `2^64` the conversion succeeds, and it returns the plain conversion. -/
theorem ofNatChecked_of_lt {n : Nat} (h : n < 2 ^ 64) : ofNatChecked n = .ok n.toUInt64 :=
  ofNatChecked_ok_iff.mpr ⟨h, toNat_toUInt64 h⟩

/-- The conversion of the value of a 64-bit integer returns that integer. -/
theorem ofNatChecked_toNat (a : UInt64) : ofNatChecked a.toNat = .ok a :=
  ofNatChecked_ok_iff.mpr ⟨a.toNat_lt, rfl⟩

/-- A successful conversion of a position reads the same entry of an array at its value. -/
theorem getElem?_toNat_eq_of_ofNatChecked {α : Type} {data : Array α} {n : Nat} {a : UInt64}
    (converted : ofNatChecked n = .ok a) : data[a.toNat]? = data[n]? := by
  rw [(ofNatChecked_ok_iff.mp converted).2]

/-- The conversions of a list succeed exactly when every entry is below `2^64`.

They then return the plain conversions. -/
theorem mapM_ofNatChecked_eq_ok_iff {entries : List Nat} {values : List UInt64} :
    entries.mapM ofNatChecked = .ok values ↔
      (∀ n ∈ entries, n < 2 ^ 64) ∧ values = entries.map Nat.toUInt64 := by
  induction entries generalizing values with
  | nil => simp [pure, Except.pure, eq_comm]
  | cons n rest ih =>
    rw [mapM_cons_ok]
    constructor
    · rintro ⟨value, others, converted, mapped, rfl⟩
      obtain ⟨small, rfl⟩ := ih.mp mapped
      obtain ⟨fits, same⟩ := ofNatChecked_ok_iff.mp converted
      refine ⟨List.forall_mem_cons.mpr ⟨fits, small⟩, ?_⟩
      rw [List.map_cons, ← same, Nat.toUInt64_eq, UInt64.ofNat_toNat]
    · rintro ⟨small, rfl⟩
      obtain ⟨fits, rest⟩ := List.forall_mem_cons.mp small
      exact ⟨_, _, ofNatChecked_of_lt fits, ih.mpr ⟨rest, rfl⟩, rfl⟩

/-- The conversions of a list fail only by an overflow. -/
theorem mapM_ofNatChecked_error {entries : List Nat} {error : ArithError}
    (failed : entries.mapM ofNatChecked = .error error) : error = .overflow := by
  obtain ⟨i, _, converted, -⟩ := mapM_error failed
  exact (ofNatChecked_error_iff.mp converted).1

/-- The difference succeeds exactly when `b ≤ a`, and then it is the difference on `Nat`. -/
theorem subChecked_ok_iff {a b c : UInt64} :
    subChecked a b = .ok c ↔ b.toNat ≤ a.toNat ∧ c.toNat = a.toNat - b.toNat := by
  unfold subChecked
  split
  · rename_i h
    simp only [Except.ok.injEq, UInt64.le_iff_toNat_le.mp h, true_and]
    rw [← UInt64.toNat_inj, UInt64.toNat_sub_of_le _ _ h, eq_comm]
  · rename_i h
    simp only [reduceCtorEq, false_iff, not_and]
    intro h'
    exact absurd (UInt64.le_iff_toNat_le.mpr h') h

/-- A checked difference fails exactly when `a < b`.

The underflow records the two operands in order. -/
theorem subChecked_error_iff {a b : UInt64} {fault : ArithError} :
    subChecked a b = .error fault ↔ fault = .underflow a b ∧ a.toNat < b.toNat := by
  rw [← Nat.not_le, ← UInt64.le_iff_toNat_le]
  by_cases h : b ≤ a <;> simp [subChecked, h, eq_comm]

/-- The product succeeds exactly when it is below `2^64`, and then it is the product on `Nat`. -/
theorem mulChecked_ok_iff {a b c : UInt64} :
    mulChecked a b = .ok c ↔ a.toNat * b.toNat < 2 ^ 64 ∧ c.toNat = a.toNat * b.toNat := by
  unfold mulChecked
  split
  · -- Without overflow, the product modulo `2^64` is the product itself.
    rename_i h
    simp only [Except.ok.injEq, h, true_and]
    rw [← UInt64.toNat_inj, UInt64.toNat_mul, Nat.mod_eq_of_lt h, eq_comm]
  · rename_i h
    simp only [reduceCtorEq, false_iff, not_and]
    omega

/-- A checked product fails exactly when the product on `Nat` is at least `2^64`.

Its only error is overflow. -/
theorem mulChecked_error_iff {a b : UInt64} {fault : ArithError} :
    mulChecked a b = .error fault ↔ fault = .overflow ∧ 2 ^ 64 ≤ a.toNat * b.toNat := by
  unfold mulChecked
  split
  · rename_i fits
    simp only [reduceCtorEq, Nat.not_le_of_lt fits, and_false]
  · rename_i tooLarge
    simp only [Except.error.injEq, Nat.le_of_not_lt tooLarge, and_true, eq_comm]

/-- A product below `2^64` succeeds, and it returns the wrapping product. -/
theorem mulChecked_of_lt {a b : UInt64} (h : a.toNat * b.toNat < 2 ^ 64) :
    mulChecked a b = .ok (a * b) :=
  mulChecked_ok_iff.mpr ⟨h, by rw [UInt64.toNat_mul, Nat.mod_eq_of_lt h]⟩

/-- The quotient succeeds exactly when `b ≠ 0`, and then it is the quotient on `Nat`. -/
theorem divChecked_ok_iff {a b c : UInt64} :
    divChecked a b = .ok c ↔ b ≠ 0 ∧ c.toNat = a.toNat / b.toNat := by
  unfold divChecked
  split
  · simp_all
  · rename_i h
    simp only [Except.ok.injEq, ne_eq, h, not_false_eq_true, true_and]
    rw [← UInt64.toNat_inj, UInt64.toNat_div, eq_comm]

/-- The quotient succeeds exactly when `b ≠ 0`, and then it is the quotient of 64-bit integers. -/
theorem divChecked_ok_iff_div_eq {a b c : UInt64} : divChecked a b = .ok c ↔ b ≠ 0 ∧ a / b = c := by
  by_cases h : b = 0 <;> simp [divChecked, h]

/-- Checked division fails exactly when the divisor is zero.

Its only error is division by zero. -/
theorem divChecked_error_iff {a b : UInt64} {fault : ArithError} :
    divChecked a b = .error fault ↔ fault = .divisionByZero ∧ b = 0 := by
  by_cases h : b = 0 <;> simp [divChecked, h, eq_comm]

/-- The remainder succeeds exactly when `b ≠ 0`, and then it is that of 64-bit integers. -/
theorem modChecked_ok_iff_mod_eq {a b c : UInt64} :
    modChecked a b = .ok c ↔ b ≠ 0 ∧ a % b = c := by
  by_cases h : b = 0 <;> simp [modChecked, h]

/-- A checked remainder fails exactly when the divisor is zero.

Its only error is division by zero. -/
theorem modChecked_error_iff {a b : UInt64} {fault : ArithError} :
    modChecked a b = .error fault ↔ fault = .divisionByZero ∧ b = 0 := by
  by_cases h : b = 0 <;> simp [modChecked, h, eq_comm]

/-- No 64-bit integer is above the largest one, `2^64 - 1`. -/
theorem eq_of_le_max {a : UInt64} (le : UInt64.ofNat (2 ^ 64 - 1) ≤ a) :
    a = UInt64.ofNat (2 ^ 64 - 1) := by
  have far : (UInt64.ofNat (2 ^ 64 - 1)).toNat = 2 ^ 64 - 1 := rfl
  have := UInt64.le_iff_toNat_le.mp le
  have := a.toNat_lt_size
  exact UInt64.toNat_inj.mp (by simp only [UInt64.size] at *; omega)

/-- The saturating difference is the difference on `Nat`, which stops at 0. -/
theorem toNat_saturatingSub (a b : UInt64) :
    (saturatingSub a b).toNat = a.toNat - b.toNat := by
  unfold saturatingSub
  split
  · rename_i h
    exact UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt h)
  · rename_i h
    have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp h)
    simp only [UInt64.toNat_zero]
    omega

/-- The integer square root is the floor square root on `Nat`. -/
theorem toNat_integerSquareroot (n : UInt64) :
    (integerSquareroot n).toNat = n.toNat.sqrt := by
  -- The root is at most `n`, so it is below `2^64` and the conversion keeps it.
  have hle : n.toNat.sqrt ≤ n.toNat := by
    have := Nat.sqrt_le n.toNat
    rcases Nat.eq_zero_or_pos n.toNat.sqrt with h | h
    · omega
    · exact Nat.le_trans (Nat.le_mul_of_pos_right _ h) this
  have hlt := Nat.lt_of_le_of_lt hle n.toNat_lt
  simp [integerSquareroot, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt]

/-- The integer square root `r` of `n` has `r^2 ≤ n < (r + 1)^2`. -/
theorem integerSquareroot_spec (n : UInt64) :
    (integerSquareroot n).toNat ^ 2 ≤ n.toNat
      ∧ n.toNat < ((integerSquareroot n).toNat + 1) ^ 2 := by
  rw [toNat_integerSquareroot, Nat.pow_two, Nat.pow_two]
  exact ⟨Nat.sqrt_le _, Nat.lt_succ_sqrt _⟩

/-- A number has its square at most `n` exactly when it is at most the integer square root. -/
theorem le_integerSquareroot_iff (n : UInt64) (x : Nat) :
    x ^ 2 ≤ n.toNat ↔ x ≤ (integerSquareroot n).toNat := by
  obtain ⟨hlo, hhi⟩ := integerSquareroot_spec n
  generalize (integerSquareroot n).toNat = r at hlo hhi
  rw [Nat.pow_two] at *
  constructor
  · -- A number above the root has its square above `n`.
    intro hx
    exact Nat.le_of_lt_succ (Nat.mul_self_lt_mul_self_iff.mp (Nat.lt_of_le_of_lt hx hhi))
  · intro hx
    exact Nat.le_trans (Nat.mul_self_le_mul_self hx) hlo

/-- At `n = 2^64 - 1` the root is `2^32 - 1 = 4294967295`. -/
theorem integerSquareroot_max : integerSquareroot 18446744073709551615 = 4294967295 := by
  apply UInt64.toNat.inj
  -- The bounds `r^2 ≤ n < (r + 1)^2` hold for exactly one `r`.
  have h := le_integerSquareroot_iff 18446744073709551615
  have hle := (h 4294967295).mp (by decide)
  have hlt : ¬ 4294967296 ≤ (integerSquareroot 18446744073709551615).toNat :=
    fun hx => absurd ((h 4294967296).mpr hx) (by decide)
  simp only [UInt64.reduceToNat]
  omega

end EthLib.Base.Uint64
