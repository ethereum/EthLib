module

public import EthLib.Execution.Evm.Precompiles.Bls12381.Gas

/-!
# Proofs: `Evm.Precompiles.Bls12381.Gas`

The discount never raises the price of `k` pairs above that of `k` separate multiplications.

Past 128 pairs, the discount is the maximum discount of the group.

From one pair on, more pairs never raise the discount when the table never rises.
-/

@[expose] public section

namespace EthLib.Execution.Evm.Precompiles.Bls12381

/-- A discount is at most 1000 thousandths when every entry and the maximum discount are. -/
theorem msmDiscount_le {table : Vector Nat 128} {maxDiscount : Nat}
    (htable : ∀ i : Fin 128, table[i] ≤ MULTIPLIER) (hmax : maxDiscount ≤ MULTIPLIER) (k : Nat) :
    msmDiscount table maxDiscount k ≤ MULTIPLIER := by
  unfold msmDiscount
  split
  · exact htable ⟨k - 1, by omega⟩
  · exact hmax

/-- The price of `k` pairs is at most that of `k` multiplications.

This holds when every entry and the maximum discount are at most 1000 thousandths. -/
theorem msmGas_le {table : Vector Nat 128} {maxDiscount : Nat}
    (htable : ∀ i : Fin 128, table[i] ≤ MULTIPLIER) (hmax : maxDiscount ≤ MULTIPLIER)
    (mulGas k : Nat) : msmGas mulGas table maxDiscount k ≤ k * mulGas := by
  unfold msmGas
  -- Raise the discount to 1000 thousandths, then divide by 1000.
  calc k * mulGas * msmDiscount table maxDiscount k / MULTIPLIER
      ≤ k * mulGas * MULTIPLIER / MULTIPLIER :=
        Nat.div_le_div_right (Nat.mul_le_mul_left _ (msmDiscount_le htable hmax k))
    _ = k * mulGas := by simp [MULTIPLIER]

/-- Past 128 pairs, the discount is the maximum discount. -/
theorem msmDiscount_of_lt (table : Vector Nat 128) (maxDiscount : Nat) {k : Nat} (hk : 128 < k) :
    msmDiscount table maxDiscount k = maxDiscount := by
  simp [msmDiscount]
  omega

/-- From one pair on, more pairs never raise the discount.

The table must never rise, and its last entry must be at least the maximum discount. -/
theorem msmDiscount_le_of_le {table : Vector Nat 128} {maxDiscount : Nat}
    -- No entry exceeds the entry before it.
    (htable : ∀ i : Fin 127, table[i.val + 1] ≤ table[i.val])
    -- The maximum discount is at most the last entry.
    (hmax : maxDiscount ≤ table[127])
    -- The smaller count has at least one pair.
    {a b : Nat} (ha : 1 ≤ a) (hab : a ≤ b) :
    -- The discount of the larger count is at most that of the smaller one.
    msmDiscount table maxDiscount b ≤ msmDiscount table maxDiscount a := by
  induction hab with
  | refl => exact Nat.le_refl _
  | @step n hn ih =>
    have han : a ≤ n := hn
    refine Nat.le_trans ?_ ih
    unfold msmDiscount
    by_cases hlt : n < 128
    · -- Inside the table: entry `n` against entry `n - 1`.
      rw [dite_eq_left (show 0 < n + 1 ∧ n + 1 ≤ 128 by omega),
        dite_eq_left (show 0 < n ∧ n ≤ 128 by omega)]
      have hstep := htable ⟨n - 1, by omega⟩
      simp only [show n - 1 + 1 = n by omega] at hstep
      simpa using hstep
    · rw [dite_eq_right (show ¬(0 < n + 1 ∧ n + 1 ≤ 128) by omega)]
      by_cases hn128 : n = 128
      · -- From the last entry to the maximum discount.
        subst hn128
        simpa using hmax
      · -- Past the table, both counts get the maximum discount.
        rw [dite_eq_right (show ¬(0 < n ∧ n ≤ 128) by omega)]
        exact Nat.le_refl _

end EthLib.Execution.Evm.Precompiles.Bls12381
