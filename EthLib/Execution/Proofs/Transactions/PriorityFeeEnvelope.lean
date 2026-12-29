module

public import EthLib.Execution.Transactions.Settlement

/-!
# Proofs: priority fee difference breakpoints over a base fee interval

Over any closed base-fee interval, the largest priority fee difference occurs at a breakpoint.

Sources: [EIP-1559][eip1559].

[eip1559]: https://eips.ethereum.org/EIPS/eip-1559#specification
-/

@[expose] public section

namespace EthLib.Execution.Transactions

/-- A settled transaction together with the gas it paid for. -/
structure PriorityFeeEntry where
  /-- The settled transaction. -/
  tx : Transaction
  /-- The gas used by the transaction. -/
  gasUsed : Nat

/-- Total priority fee paid by a list of entries at a given base fee. -/
def totalPriorityFee (entries : List PriorityFeeEntry) (baseFee : Nat) : Nat :=
  (entries.map fun entry => priorityFeeOf baseFee entry.gasUsed entry.tx).sum

/-- The base fee where a transaction's priority fee switches from its cap to its fee margin. -/
private def priorityFeeKnee (tx : Transaction) : Nat :=
  tx.maxFeePerGas - effectiveGasPrice 0 tx

/-- Rewrites the priority fee of one transaction as gas times the clipped fee margin. -/
private theorem priorityFeeOf_eq_mul_min (tx : Transaction) (baseFee gasUsed : Nat) :
    priorityFeeOf baseFee gasUsed tx =
      gasUsed * min (effectiveGasPrice 0 tx) (tx.maxFeePerGas - baseFee) := by
  unfold priorityFeeOf
  congr 1
  cases tx <;>
    simp [effectiveGasPrice, effectiveGasPrice.feeMarket, Transaction.maxFeePerGas]

/-- Away from its knee a priority fee is locally convex; away from its cap, concave. -/
private theorem priorityFeeOf_local_curvature (tx : Transaction) (gasUsed n : Nat) (pos : 0 < n) :
    (n ≠ priorityFeeKnee tx →
      priorityFeeOf n gasUsed tx + priorityFeeOf n gasUsed tx ≤
        priorityFeeOf (n - 1) gasUsed tx + priorityFeeOf (n + 1) gasUsed tx) ∧
    (n ≠ tx.maxFeePerGas →
      priorityFeeOf (n - 1) gasUsed tx + priorityFeeOf (n + 1) gasUsed tx ≤
        priorityFeeOf n gasUsed tx + priorityFeeOf n gasUsed tx) := by
  simp only [priorityFeeOf_eq_mul_min, ← Nat.mul_add, priorityFeeKnee]
  constructor <;> intro hne <;> apply Nat.mul_le_mul_left <;> omega

/-- Sums of priority fees inherit local convexity away from knees and concavity away from caps. -/
private theorem totalPriorityFee_local_curvature (entries : List PriorityFeeEntry) (n : Nat)
    -- `n` is positive so `n - 1` is its predecessor.
    (pos : 0 < n) :
    -- Away from every knee, the total priority fee is locally convex.
    ((∀ e ∈ entries, n ≠ priorityFeeKnee e.tx) →
      totalPriorityFee entries n + totalPriorityFee entries n ≤
        totalPriorityFee entries (n - 1) + totalPriorityFee entries (n + 1)) ∧
    -- Away from every fee cap, the total priority fee is locally concave.
    ((∀ e ∈ entries, n ≠ e.tx.maxFeePerGas) →
      totalPriorityFee entries (n - 1) + totalPriorityFee entries (n + 1) ≤
        totalPriorityFee entries n + totalPriorityFee entries n) := by
  induction entries with
  | nil => simp [totalPriorityFee]
  | cons entry rest ih =>
    have hcons : ∀ k, totalPriorityFee (entry :: rest) k =
        priorityFeeOf k entry.gasUsed entry.tx + totalPriorityFee rest k := by
      intro k; simp [totalPriorityFee]
    simp only [hcons, List.forall_mem_cons]
    constructor
    · rintro ⟨hhead, htail⟩
      have h1 := (priorityFeeOf_local_curvature entry.tx entry.gasUsed n pos).1 hhead
      have h2 := ih.1 htail
      omega
    · rintro ⟨hhead, htail⟩
      have h1 := (priorityFeeOf_local_curvature entry.tx entry.gasUsed n pos).2 hhead
      have h2 := ih.2 htail
      omega

/-- Every integer-valued function on a nonempty closed interval has a leftmost maximizer. -/
private theorem exists_leftmost_max (f : Nat → Int) (lo hi : Nat) (h : lo ≤ hi) :
    ∃ n, lo ≤ n ∧ n ≤ hi ∧ (lo < n → f (n - 1) < f n) ∧
      ∀ k, lo ≤ k → k ≤ hi → f k ≤ f n := by
  induction hi with
  | zero =>
    exact ⟨0, h, Nat.le_refl _, by omega, fun k _ hk => by simp [show k = 0 by omega]⟩
  | succ hi ih =>
    by_cases last : lo = hi + 1
    · exact ⟨hi + 1, h, Nat.le_refl _, by omega, fun k hlo hhi => by
        obtain rfl : k = hi + 1 := by omega
        exact Int.le_refl _⟩
    obtain ⟨n, hlo, hhi, hup, hbest⟩ := ih (by omega)
    by_cases win : f n < f (hi + 1)
    · refine ⟨hi + 1, h, Nat.le_refl _, fun _ => ?_, ?_⟩
      · have := hbest hi (by omega) (Nat.le_refl _); simp; omega
      · intro k hklo hkhi
        by_cases heq : k = hi + 1
        · rw [heq]; omega
        · have := hbest k hklo (by omega); omega
    · refine ⟨n, hlo, by omega, hup, ?_⟩
      intro k hklo hkhi
      by_cases heq : k = hi + 1
      · rw [heq]; omega
      · exact hbest k hklo (by omega)

/-- The largest signed priority fee difference between two batches occurs at a breakpoint. -/
theorem exists_max_totalPriorityFee_diff (left right : List PriorityFeeEntry) (lo hi : Nat)
    -- The closed base-fee interval is nonempty.
    (bounds : lo ≤ hi) :
    -- Some base fee in `[lo, hi]` maximizes the signed difference of total priority fees.
    ∃ n, lo ≤ n ∧ n ≤ hi ∧
      -- That base fee is an endpoint, a left-batch knee, or a right-batch maximum fee.
      (n = lo ∨ n = hi ∨
        (∃ e ∈ left, n = e.tx.maxFeePerGas - effectiveGasPrice 0 e.tx) ∨
        (∃ e ∈ right, n = e.tx.maxFeePerGas)) ∧
      -- No base fee in `[lo, hi]` yields a strictly larger signed difference.
      ∀ k, lo ≤ k → k ≤ hi →
        totalPriorityFee left k + totalPriorityFee right n ≤
          totalPriorityFee left n + totalPriorityFee right k := by
  obtain ⟨n, hlo, hhi, hup, hmax⟩ :=
    exists_leftmost_max (fun k => (totalPriorityFee left k : Int) - totalPriorityFee right k)
      lo hi bounds
  refine ⟨n, hlo, hhi, ?_, ?_⟩
  · apply Classical.byContradiction
    intro hnot
    have hltLo : lo < n := Nat.lt_of_le_of_ne hlo (fun e => hnot (.inl e.symm))
    have hltHi : n < hi := Nat.lt_of_le_of_ne hhi (fun e => hnot (.inr (.inl e)))
    have hleft := (totalPriorityFee_local_curvature left n (by omega)).1
      (fun e he hEq => hnot (.inr (.inr (.inl ⟨e, he, hEq⟩))))
    have hright := (totalPriorityFee_local_curvature right n (by omega)).2
      (fun e he hEq => hnot (.inr (.inr (.inr ⟨e, he, hEq⟩))))
    have hstep := hup hltLo
    have hnext := hmax (n + 1) (by omega) (by omega)
    omega
  · intro k hklo hkhi
    have := hmax k hklo hkhi
    omega

end EthLib.Execution.Transactions
