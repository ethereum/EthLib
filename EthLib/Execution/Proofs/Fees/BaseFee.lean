module

public import EthLib.Execution.Fees.BaseFee

/-!
# Proofs: `BaseFee`

The theorems bound how far the base fee moves, in one block and over several.

They also show which parents reach those bounds, and how the fee depends on each input.

One more unit of gas moves the fee by at most 1 when the fee is at most eight times the target.

When it is at least that and the target is positive, one more unit moves the fee by at least 1.

The scaled distance is `base_fee * |used - target| / target`, and the fee moves by one eighth of it.
-/

@[expose] public section

namespace EthLib.Execution.Fees.BaseFee

/-! ## The three cases -/

/-- At the target, the base fee stays. -/
theorem calculateBaseFeePerGas_of_eq {parentGasLimit parentGasUsed : Nat} (parentBaseFeePerGas : Nat)
    (h : parentGasUsed = parentGasLimit / ELASTICITY_MULTIPLIER) :
    calculateBaseFeePerGas parentGasLimit parentGasUsed parentBaseFeePerGas = parentBaseFeePerGas := by
  simp [calculateBaseFeePerGas, h]

/-- Above the target, the base fee rises by the larger of 1 and an eighth of the scaled distance. -/
theorem calculateBaseFeePerGas_of_gt {parentGasLimit parentGasUsed : Nat} (parentBaseFeePerGas : Nat)
    (h : parentGasLimit / ELASTICITY_MULTIPLIER < parentGasUsed) :
    calculateBaseFeePerGas parentGasLimit parentGasUsed parentBaseFeePerGas
      = parentBaseFeePerGas
        + max (parentBaseFeePerGas * (parentGasUsed - parentGasLimit / ELASTICITY_MULTIPLIER)
            / (parentGasLimit / ELASTICITY_MULTIPLIER) / BASE_FEE_MAX_CHANGE_DENOMINATOR) 1 := by
  have hne : parentGasUsed ≠ parentGasLimit / ELASTICITY_MULTIPLIER := Nat.ne_of_gt h
  simp only [calculateBaseFeePerGas, hne, h, ↓reduceIte]

/-- Below the target, the base fee falls by one eighth of the scaled distance. -/
theorem calculateBaseFeePerGas_of_lt {parentGasLimit parentGasUsed : Nat} (parentBaseFeePerGas : Nat)
    (h : parentGasUsed < parentGasLimit / ELASTICITY_MULTIPLIER) :
    calculateBaseFeePerGas parentGasLimit parentGasUsed parentBaseFeePerGas
      = parentBaseFeePerGas
        - parentBaseFeePerGas * (parentGasLimit / ELASTICITY_MULTIPLIER - parentGasUsed)
            / (parentGasLimit / ELASTICITY_MULTIPLIER) / BASE_FEE_MAX_CHANGE_DENOMINATOR := by
  have hne : parentGasUsed ≠ parentGasLimit / ELASTICITY_MULTIPLIER := Nat.ne_of_lt h
  have hng : ¬ parentGasUsed > parentGasLimit / ELASTICITY_MULTIPLIER := Nat.not_lt.mpr (Nat.le_of_lt h)
  simp only [calculateBaseFeePerGas, hne, hng, ↓reduceIte]

/-- At or below the target, the base fee does not rise. -/
theorem calculateBaseFeePerGas_le_self {parentGasLimit parentGasUsed : Nat} (parentBaseFeePerGas : Nat)
    (h : parentGasUsed ≤ parentGasLimit / ELASTICITY_MULTIPLIER) :
    calculateBaseFeePerGas parentGasLimit parentGasUsed parentBaseFeePerGas ≤ parentBaseFeePerGas := by
  rcases Nat.lt_or_eq_of_le h with hlt | heq
  · rw [calculateBaseFeePerGas_of_lt _ hlt]
    exact Nat.sub_le _ _
  · rw [calculateBaseFeePerGas_of_eq _ heq]
    exact Nat.le_refl _

/-! ## How far the fee moves -/

/-- `max x 1` grows with `x`. -/
private theorem max_one_le_max_one {x y : Nat} (h : x ≤ y) : max x 1 ≤ max y 1 :=
  Nat.max_le.mpr ⟨Nat.le_trans h (Nat.le_max_left _ _), Nat.le_max_right _ _⟩

/-- A scaled distance is at most the fee if the distance is at most the target. -/
private theorem mul_div_le_of_le {fee delta target : Nat} (h : delta ≤ target) : fee * delta / target ≤ fee := by
  rcases Nat.eq_zero_or_pos target with h0 | hpos
  · simp [h0]
  · calc fee * delta / target ≤ fee * target / target := Nat.div_le_div_right (Nat.mul_le_mul_left _ h)
      _ = fee := Nat.mul_div_cancel _ hpos

/-- The base fee falls by at most `base_fee / 8`, whatever the parent used. -/
theorem sub_calculateBaseFeePerGas_le (parentGasLimit parentGasUsed parentBaseFeePerGas : Nat) :
    parentBaseFeePerGas - calculateBaseFeePerGas parentGasLimit parentGasUsed parentBaseFeePerGas
      ≤ parentBaseFeePerGas / BASE_FEE_MAX_CHANGE_DENOMINATOR := by
  rcases Nat.lt_or_ge parentGasUsed (parentGasLimit / ELASTICITY_MULTIPLIER) with hlt | hge
  · rw [calculateBaseFeePerGas_of_lt _ hlt]
    -- The distance below the target is at most the target.
    --
    -- So the fall is at most one eighth of the fee.
    have hfall := Nat.div_le_div_right (c := BASE_FEE_MAX_CHANGE_DENOMINATOR)
      (mul_div_le_of_le (fee := parentBaseFeePerGas) (Nat.sub_le (parentGasLimit / ELASTICITY_MULTIPLIER) parentGasUsed))
    rw [Nat.sub_sub_self (Nat.le_trans hfall (Nat.div_le_self _ _))]
    exact hfall
  · rcases Nat.lt_or_eq_of_le hge with hgt | heq
    · rw [calculateBaseFeePerGas_of_gt _ hgt, Nat.sub_eq_zero_of_le (Nat.le_add_right _ _)]
      exact Nat.zero_le _
    · rw [calculateBaseFeePerGas_of_eq _ heq.symm]
      simp

/-- Above the target, the base fee rises by at least 1. -/
theorem lt_calculateBaseFeePerGas {parentGasLimit parentGasUsed : Nat} (parentBaseFeePerGas : Nat)
    (h : parentGasLimit / ELASTICITY_MULTIPLIER < parentGasUsed) :
    parentBaseFeePerGas < calculateBaseFeePerGas parentGasLimit parentGasUsed parentBaseFeePerGas := by
  rw [calculateBaseFeePerGas_of_gt _ h]
  exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right _ _))

/-- If the parent used at most twice its target, the fee rises by at most `max (base_fee / 8) 1`. -/
theorem calculateBaseFeePerGas_le_of_le_two_mul {parentGasLimit parentGasUsed : Nat} (parentBaseFeePerGas : Nat)
    (h : parentGasUsed ≤ 2 * (parentGasLimit / ELASTICITY_MULTIPLIER)) :
    calculateBaseFeePerGas parentGasLimit parentGasUsed parentBaseFeePerGas
      ≤ parentBaseFeePerGas + max (parentBaseFeePerGas / BASE_FEE_MAX_CHANGE_DENOMINATOR) 1 := by
  rcases Nat.lt_or_ge (parentGasLimit / ELASTICITY_MULTIPLIER) parentGasUsed with hgt | hle
  · rw [calculateBaseFeePerGas_of_gt _ hgt]
    -- The distance above the target is at most the target.
    have hrise := Nat.div_le_div_right (c := BASE_FEE_MAX_CHANGE_DENOMINATOR)
      (mul_div_le_of_le (fee := parentBaseFeePerGas)
        (show parentGasUsed - parentGasLimit / ELASTICITY_MULTIPLIER ≤ parentGasLimit / ELASTICITY_MULTIPLIER by omega))
    exact Nat.add_le_add_left (max_one_le_max_one hrise) _
  · exact Nat.le_trans (calculateBaseFeePerGas_le_self _ hle) (Nat.le_add_right _ _)

/-- For a positive target, the distance `target + 1` gives the scaled distance `fee + fee / target`.

That is the distance of a parent that used `2 * target + 1`. -/
private theorem mul_succ_div {fee target : Nat} (h : 0 < target) : fee * (target + 1) / target = fee + fee / target := by
  rw [Nat.mul_succ, Nat.add_comm, Nat.add_mul_div_right _ _ h, Nat.add_comm]

/-- Up to the gas limit, the base fee rises by at most `max ((base_fee + base_fee / target) / 8) 1`.

An odd gas limit `2 * target + 1` lets the parent use one more than twice its target.

That extra unit of gas can add `base_fee / target` to the scaled distance.

For an even gas limit, the bound at twice the target gives the tighter `max (base_fee / 8) 1`. -/
theorem calculateBaseFeePerGas_le_of_le_gasLimit {parentGasLimit parentGasUsed : Nat} (parentBaseFeePerGas : Nat)
    (h : parentGasUsed ≤ parentGasLimit) :
    calculateBaseFeePerGas parentGasLimit parentGasUsed parentBaseFeePerGas
      ≤ parentBaseFeePerGas
        + max ((parentBaseFeePerGas + parentBaseFeePerGas / (parentGasLimit / ELASTICITY_MULTIPLIER))
            / BASE_FEE_MAX_CHANGE_DENOMINATOR) 1 := by
  rcases Nat.lt_or_ge (parentGasLimit / ELASTICITY_MULTIPLIER) parentGasUsed with hgt | hle
  · rw [calculateBaseFeePerGas_of_gt _ hgt]
    apply Nat.add_le_add_left
    apply max_one_le_max_one
    apply Nat.div_le_div_right
    rcases Nat.eq_zero_or_pos (parentGasLimit / ELASTICITY_MULTIPLIER) with h0 | hpos
    · -- A target of 0 makes the scaled distance 0, since `x / 0 = 0`.
      simp [h0]
    · -- The gas limit is at most `2 * target + 1`, so the distance is at most `target + 1`.
      have hdist : parentGasUsed - parentGasLimit / ELASTICITY_MULTIPLIER
          ≤ parentGasLimit / ELASTICITY_MULTIPLIER + 1 := by
        unfold ELASTICITY_MULTIPLIER at *
        omega
      calc parentBaseFeePerGas * (parentGasUsed - parentGasLimit / ELASTICITY_MULTIPLIER)
            / (parentGasLimit / ELASTICITY_MULTIPLIER)
          ≤ parentBaseFeePerGas * (parentGasLimit / ELASTICITY_MULTIPLIER + 1)
            / (parentGasLimit / ELASTICITY_MULTIPLIER) :=
            Nat.div_le_div_right (Nat.mul_le_mul_left _ hdist)
        _ = parentBaseFeePerGas + parentBaseFeePerGas / (parentGasLimit / ELASTICITY_MULTIPLIER) :=
            mul_succ_div hpos
  · exact Nat.le_trans (calculateBaseFeePerGas_le_self _ hle) (Nat.le_add_right _ _)

/-! ## The bounds are reached

For a positive target, three parents reach the three upper bounds above.

They are an empty parent, a parent at twice its target and a full parent with an odd gas limit.
-/

/-- For a positive target, an empty parent lowers the base fee by exactly `base_fee / 8`. -/
theorem calculateBaseFeePerGas_empty {parentGasLimit : Nat} (parentBaseFeePerGas : Nat)
    (h : 0 < parentGasLimit / ELASTICITY_MULTIPLIER) :
    calculateBaseFeePerGas parentGasLimit 0 parentBaseFeePerGas
      = parentBaseFeePerGas - parentBaseFeePerGas / BASE_FEE_MAX_CHANGE_DENOMINATOR := by
  rw [calculateBaseFeePerGas_of_lt _ h, Nat.sub_zero, Nat.mul_div_cancel _ h]

/-- A parent at twice a positive target raises the base fee by exactly `max (base_fee / 8) 1`. -/
theorem calculateBaseFeePerGas_two_mul {parentGasLimit : Nat} (parentBaseFeePerGas : Nat)
    (h : 0 < parentGasLimit / ELASTICITY_MULTIPLIER) :
    calculateBaseFeePerGas parentGasLimit (2 * (parentGasLimit / ELASTICITY_MULTIPLIER)) parentBaseFeePerGas
      = parentBaseFeePerGas + max (parentBaseFeePerGas / BASE_FEE_MAX_CHANGE_DENOMINATOR) 1 := by
  rw [calculateBaseFeePerGas_of_gt _ (by omega)]
  rw [show 2 * (parentGasLimit / ELASTICITY_MULTIPLIER) - parentGasLimit / ELASTICITY_MULTIPLIER
      = parentGasLimit / ELASTICITY_MULTIPLIER by omega, Nat.mul_div_cancel _ h]

/-- Take a full parent with an odd gas limit and a positive target.

The base fee then rises by exactly `max ((base_fee + base_fee / target) / 8) 1`. -/
theorem calculateBaseFeePerGas_odd_full {parentGasLimit : Nat} (parentBaseFeePerGas : Nat)
    (hodd : parentGasLimit % 2 = 1) (h : 0 < parentGasLimit / ELASTICITY_MULTIPLIER) :
    calculateBaseFeePerGas parentGasLimit parentGasLimit parentBaseFeePerGas
      = parentBaseFeePerGas
        + max ((parentBaseFeePerGas + parentBaseFeePerGas / (parentGasLimit / ELASTICITY_MULTIPLIER))
            / BASE_FEE_MAX_CHANGE_DENOMINATOR) 1 := by
  -- An odd gas limit is `2 * target + 1`, so a full parent is `target + 1` above its target.
  have hdist : parentGasLimit - parentGasLimit / ELASTICITY_MULTIPLIER
      = parentGasLimit / ELASTICITY_MULTIPLIER + 1 := by
    unfold ELASTICITY_MULTIPLIER at *
    omega
  rw [calculateBaseFeePerGas_of_gt _ (by omega), hdist, mul_succ_div h]

/-! ## When the fee changes -/

/-- The base fee rises exactly when the parent used more gas than its target. -/
theorem lt_calculateBaseFeePerGas_iff {parentGasLimit parentGasUsed : Nat}
    (parentBaseFeePerGas : Nat) :
    parentBaseFeePerGas < calculateBaseFeePerGas parentGasLimit parentGasUsed parentBaseFeePerGas ↔
      parentGasLimit / ELASTICITY_MULTIPLIER < parentGasUsed :=
  ⟨fun hrise => Nat.lt_of_not_le fun hle =>
      Nat.not_lt.mpr (calculateBaseFeePerGas_le_self _ hle) hrise,
    lt_calculateBaseFeePerGas _⟩

/-- The base fee falls exactly when use is below the target and the scaled distance is at least 8.

Below 8, its eighth rounds down to 0. -/
theorem calculateBaseFeePerGas_lt_self_iff {parentGasLimit parentGasUsed : Nat}
    (parentBaseFeePerGas : Nat) :
    calculateBaseFeePerGas parentGasLimit parentGasUsed parentBaseFeePerGas < parentBaseFeePerGas ↔
      parentGasUsed < parentGasLimit / ELASTICITY_MULTIPLIER ∧
        BASE_FEE_MAX_CHANGE_DENOMINATOR ≤
          parentBaseFeePerGas * (parentGasLimit / ELASTICITY_MULTIPLIER - parentGasUsed)
            / (parentGasLimit / ELASTICITY_MULTIPLIER) := by
  rcases Nat.lt_trichotomy parentGasUsed (parentGasLimit / ELASTICITY_MULTIPLIER) with
    hlt | heq | hgt
  · rw [calculateBaseFeePerGas_of_lt _ hlt]
    -- The scaled distance is at most the fee, so the subtraction does not stop at 0.
    have hscaled := mul_div_le_of_le (fee := parentBaseFeePerGas)
      (Nat.sub_le (parentGasLimit / ELASTICITY_MULTIPLIER) parentGasUsed)
    unfold BASE_FEE_MAX_CHANGE_DENOMINATOR
    omega
  · rw [calculateBaseFeePerGas_of_eq _ heq, heq]
    simp
  · have hrise := lt_calculateBaseFeePerGas parentBaseFeePerGas hgt
    omega

/-- The base fee stays exactly when use is at most the target and the scaled distance is below 8. -/
theorem calculateBaseFeePerGas_eq_self_iff {parentGasLimit parentGasUsed : Nat}
    (parentBaseFeePerGas : Nat) :
    calculateBaseFeePerGas parentGasLimit parentGasUsed parentBaseFeePerGas = parentBaseFeePerGas ↔
      parentGasUsed ≤ parentGasLimit / ELASTICITY_MULTIPLIER ∧
        parentBaseFeePerGas * (parentGasLimit / ELASTICITY_MULTIPLIER - parentGasUsed)
          / (parentGasLimit / ELASTICITY_MULTIPLIER) < BASE_FEE_MAX_CHANGE_DENOMINATOR := by
  -- The fee stays exactly when it neither rises nor falls.
  have hrise := lt_calculateBaseFeePerGas_iff (parentGasLimit := parentGasLimit)
    (parentGasUsed := parentGasUsed) parentBaseFeePerGas
  have hfall := calculateBaseFeePerGas_lt_self_iff (parentGasLimit := parentGasLimit)
    (parentGasUsed := parentGasUsed) parentBaseFeePerGas
  -- At the target, the scaled distance is 0.
  rcases Nat.lt_or_ge parentGasUsed (parentGasLimit / ELASTICITY_MULTIPLIER) with hlt | hge
  · omega
  · rw [Nat.sub_eq_zero_of_le hge, Nat.mul_zero, Nat.zero_div] at hfall ⊢
    unfold BASE_FEE_MAX_CHANGE_DENOMINATOR at hfall ⊢
    omega

/-! ## Symmetry and thresholds -/

/-- Take two parents with one gas limit and base fee.

One is below the target, and the other is the same distance above it.

Their next fees sum to twice the parent fee, plus 1 when the scaled distance is below 8. -/
theorem calculateBaseFeePerGas_add_mirror {limit used : Nat} (fee : Nat)
    (h : used < limit / ELASTICITY_MULTIPLIER) :
    calculateBaseFeePerGas limit used fee
        + calculateBaseFeePerGas limit (2 * (limit / ELASTICITY_MULTIPLIER) - used) fee
      = 2 * fee + (if fee * (limit / ELASTICITY_MULTIPLIER - used)
          / (limit / ELASTICITY_MULTIPLIER) < BASE_FEE_MAX_CHANGE_DENOMINATOR then 1 else 0) := by
  have hscaled := mul_div_le_of_le (fee := fee)
    (Nat.sub_le (limit / ELASTICITY_MULTIPLIER) used)
  have hmirror : limit / ELASTICITY_MULTIPLIER
      < 2 * (limit / ELASTICITY_MULTIPLIER) - used := by omega
  rw [calculateBaseFeePerGas_of_lt _ h, calculateBaseFeePerGas_of_gt _ hmirror,
    show 2 * (limit / ELASTICITY_MULTIPLIER) - used - limit / ELASTICITY_MULTIPLIER
      = limit / ELASTICITY_MULTIPLIER - used by omega]
  unfold BASE_FEE_MAX_CHANGE_DENOMINATOR
  generalize fee * (limit / ELASTICITY_MULTIPLIER - used)
    / (limit / ELASTICITY_MULTIPLIER) = s at hscaled ⊢
  split <;> omega

/-- Take a parent below its target.

The fee falls by `m` or more exactly when the scaled distance is `8 * m` or more.

For `m = 1`, this is when the fee falls at all. -/
theorem calculateBaseFeePerGas_add_le_self_iff {limit used : Nat} (fee m : Nat)
    (h : used < limit / ELASTICITY_MULTIPLIER) :
    calculateBaseFeePerGas limit used fee + m ≤ fee ↔
      BASE_FEE_MAX_CHANGE_DENOMINATOR * m * (limit / ELASTICITY_MULTIPLIER)
        ≤ fee * (limit / ELASTICITY_MULTIPLIER - used) := by
  have hscaled := mul_div_le_of_le (fee := fee)
    (Nat.sub_le (limit / ELASTICITY_MULTIPLIER) used)
  rw [calculateBaseFeePerGas_of_lt _ h]
  calc
    _ ↔ BASE_FEE_MAX_CHANGE_DENOMINATOR * m
        ≤ fee * (limit / ELASTICITY_MULTIPLIER - used) / (limit / ELASTICITY_MULTIPLIER) := by
      unfold BASE_FEE_MAX_CHANGE_DENOMINATOR
      omega
    _ ↔ _ := Nat.le_div_iff_mul_le (Nat.zero_lt_of_lt h)

/-- Take a positive target and `m ≥ 2`.

The fee rises by `m` or more exactly when the scaled distance above the target is `8 * m` or more.

At or below the target, neither holds. -/
theorem self_add_le_calculateBaseFeePerGas_iff {limit used : Nat} (fee m : Nat)
    (ht : 0 < limit / ELASTICITY_MULTIPLIER) (hm : 2 ≤ m) :
    fee + m ≤ calculateBaseFeePerGas limit used fee ↔
      BASE_FEE_MAX_CHANGE_DENOMINATOR * m * (limit / ELASTICITY_MULTIPLIER)
        ≤ fee * (used - limit / ELASTICITY_MULTIPLIER) := by
  rcases Nat.lt_or_ge (limit / ELASTICITY_MULTIPLIER) used with h | h
  · rw [calculateBaseFeePerGas_of_gt _ h]
    calc
      _ ↔ BASE_FEE_MAX_CHANGE_DENOMINATOR * m
          ≤ fee * (used - limit / ELASTICITY_MULTIPLIER) / (limit / ELASTICITY_MULTIPLIER) := by
        unfold BASE_FEE_MAX_CHANGE_DENOMINATOR
        omega
      _ ↔ _ := Nat.le_div_iff_mul_le ht
  · -- At or below the target, the fee does not rise and the distance above it is 0.
    have hle := calculateBaseFeePerGas_le_self (parentGasUsed := used) fee h
    rw [Nat.sub_eq_zero_of_le h, Nat.mul_zero]
    have hpos : 0 < BASE_FEE_MAX_CHANGE_DENOMINATOR * m * (limit / ELASTICITY_MULTIPLIER) :=
      Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) ht
    omega

/-- For a positive gas target, the least parent base fee whose next base fee reaches `bound`. -/
def leastBaseFeeReaching (parentGasLimit parentGasUsed bound : Nat) : Nat :=
  -- `t`, the gas target of the parent.
  let parentGasTarget := parentGasLimit / ELASTICITY_MULTIPLIER
  -- `8 * t`, the divisor of `f * |u - t|` in one change of the fee.
  let divisor := BASE_FEE_MAX_CHANGE_DENOMINATOR * parentGasTarget
  -- Every fee reaches 0.
  if bound = 0 then 0
  -- `u = t`: the fee stays.
  else if parentGasUsed = parentGasTarget then bound
  -- `u < t`: the next fee is below `bound` exactly when `f * (7t + u) ≤ (bound - 1) * 8t`.
  else if parentGasUsed < parentGasTarget then
    (bound - 1) * divisor / (divisor - (parentGasTarget - parentGasUsed)) + 1
  -- `u > t`: the fee rises by at least 1, so a fee of `bound - 1` already reaches `bound`.
  --
  -- Below that, the next fee stays below `bound` exactly when `f * (7t + u) < bound * 8t`.
  else
    min (bound - 1)
      ((bound * divisor - 1) / (divisor + (parentGasUsed - parentGasTarget)) + 1)

/-- Take a positive gas target.

The next fee is below a bound exactly when the parent fee is below the least fee reaching it. -/
theorem calculateBaseFeePerGas_lt_iff {limit used fee bound : Nat}
    -- The gas target of the parent is positive.
    (ht : 0 < limit / ELASTICITY_MULTIPLIER) :
    -- The next base fee is below `bound`.
    calculateBaseFeePerGas limit used fee < bound ↔
      -- The parent base fee is below the least fee that reaches `bound`.
      fee < leastBaseFeeReaching limit used bound := by
  rcases Nat.eq_zero_or_pos bound with rfl | hbound
  · simp [leastBaseFeeReaching]
  rcases Nat.lt_trichotomy used (limit / ELASTICITY_MULTIPLIER) with hlt | heq | hgt
  · rw [calculateBaseFeePerGas_of_lt _ hlt, Nat.div_div_eq_div_mul]
    simp only [leastBaseFeeReaching, Nat.ne_of_gt hbound, Nat.ne_of_lt hlt, hlt, ↓reduceIte]
    unfold ELASTICITY_MULTIPLIER BASE_FEE_MAX_CHANGE_DENOMINATOR at *
    -- Left: `(f - (bound - 1)) * 8t ≤ f * (t - u)`; right: `f * (7t + u) ≤ (bound - 1) * 8t`.
    rw [Nat.mul_comm _ 8, Nat.lt_add_one_iff, Nat.le_div_iff_mul_le (by omega),
      show fee - fee * (limit / 2 - used) / (8 * (limit / 2)) < bound
          ↔ fee - (bound - 1) ≤ fee * (limit / 2 - used) / (8 * (limit / 2)) by
        generalize fee * (limit / 2 - used) / (8 * (limit / 2)) = q; omega,
      Nat.le_div_iff_mul_le (by omega), Nat.sub_mul]
    have he : limit / 2 - used ≤ 8 * (limit / 2) := by omega
    generalize limit / 2 - used = e at *
    generalize 8 * (limit / 2) = d at *
    have hC : fee * e ≤ fee * d := Nat.mul_le_mul_left _ he
    rw [Nat.mul_sub]
    omega
  · rw [calculateBaseFeePerGas_of_eq _ heq]
    simp only [leastBaseFeeReaching, Nat.ne_of_gt hbound, heq, ↓reduceIte]
  · rw [calculateBaseFeePerGas_of_gt _ hgt, Nat.div_div_eq_div_mul]
    simp only [leastBaseFeeReaching, Nat.ne_of_gt hbound, Nat.ne_of_gt hgt,
      Nat.lt_asymm hgt, ↓reduceIte]
    unfold ELASTICITY_MULTIPLIER BASE_FEE_MAX_CHANGE_DENOMINATOR at *
    -- The rise is at least 1, and the fee plus an eighth of the scaled distance is below `bound`.
    rw [Nat.mul_comm _ 8, Nat.lt_min, Nat.lt_add_one_iff, Nat.le_div_iff_mul_le (by omega),
      show fee + max (fee * (used - limit / 2) / (8 * (limit / 2))) 1 < bound
          ↔ fee < bound - 1 ∧ fee * (used - limit / 2) / (8 * (limit / 2)) < bound - fee by
        generalize fee * (used - limit / 2) / (8 * (limit / 2)) = q; omega,
      Nat.div_lt_iff_lt_mul (by omega), Nat.mul_add, Nat.sub_mul]
    have hT : 0 < bound * (8 * (limit / 2)) := Nat.mul_pos hbound (by omega)
    omega

/-! ## Monotonicity and positivity -/

/-- With the same gas limit and base fee, a parent that used more gas never gives a lower fee. -/
theorem calculateBaseFeePerGas_mono (parentGasLimit : Nat) {parentGasUsed parentGasUsed' : Nat}
    (parentBaseFeePerGas : Nat) (h : parentGasUsed ≤ parentGasUsed') :
    calculateBaseFeePerGas parentGasLimit parentGasUsed parentBaseFeePerGas
      ≤ calculateBaseFeePerGas parentGasLimit parentGasUsed' parentBaseFeePerGas := by
  rcases Nat.lt_or_ge (parentGasLimit / ELASTICITY_MULTIPLIER) parentGasUsed' with hgt' | hle'
  · rcases Nat.lt_or_ge (parentGasLimit / ELASTICITY_MULTIPLIER) parentGasUsed with hgt | hle
    · -- Both above the target: the larger distance gives the larger rise.
      rw [calculateBaseFeePerGas_of_gt _ hgt, calculateBaseFeePerGas_of_gt _ hgt']
      apply Nat.add_le_add_left
      apply max_one_le_max_one
      apply Nat.div_le_div_right
      apply Nat.div_le_div_right
      exact Nat.mul_le_mul_left _ (by omega)
    · -- Only the second is above the target.
      exact Nat.le_trans (calculateBaseFeePerGas_le_self _ hle)
        (Nat.le_of_lt (lt_calculateBaseFeePerGas _ hgt'))
  · rcases Nat.lt_or_eq_of_le hle' with hlt' | heq'
    · -- Both below the target: the smaller distance gives the smaller fall.
      rw [calculateBaseFeePerGas_of_lt _ (Nat.lt_of_le_of_lt h hlt'), calculateBaseFeePerGas_of_lt _ hlt']
      apply Nat.sub_le_sub_left
      apply Nat.div_le_div_right
      apply Nat.div_le_div_right
      exact Nat.mul_le_mul_left _ (by omega)
    · -- The second is at the target.
      rw [calculateBaseFeePerGas_of_eq _ heq']
      exact calculateBaseFeePerGas_le_self _ (by omega)

/-- Take a positive target and a distance at most the target.

A higher fee raises the scaled distance by at most the difference of fees. -/
private theorem scaled_distance_sub_le {fee fee' distance target : Nat}
    (hf : fee ≤ fee') (hd : distance ≤ target) (ht : 0 < target) :
    fee' * distance / target ≤ fee * distance / target + (fee' - fee) := by
  calc
    fee' * distance / target = (fee * distance + (fee' - fee) * distance) / target := by
      rw [← Nat.add_mul, Nat.add_sub_cancel' hf]
    _ ≤ (fee * distance + (fee' - fee) * target) / target :=
      Nat.div_le_div_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ hd) _)
    _ = _ := Nat.add_mul_div_right _ _ ht

/-- With the same gas limit and gas used, a parent with a higher base fee never gives a lower fee.

Below the target, each extra unit of the parent's fee adds at most 1 to the scaled distance.

So it adds at most 1 to the fall. -/
theorem calculateBaseFeePerGas_mono_baseFee (parentGasLimit parentGasUsed : Nat)
    {parentBaseFeePerGas parentBaseFeePerGas' : Nat} (h : parentBaseFeePerGas ≤ parentBaseFeePerGas') :
    calculateBaseFeePerGas parentGasLimit parentGasUsed parentBaseFeePerGas
      ≤ calculateBaseFeePerGas parentGasLimit parentGasUsed parentBaseFeePerGas' := by
  rcases Nat.lt_or_ge parentGasUsed (parentGasLimit / ELASTICITY_MULTIPLIER) with hlt | hge
  · rw [calculateBaseFeePerGas_of_lt _ hlt, calculateBaseFeePerGas_of_lt _ hlt]
    have hpos : 0 < parentGasLimit / ELASTICITY_MULTIPLIER := by omega
    generalize parentGasLimit / ELASTICITY_MULTIPLIER = target at hlt hpos ⊢
    have hdist : target - parentGasUsed ≤ target := Nat.sub_le _ _
    -- The scaled distance of the higher fee exceeds the other by at most the difference of fees.
    have hstep := scaled_distance_sub_le h hdist hpos
    -- Each scaled distance is at most its fee.
    have hle := mul_div_le_of_le (fee := parentBaseFeePerGas) hdist
    have hle' := mul_div_le_of_le (fee := parentBaseFeePerGas') hdist
    generalize parentBaseFeePerGas * (target - parentGasUsed) / target = scaled at hstep hle ⊢
    generalize parentBaseFeePerGas' * (target - parentGasUsed) / target = scaled' at hstep hle' ⊢
    unfold BASE_FEE_MAX_CHANGE_DENOMINATOR
    omega
  · rcases Nat.lt_or_eq_of_le hge with hgt | heq
    · -- Above the target, the higher fee gives the larger rise.
      rw [calculateBaseFeePerGas_of_gt _ hgt, calculateBaseFeePerGas_of_gt _ hgt]
      exact Nat.add_le_add h (max_one_le_max_one
        (Nat.div_le_div_right (Nat.div_le_div_right (Nat.mul_le_mul_right _ h))))
    · rw [calculateBaseFeePerGas_of_eq _ heq.symm, calculateBaseFeePerGas_of_eq _ heq.symm]
      exact h

/-- With positive denominators, cross multiplication bounds one quotient by another. -/
private theorem div_le_div_of_cross_mul_le {a b d e : Nat} (hd : 0 < d) (he : 0 < e)
    (h : a * e ≤ b * d) : a / d ≤ b / e := by
  rw [Nat.le_div_iff_mul_le he]
  apply Nat.le_of_mul_le_mul_right (c := d) _ hd
  calc
    (a / d * e) * d = (a / d * d) * e := Nat.mul_right_comm _ _ _
    _ ≤ a * e := Nat.mul_le_mul_right e (Nat.div_mul_le_self a d)
    _ ≤ b * d := h

/-- Increasing the gas limit cannot raise the next fee if the smaller target is positive. -/
theorem calculateBaseFeePerGas_anti_gasLimit {limit limit' : Nat} (used fee : Nat)
    (ht : 0 < limit / ELASTICITY_MULTIPLIER) (h : limit ≤ limit') :
    calculateBaseFeePerGas limit' used fee ≤ calculateBaseFeePerGas limit used fee := by
  let target := limit / ELASTICITY_MULTIPLIER
  let target' := limit' / ELASTICITY_MULTIPLIER
  have htarget : target ≤ target' := Nat.div_le_div_right h
  have ht' : 0 < target' := Nat.lt_of_lt_of_le ht htarget
  rcases Nat.lt_trichotomy used target with hlt | heq | hgt
  · have hlt' := Nat.lt_of_lt_of_le hlt htarget
    -- Below both targets, the fraction of target gas left unused increases.
    have hcross : (target - used) * target' ≤ (target' - used) * target := by
      rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm target target']
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_left used htarget) _
    have hscaled : fee * (target - used) / target ≤ fee * (target' - used) / target' :=
      div_le_div_of_cross_mul_le ht ht'
        (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left fee hcross)
    rw [calculateBaseFeePerGas_of_lt (parentGasLimit := limit') _ hlt',
      calculateBaseFeePerGas_of_lt (parentGasLimit := limit) _ hlt]
    exact Nat.sub_le_sub_left (Nat.div_le_div_right hscaled) _
  · rw [calculateBaseFeePerGas_of_eq (parentGasLimit := limit) _ heq]
    exact calculateBaseFeePerGas_le_self _ (Nat.le_trans (Nat.le_of_eq heq) htarget)
  · rcases Nat.lt_or_ge target' used with hgt' | hle'
    · -- Above both targets, the excess as a fraction of the target decreases.
      have hcross : (used - target') * target ≤ (used - target) * target' := by
        rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm target' target]
        exact Nat.sub_le_sub_right (Nat.mul_le_mul_left used htarget) _
      have hscaled : fee * (used - target') / target' ≤ fee * (used - target) / target :=
        div_le_div_of_cross_mul_le ht' ht
          (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left fee hcross)
      rw [calculateBaseFeePerGas_of_gt (parentGasLimit := limit') _ hgt',
        calculateBaseFeePerGas_of_gt (parentGasLimit := limit) _ hgt]
      exact Nat.add_le_add_left (max_one_le_max_one (Nat.div_le_div_right hscaled)) _
    · exact Nat.le_trans (calculateBaseFeePerGas_le_self _ hle')
        (Nat.le_of_lt (lt_calculateBaseFeePerGas _ hgt))

/-- Take a parent that used at most twice its target, and raise its fee by `d`.

Eight times the next fee then rises by at most `9 * d + 7`. -/
theorem calculateBaseFeePerGas_baseFee_upper_bound {limit used fee fee' : Nat}
    (hu : used ≤ 2 * (limit / ELASTICITY_MULTIPLIER)) (hf : fee ≤ fee') :
    8 * calculateBaseFeePerGas limit used fee' ≤
      8 * calculateBaseFeePerGas limit used fee + 9 * (fee' - fee) + 7 := by
  rcases Nat.lt_trichotomy used (limit / ELASTICITY_MULTIPLIER) with hlt | heq | hgt
  · rw [calculateBaseFeePerGas_of_lt fee' hlt, calculateBaseFeePerGas_of_lt fee hlt]
    generalize limit / ELASTICITY_MULTIPLIER = target at hlt ⊢
    have hd : target - used ≤ target := Nat.sub_le _ _
    -- The scaled distance grows with the fee, and the smaller one is at most its fee.
    have hmono : fee * (target - used) / target ≤ fee' * (target - used) / target :=
      Nat.div_le_div_right (Nat.mul_le_mul_right _ hf)
    have hle := mul_div_le_of_le (fee := fee) hd
    unfold BASE_FEE_MAX_CHANGE_DENOMINATOR
    omega
  · rw [calculateBaseFeePerGas_of_eq fee' heq, calculateBaseFeePerGas_of_eq fee heq]
    omega
  · rw [calculateBaseFeePerGas_of_gt fee' hgt, calculateBaseFeePerGas_of_gt fee hgt]
    generalize limit / ELASTICITY_MULTIPLIER = target at hgt hu ⊢
    -- The excess is at most the target, so the scaled distances differ by at most `d`.
    have hd : used - target ≤ target := by omega
    have hscaled := scaled_distance_sub_le hf hd (by omega)
    unfold BASE_FEE_MAX_CHANGE_DENOMINATOR
    omega

/-- Raise the fee of a parent by `d`.

Eight times the next fee then rises by at least `7 * d - 7`. -/
theorem calculateBaseFeePerGas_baseFee_lower_bound {limit used fee fee' : Nat} (hf : fee ≤ fee') :
    8 * calculateBaseFeePerGas limit used fee + 7 * (fee' - fee) ≤
      8 * calculateBaseFeePerGas limit used fee' + 7 := by
  rcases Nat.lt_trichotomy used (limit / ELASTICITY_MULTIPLIER) with hlt | heq | hgt
  · rw [calculateBaseFeePerGas_of_lt fee' hlt, calculateBaseFeePerGas_of_lt fee hlt]
    generalize limit / ELASTICITY_MULTIPLIER = target at hlt ⊢
    have hd : target - used ≤ target := Nat.sub_le _ _
    -- Each scaled distance is at most its fee, and they differ by at most `d`.
    have hscaled := scaled_distance_sub_le hf hd (Nat.zero_lt_of_lt hlt)
    have hle := mul_div_le_of_le (fee := fee) hd
    have hle' := mul_div_le_of_le (fee := fee') hd
    unfold BASE_FEE_MAX_CHANGE_DENOMINATOR
    omega
  · rw [calculateBaseFeePerGas_of_eq fee' heq, calculateBaseFeePerGas_of_eq fee heq]
    omega
  · -- Above the target, the higher fee gives the larger rise.
    rw [calculateBaseFeePerGas_of_gt fee' hgt, calculateBaseFeePerGas_of_gt fee hgt]
    have hrise := max_one_le_max_one (Nat.div_le_div_right (c := BASE_FEE_MAX_CHANGE_DENOMINATOR)
      (Nat.div_le_div_right (c := limit / ELASTICITY_MULTIPLIER)
        (Nat.mul_le_mul_right (used - limit / ELASTICITY_MULTIPLIER) hf)))
    omega

/-- A positive base fee stays positive. -/
theorem calculateBaseFeePerGas_pos (parentGasLimit parentGasUsed : Nat) {parentBaseFeePerGas : Nat}
    (h : 0 < parentBaseFeePerGas) :
    0 < calculateBaseFeePerGas parentGasLimit parentGasUsed parentBaseFeePerGas := by
  -- The fall is at most `base_fee / 8`, which is below a positive fee.
  have hfall := sub_calculateBaseFeePerGas_le parentGasLimit parentGasUsed parentBaseFeePerGas
  have heighth : parentBaseFeePerGas / BASE_FEE_MAX_CHANGE_DENOMINATOR < parentBaseFeePerGas :=
    Nat.div_lt_self h (by decide)
  omega

/-! ## One more unit of gas

The gas target `t` sets the threshold `8 * t` on the base fee `f` of the parent.

Here 8 is the change denominator of [EIP-1559][eip-1559].

At or below it, one more unit of gas raises the next base fee by at most 1.

At or above it, for a positive target, one more unit of gas raises the next base fee by at least 1.

[eip-1559]: https://eips.ethereum.org/EIPS/eip-1559#specification
-/

/-- Adding `b ≤ d` raises a quotient by `d` by at most 1; adding `b ≥ d`, by at least 1. -/
private theorem add_div_bounds (a b d : Nat) (hd : 0 < d) :
    (b ≤ d → (a + b) / d ≤ a / d + 1) ∧ (d ≤ b → a / d + 1 ≤ (a + b) / d) := by
  rw [← Nat.add_div_right a hd]
  exact ⟨fun h => Nat.div_le_div_right (Nat.add_le_add_left h _),
    fun h => Nat.div_le_div_right (Nat.add_le_add_left h _)⟩

/-- For `t > 0`, one more gas unit moves the fee at most 1 if `f ≤ 8t`, at least 1 if `8t ≤ f`. -/
private theorem calculateBaseFeePerGas_succ_bounds {limit : Nat} (fee used : Nat)
    (ht : 0 < limit / ELASTICITY_MULTIPLIER) :
    (fee ≤ limit / ELASTICITY_MULTIPLIER * BASE_FEE_MAX_CHANGE_DENOMINATOR →
      calculateBaseFeePerGas limit (used + 1) fee ≤ calculateBaseFeePerGas limit used fee + 1) ∧
    (limit / ELASTICITY_MULTIPLIER * BASE_FEE_MAX_CHANGE_DENOMINATOR ≤ fee →
      calculateBaseFeePerGas limit used fee + 1 ≤ calculateBaseFeePerGas limit (used + 1) fee) := by
  have hd : 0 < limit / ELASTICITY_MULTIPLIER * BASE_FEE_MAX_CHANGE_DENOMINATOR :=
    Nat.mul_pos ht (by decide)
  rcases Nat.lt_or_ge used (limit / ELASTICITY_MULTIPLIER) with hlt | hge
  · -- Below the target at `used`: the fall shrinks from `t - used` to `t - (used + 1)` steps.
    have hfall : fee * (limit / ELASTICITY_MULTIPLIER - used)
        / (limit / ELASTICITY_MULTIPLIER * BASE_FEE_MAX_CHANGE_DENOMINATOR) ≤ fee :=
      mul_div_le_of_le (Nat.le_trans (Nat.sub_le _ _) (Nat.le_mul_of_pos_right _ (by decide)))
    have h := add_div_bounds (fee * (limit / ELASTICITY_MULTIPLIER - (used + 1))) fee _ hd
    rw [← Nat.mul_add_one,
      show limit / ELASTICITY_MULTIPLIER - (used + 1) + 1 = limit / ELASTICITY_MULTIPLIER - used
        by omega] at h
    rw [calculateBaseFeePerGas_of_lt fee hlt, Nat.div_div_eq_div_mul]
    rcases Nat.lt_or_eq_of_le (show used + 1 ≤ limit / ELASTICITY_MULTIPLIER from hlt) with
        hlt' | heq'
    · rw [calculateBaseFeePerGas_of_lt fee hlt', Nat.div_div_eq_div_mul]
      omega
    · rw [calculateBaseFeePerGas_of_eq fee heq']
      rw [show limit / ELASTICITY_MULTIPLIER - (used + 1) = 0 by omega, Nat.mul_zero,
        Nat.zero_div] at h
      omega
  · -- At or above the target at `used`: the rise grows from `used - t` to `used - t + 1` steps.
    have h := add_div_bounds (fee * (used - limit / ELASTICITY_MULTIPLIER)) fee _ hd
    rw [calculateBaseFeePerGas_of_gt fee (Nat.lt_succ_of_le hge), Nat.div_div_eq_div_mul,
      show used + 1 - limit / ELASTICITY_MULTIPLIER = used - limit / ELASTICITY_MULTIPLIER + 1
        by omega, Nat.mul_add_one]
    rcases Nat.lt_or_eq_of_le hge with hgt | heq
    · rw [calculateBaseFeePerGas_of_gt fee hgt, Nat.div_div_eq_div_mul]
      -- From `8t ≤ f`, the rise at `used` is at least 1 already.
      have hone : limit / ELASTICITY_MULTIPLIER * BASE_FEE_MAX_CHANGE_DENOMINATOR ≤ fee →
          1 ≤ fee * (used - limit / ELASTICITY_MULTIPLIER)
            / (limit / ELASTICITY_MULTIPLIER * BASE_FEE_MAX_CHANGE_DENOMINATOR) := fun hf =>
        (Nat.le_div_iff_mul_le hd).mpr
          (Nat.one_mul _ ▸ Nat.le_trans hf (Nat.le_mul_of_pos_right fee (by omega)))
      omega
    · rw [calculateBaseFeePerGas_of_eq fee heq.symm]
      rw [← heq, Nat.sub_self, Nat.mul_zero, Nat.zero_add, Nat.zero_div] at h
      rw [← heq, Nat.sub_self, Nat.mul_zero, Nat.zero_add]
      omega

/-- One more unit of gas raises the next base fee by at most 1 for `f ≤ 8t` or a zero target. -/
private theorem calculateBaseFeePerGas_succ_le {limit : Nat} (fee used : Nat)
    (hf : fee ≤ limit / ELASTICITY_MULTIPLIER * BASE_FEE_MAX_CHANGE_DENOMINATOR ∨
      limit / ELASTICITY_MULTIPLIER = 0) :
    calculateBaseFeePerGas limit (used + 1) fee ≤ calculateBaseFeePerGas limit used fee + 1 := by
  rcases Nat.eq_zero_or_pos (limit / ELASTICITY_MULTIPLIER) with h0 | ht
  · -- With a zero target, `x / 0 = 0` makes the fee `f + 1` at every positive gas used.
    have hlow := calculateBaseFeePerGas_mono limit fee (Nat.zero_le used)
    rw [calculateBaseFeePerGas_of_eq fee h0.symm] at hlow
    rw [calculateBaseFeePerGas_of_gt fee (by omega), h0, Nat.div_zero, Nat.zero_div]
    omega
  · exact (calculateBaseFeePerGas_succ_bounds fee used ht).1 (by omega)

/-- Steps of `a` bounded by steps of `b` on `[lo, hi)` add up across the interval. -/
private theorem add_le_add_of_steps (a b : Nat → Nat) {lo hi : Nat} (hle : lo ≤ hi)
    (step : ∀ n, lo ≤ n → n < hi → a (n + 1) + b n ≤ a n + b (n + 1)) :
    a hi + b lo ≤ a lo + b hi := by
  induction hle with
  | refl => exact Nat.le_refl _
  | @step hi h ih =>
    simp only [Nat.succ_eq_add_one]
    have := ih (fun n hn kn => step n hn (by omega))
    have := step hi h (by omega)
    omega

/-- For `f ≤ 8t` or a zero target, more gas raises the next base fee by at most the extra gas. -/
private theorem calculateBaseFeePerGas_le_add_sub_of_or {limit : Nat} (fee lo hi : Nat)
    (hf : fee ≤ limit / ELASTICITY_MULTIPLIER * BASE_FEE_MAX_CHANGE_DENOMINATOR ∨
      limit / ELASTICITY_MULTIPLIER = 0) :
    calculateBaseFeePerGas limit hi fee ≤ calculateBaseFeePerGas limit lo fee + (hi - lo) := by
  rcases Nat.le_total lo hi with hle | hle
  · have := add_le_add_of_steps (fun n => calculateBaseFeePerGas limit n fee) id hle
      (fun n _ _ => by
        have := calculateBaseFeePerGas_succ_le fee n hf
        simp only [id]
        omega)
    simp only [id] at this
    omega
  · have := calculateBaseFeePerGas_mono limit fee hle
    omega

/-- For `f ≤ 8t`, more gas used raises the next base fee by at most the extra gas. -/
theorem calculateBaseFeePerGas_le_add_sub {limit : Nat} (fee lo hi : Nat)
    (hf : fee ≤ limit / ELASTICITY_MULTIPLIER * BASE_FEE_MAX_CHANGE_DENOMINATOR) :
    calculateBaseFeePerGas limit hi fee ≤ calculateBaseFeePerGas limit lo fee + (hi - lo) :=
  calculateBaseFeePerGas_le_add_sub_of_or fee lo hi (Or.inl hf)

/-- For `t > 0` and `8t ≤ f`, more gas used raises the next base fee by at least the extra gas. -/
theorem calculateBaseFeePerGas_add_sub_le {limit : Nat} (fee : Nat) {lo hi : Nat}
    -- The parent gas target is positive.
    (ht : 0 < limit / ELASTICITY_MULTIPLIER)
    -- The parent base fee is at least eight times that target.
    (hf : limit / ELASTICITY_MULTIPLIER * BASE_FEE_MAX_CHANGE_DENOMINATOR ≤ fee)
    -- The gas uses are ordered.
    (hle : lo ≤ hi) :
    -- The fee at `hi` is at least the fee at `lo` plus the extra gas.
    calculateBaseFeePerGas limit lo fee + (hi - lo) ≤ calculateBaseFeePerGas limit hi fee := by
  have := add_le_add_of_steps id (fun n => calculateBaseFeePerGas limit n fee) hle
    (fun n _ _ => by
      have := (calculateBaseFeePerGas_succ_bounds fee n ht).2 hf
      simp only [id]
      omega)
  simp only [id] at this
  omega

/-- For `t > 0`, the next base fee strictly rises with the gas used exactly when `8t ≤ f`. -/
theorem calculateBaseFeePerGas_strictMono_iff {limit : Nat} (fee : Nat)
    (ht : 0 < limit / ELASTICITY_MULTIPLIER) :
    (∀ u v, u < v → calculateBaseFeePerGas limit u fee < calculateBaseFeePerGas limit v fee) ↔
      limit / ELASTICITY_MULTIPLIER * BASE_FEE_MAX_CHANGE_DENOMINATOR ≤ fee := by
  constructor
  · intro strict
    refine Nat.le_of_not_lt fun hf => ?_
    -- For `f < 8t`, one unit below the target leaves the fee as it is at the target.
    have hbelow := calculateBaseFeePerGas_of_lt (parentGasLimit := limit) fee
      (show limit / ELASTICITY_MULTIPLIER - 1 < limit / ELASTICITY_MULTIPLIER by omega)
    rw [show limit / ELASTICITY_MULTIPLIER - (limit / ELASTICITY_MULTIPLIER - 1) = 1 by omega,
      Nat.mul_one, Nat.div_div_eq_div_mul, Nat.div_eq_of_lt hf, Nat.sub_zero] at hbelow
    have := strict (limit / ELASTICITY_MULTIPLIER - 1) (limit / ELASTICITY_MULTIPLIER) (by omega)
    rw [hbelow, calculateBaseFeePerGas_of_eq fee rfl] at this
    exact Nat.lt_irrefl _ this
  · intro hf u v huv
    have := calculateBaseFeePerGas_add_sub_le fee ht hf (Nat.le_of_lt huv)
    omega

/-- Every fee between the end fees is hit in `[lo, hi]` iff the fee span is at most the gas span. -/
theorem calculateBaseFeePerGas_interval_surjective_iff {limit : Nat} (fee : Nat) {lo hi : Nat}
    -- The gas-use interval endpoints are ordered.
    (hle : lo ≤ hi) :
    -- Every integer fee in the endpoint range is attained by some gas use in `[lo, hi]`,
    (∀ y, calculateBaseFeePerGas limit lo fee ≤ y → y ≤ calculateBaseFeePerGas limit hi fee →
      ∃ u, lo ≤ u ∧ u ≤ hi ∧ calculateBaseFeePerGas limit u fee = y) ↔
    -- exactly when the endpoint fee span is at most the interval width.
    calculateBaseFeePerGas limit hi fee - calculateBaseFeePerGas limit lo fee ≤ hi - lo := by
  constructor
  · intro covers
    -- A step of 2 or more at some `n` would skip the fee just above the fee at `n`.
    have := add_le_add_of_steps (fun n => calculateBaseFeePerGas limit n fee) id hle
      (fun n hlon hnhi => by
        simp only [id]
        refine Nat.le_of_not_lt fun jump => ?_
        obtain ⟨u, _, _, hu⟩ := covers (calculateBaseFeePerGas limit n fee + 1)
          (by have := calculateBaseFeePerGas_mono limit fee hlon; omega)
          (by have := calculateBaseFeePerGas_mono limit fee (show n + 1 ≤ hi by omega); omega)
        rcases Nat.lt_or_ge n u with h | h
        · have := calculateBaseFeePerGas_mono limit fee (show n + 1 ≤ u by omega)
          omega
        · have := calculateBaseFeePerGas_mono limit fee h
          omega)
    simp only [id] at this
    omega
  · intro span y ylo yhi
    by_cases hf : fee ≤ limit / ELASTICITY_MULTIPLIER * BASE_FEE_MAX_CHANGE_DENOMINATOR ∨
        limit / ELASTICITY_MULTIPLIER = 0
    · -- The fee climbs by at most 1 per unit of gas, so it meets `y` on the way.
      suffices ∀ x, lo ≤ x → x ≤ hi → y ≤ calculateBaseFeePerGas limit x fee →
          ∃ u, lo ≤ u ∧ u ≤ x ∧ calculateBaseFeePerGas limit u fee = y from
        this hi hle (Nat.le_refl _) yhi
      intro x hxlo
      induction hxlo with
      | refl => exact fun _ h => ⟨lo, Nat.le_refl _, Nat.le_refl _, by omega⟩
      | @step x h ih =>
        simp only [Nat.succ_eq_add_one]
        intro hxhi upper
        by_cases yes : y ≤ calculateBaseFeePerGas limit x fee
        · obtain ⟨u, hlo, hux, e⟩ := ih (by omega) yes
          exact ⟨u, hlo, by omega, e⟩
        · have := calculateBaseFeePerGas_succ_le fee x hf
          exact ⟨x + 1, Nat.le.step h, Nat.le_refl _, by omega⟩
    · -- For a positive target and `8t ≤ f`, the fee climbs by exactly 1 per unit of gas here.
      obtain ⟨hf, ht⟩ := not_or.mp hf
      replace ht := Nat.pos_of_ne_zero ht
      replace hf := Nat.le_of_lt (Nat.not_le.mp hf)
      let x := lo + (y - calculateBaseFeePerGas limit lo fee)
      have hlow := calculateBaseFeePerGas_add_sub_le fee ht hf hle
      have hxlo : lo ≤ x := Nat.le_add_right _ _
      have hxhi : x ≤ hi := by omega
      have := calculateBaseFeePerGas_add_sub_le fee ht hf hxlo
      have := calculateBaseFeePerGas_add_sub_le fee ht hf hxhi
      exact ⟨x, hxlo, hxhi, by omega⟩

/-- The base fee is strictly increasing on `[lo, hi]` iff the gas span is at most the fee span. -/
theorem calculateBaseFeePerGas_interval_strictMono_iff {limit : Nat} (fee lo hi : Nat) :
    -- Distinct gas uses in `[lo, hi]` produce strictly ordered next base fees,
    (∀ u v, lo ≤ u → u < v → v ≤ hi →
      calculateBaseFeePerGas limit u fee < calculateBaseFeePerGas limit v fee) ↔
    -- exactly when the interval width is at most the endpoint fee span.
    hi - lo ≤ calculateBaseFeePerGas limit hi fee - calculateBaseFeePerGas limit lo fee := by
  constructor
  · intro strict
    rcases Nat.le_total lo hi with hle | hle
    · have := add_le_add_of_steps id (fun n => calculateBaseFeePerGas limit n fee) hle
        (fun n hlon hnhi => by
          have := strict n (n + 1) hlon (by omega) hnhi
          simp only [id]
          omega)
      simp only [id] at this
      omega
    · omega
  · intro span u v hlou huv hvhi
    by_cases hf : fee ≤ limit / ELASTICITY_MULTIPLIER * BASE_FEE_MAX_CHANGE_DENOMINATOR ∨
        limit / ELASTICITY_MULTIPLIER = 0
    · -- The span forces a step of exactly 1 at every unit of gas.
      have := calculateBaseFeePerGas_le_add_sub_of_or fee lo u hf
      have := calculateBaseFeePerGas_le_add_sub_of_or fee u v hf
      have := calculateBaseFeePerGas_le_add_sub_of_or fee v hi hf
      have := calculateBaseFeePerGas_mono limit fee (show lo ≤ hi by omega)
      omega
    · obtain ⟨hf, ht⟩ := not_or.mp hf
      have := calculateBaseFeePerGas_add_sub_le fee (Nat.pos_of_ne_zero ht)
        (Nat.le_of_lt (Nat.not_le.mp hf)) (Nat.le_of_lt huv)
      omega

/-! ## The base fee that a supply of ether can pay -/

/-- A parent whose gas, at its base fee, cost at most `supply` wei limits the next base fee.

The next fee is at most the parent's fee, or the fee after a full parent at `supply / (t + 1)`.

Here `t` is the target of the parent.

The parent must use at most its gas limit. -/
theorem calculateBaseFeePerGas_le_of_mul_le
    {parentGasLimit parentGasUsed parentBaseFeePerGas supply : Nat}
    (used : parentGasUsed ≤ parentGasLimit) (paid : parentBaseFeePerGas * parentGasUsed ≤ supply) :
    calculateBaseFeePerGas parentGasLimit parentGasUsed parentBaseFeePerGas
      ≤ max parentBaseFeePerGas (calculateBaseFeePerGas parentGasLimit parentGasLimit
          (supply / (parentGasLimit / ELASTICITY_MULTIPLIER + 1))) := by
  rcases Nat.lt_or_ge (parentGasLimit / ELASTICITY_MULTIPLIER) parentGasUsed with hgt | hle
  · -- Above the target, the parent paid its fee for more than `t` gas, so the fee is that small.
    have hfee : parentBaseFeePerGas ≤ supply / (parentGasLimit / ELASTICITY_MULTIPLIER + 1) :=
      (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr
        (Nat.le_trans (Nat.mul_le_mul_left _ hgt) paid)
    -- A full parent gives at least as high a fee, and so does a higher fee.
    exact Nat.le_trans (calculateBaseFeePerGas_mono _ _ used)
      (Nat.le_trans (calculateBaseFeePerGas_mono_baseFee _ _ hfee)
        (Nat.le_max_right _ _))
  · -- At or below the target, the fee does not rise.
    exact Nat.le_trans (calculateBaseFeePerGas_le_self _ hle) (Nat.le_max_left _ _)

/-- The next base fee stays below `2^64` when the fee and `supply / (t + 1)` are small.

The fee of the parent is below `2^64`, and `supply / (t + 1)` is below `2^63`.

Here the parent's gas cost at most `supply` wei at its fee, and `t` is its target. -/
theorem calculateBaseFeePerGas_lt_two_pow_64
    {parentGasLimit parentGasUsed parentBaseFeePerGas supply : Nat}
    (used : parentGasUsed ≤ parentGasLimit) (paid : parentBaseFeePerGas * parentGasUsed ≤ supply)
    (fee : parentBaseFeePerGas < 2 ^ 64)
    (small : supply / (parentGasLimit / ELASTICITY_MULTIPLIER + 1) < 2 ^ 63) :
    calculateBaseFeePerGas parentGasLimit parentGasUsed parentBaseFeePerGas < 2 ^ 64 := by
  refine Nat.lt_of_le_of_lt (calculateBaseFeePerGas_le_of_mul_le used paid)
    (Nat.max_lt.mpr ⟨fee, ?_⟩)
  -- After a full parent, the fee rises by at most a quarter of itself, or by 1.
  have rise := calculateBaseFeePerGas_le_of_le_gasLimit
    (supply / (parentGasLimit / ELASTICITY_MULTIPLIER + 1)) (Nat.le_refl parentGasLimit)
  generalize supply / (parentGasLimit / ELASTICITY_MULTIPLIER + 1) = f at rise small
  generalize parentGasLimit / ELASTICITY_MULTIPLIER = t at rise
  have hdiv : f / t ≤ f := Nat.div_le_self f t
  unfold BASE_FEE_MAX_CHANGE_DENOMINATOR at rise
  omega

/-- From a target of 8, the next base fee stays below `2^64` when the fee and the supply are small.

The fee of the parent is below `2^64`, and `supply / (t + 1)` is below `7 * 2^61`.

Here the parent's gas cost at most `supply` wei at its fee, and `t` is its target.

A full parent raises the fee by at most 9/64 of itself, or by 1.

And 73/64 of `7 * 2^61` is below `2^64`. -/
theorem calculateBaseFeePerGas_lt_two_pow_64_of_eight_le_target
    {parentGasLimit parentGasUsed parentBaseFeePerGas supply : Nat}
    -- The parent uses at most its gas limit.
    (used : parentGasUsed ≤ parentGasLimit)
    -- The parent's gas cost at most `supply` wei at its base fee.
    (paid : parentBaseFeePerGas * parentGasUsed ≤ supply)
    -- The parent's own base fee is below `2^64`.
    (fee : parentBaseFeePerGas < 2 ^ 64)
    -- The parent's target is at least 8.
    (target : 8 ≤ parentGasLimit / ELASTICITY_MULTIPLIER)
    -- The supply over the parent's target plus one is below `7 * 2^61`.
    (small : supply / (parentGasLimit / ELASTICITY_MULTIPLIER + 1) < 7 * 2 ^ 61) :
    -- The next base fee stays below `2^64`.
    calculateBaseFeePerGas parentGasLimit parentGasUsed parentBaseFeePerGas < 2 ^ 64 := by
  refine Nat.lt_of_le_of_lt (calculateBaseFeePerGas_le_of_mul_le used paid)
    (Nat.max_lt.mpr ⟨fee, ?_⟩)
  -- After a full parent, the fee rises by at most `(f + f / t) / 8`, or by 1.
  have rise := calculateBaseFeePerGas_le_of_le_gasLimit
    (supply / (parentGasLimit / ELASTICITY_MULTIPLIER + 1)) (Nat.le_refl parentGasLimit)
  generalize supply / (parentGasLimit / ELASTICITY_MULTIPLIER + 1) = f at rise small
  generalize parentGasLimit / ELASTICITY_MULTIPLIER = t at rise target
  -- With `t` at least 8, `f / t` is at most an eighth of `f`.
  have hdiv : f / t * 8 ≤ f :=
    Nat.le_trans (Nat.mul_le_mul_left _ target) (Nat.div_mul_le_self f t)
  unfold BASE_FEE_MAX_CHANGE_DENOMINATOR at rise
  omega

/-- A full parent keeps the next base fee below `2^64` iff the scaled fee fits in `8 * 2^64 - 1`.

For an even gas limit the threshold is `9 * f ≤ 8 * 2^64 - 1`; for an odd limit it adds `f / t`. -/
theorem calculateBaseFeePerGas_full_lt_two_pow_64_iff
    {parentGasLimit parentBaseFeePerGas : Nat}
    -- The parent gas limit is at least 2 so the gas target is positive.
    (limit : 2 ≤ parentGasLimit) :
    -- After a full parent, the next base fee stays below `2^64` iff the exact parity bound holds.
    calculateBaseFeePerGas parentGasLimit parentGasLimit parentBaseFeePerGas < 2 ^ 64 ↔
      (if parentGasLimit % 2 = 0 then
        9 * parentBaseFeePerGas
      else
        9 * parentBaseFeePerGas +
          parentBaseFeePerGas / (parentGasLimit / ELASTICITY_MULTIPLIER)) ≤ 8 * 2 ^ 64 - 1 := by
  have keyOdd : ∀ B Q s : Nat, 9 < B →
      (Q + max ((Q + s) / 8) 1 < B ↔ 9 * Q + s ≤ 8 * B - 1) := by
    intro B Q s hB; omega
  have keyEven : ∀ B Q : Nat, 9 < B →
      (Q + max (Q / 8) 1 < B ↔ 9 * Q ≤ 8 * B - 1) := by
    intro B Q hB; omega
  have ht : 0 < parentGasLimit / ELASTICITY_MULTIPLIER := by
    unfold ELASTICITY_MULTIPLIER; omega
  have hB : 9 < (2 : Nat) ^ 64 := by omega
  by_cases hev : parentGasLimit % 2 = 0
  · have hfull := calculateBaseFeePerGas_two_mul (parentGasLimit := parentGasLimit)
      parentBaseFeePerGas ht
    have h2t : 2 * (parentGasLimit / ELASTICITY_MULTIPLIER) = parentGasLimit := by
      unfold ELASTICITY_MULTIPLIER; omega
    rw [h2t] at hfull
    rw [hfull]
    simp only [hev, ite_true]
    change parentBaseFeePerGas + max (parentBaseFeePerGas / 8) 1 < 2 ^ 64 ↔ _
    exact keyEven (2 ^ 64) parentBaseFeePerGas hB
  · have hodd : parentGasLimit % 2 = 1 := by omega
    have hfull := calculateBaseFeePerGas_odd_full (parentGasLimit := parentGasLimit)
      parentBaseFeePerGas hodd ht
    rw [hfull]
    simp only [hev, ite_false]
    change parentBaseFeePerGas +
      max ((parentBaseFeePerGas + parentBaseFeePerGas / (parentGasLimit / 2)) / 8) 1 < 2 ^ 64 ↔ _
    exact keyOdd (2 ^ 64) parentBaseFeePerGas (parentBaseFeePerGas / (parentGasLimit / 2)) hB

/-- The next base fee stays below `2^64` when `supply / (t + 1)` meets the exact full-block bound.

This holds for every parent gas limit from 2, generalizing the `2^63` and `7 * 2^61` bounds. -/
theorem calculateBaseFeePerGas_lt_two_pow_64_of_exact_bound
    {parentGasLimit parentGasUsed parentBaseFeePerGas supply : Nat}
    -- The parent gas limit is at least 2 so the gas target is positive.
    (limit : 2 ≤ parentGasLimit)
    -- The parent uses at most its gas limit.
    (used : parentGasUsed ≤ parentGasLimit)
    -- The parent's gas cost at most `supply` wei at its base fee.
    (paid : parentBaseFeePerGas * parentGasUsed ≤ supply)
    -- The parent's own base fee is below `2^64`.
    (fee : parentBaseFeePerGas < 2 ^ 64)
    -- The supply quotient `supply / (t + 1)` satisfies the exact full-block 64-bit threshold.
    (bound :
      (if parentGasLimit % 2 = 0 then
        9 * (supply / (parentGasLimit / ELASTICITY_MULTIPLIER + 1))
      else
        9 * (supply / (parentGasLimit / ELASTICITY_MULTIPLIER + 1)) +
          (supply / (parentGasLimit / ELASTICITY_MULTIPLIER + 1)) /
            (parentGasLimit / ELASTICITY_MULTIPLIER)) ≤ 8 * 2 ^ 64 - 1) :
    -- The next base fee stays below `2^64`.
    calculateBaseFeePerGas parentGasLimit parentGasUsed parentBaseFeePerGas < 2 ^ 64 := by
  have hle := calculateBaseFeePerGas_le_of_mul_le used paid
  have hQ : calculateBaseFeePerGas parentGasLimit parentGasLimit
      (supply / (parentGasLimit / ELASTICITY_MULTIPLIER + 1)) < 2 ^ 64 :=
    (calculateBaseFeePerGas_full_lt_two_pow_64_iff limit).mpr bound
  omega

/-- The next base fee stays below `2^256` when twice the fee of the parent is below it.

The parent must use at most its gas limit, so the fee rises by at most itself plus 1. -/
theorem calculateBaseFeePerGas_lt_two_pow_256
    {parentGasLimit parentGasUsed parentBaseFeePerGas : Nat}
    (used : parentGasUsed ≤ parentGasLimit) (fee : 2 * parentBaseFeePerGas < 2 ^ 256) :
    calculateBaseFeePerGas parentGasLimit parentGasUsed parentBaseFeePerGas < 2 ^ 256 := by
  have rise := calculateBaseFeePerGas_le_of_le_gasLimit parentBaseFeePerGas used
  generalize parentGasLimit / ELASTICITY_MULTIPLIER = t at rise
  have hdiv : parentBaseFeePerGas / t ≤ parentBaseFeePerGas := Nat.div_le_self _ t
  unfold BASE_FEE_MAX_CHANGE_DENOMINATOR at rise
  omega

/-! ## Compounding across blocks

A run of blocks is a list of parents, each a pair of its gas limit and gas used.

Each block computes its base fee from the base fee of the block before.
-/

/-- Over a run of parents, each update keeps at least seven eighths of the fee. -/
theorem calculateBaseFeePerGas_foldl_lower_bound (parents : List (Nat × Nat)) (fee : Nat) :
    7 ^ parents.length * fee ≤
      8 ^ parents.length *
        parents.foldl (fun fee parent => calculateBaseFeePerGas parent.1 parent.2 fee) fee := by
  induction parents generalizing fee with
  | nil => simp
  | cons parent rest ih =>
    simp only [List.length_cons, List.foldl_cons, Nat.pow_succ]
    let nextFee := calculateBaseFeePerGas parent.1 parent.2 fee
    have hstep : 7 * fee ≤ 8 * nextFee := by
      have hfall := sub_calculateBaseFeePerGas_le parent.1 parent.2 fee
      unfold BASE_FEE_MAX_CHANGE_DENOMINATOR at hfall
      change fee - nextFee ≤ fee / 8 at hfall
      omega
    calc
      7 ^ rest.length * 7 * fee = 7 ^ rest.length * (7 * fee) := Nat.mul_assoc _ _ _
      _ ≤ 7 ^ rest.length * (8 * nextFee) := Nat.mul_le_mul_left _ hstep
      _ = 8 * (7 ^ rest.length * nextFee) := Nat.mul_left_comm _ _ _
      _ ≤ 8 * (8 ^ rest.length *
          rest.foldl (fun fee parent => calculateBaseFeePerGas parent.1 parent.2 fee) nextFee) :=
        Nat.mul_le_mul_left 8 (ih nextFee)
      _ = _ := by rw [Nat.mul_left_comm, Nat.mul_assoc]

/-- Take parents that each used at most twice their target.

Each update multiplies the fee plus 8 by at most 9/8. -/
theorem calculateBaseFeePerGas_foldl_upper_bound (parents : List (Nat × Nat))
    (h : ∀ parent ∈ parents, parent.2 ≤ 2 * (parent.1 / ELASTICITY_MULTIPLIER)) (fee : Nat) :
    8 ^ parents.length *
        (parents.foldl (fun fee parent => calculateBaseFeePerGas parent.1 parent.2 fee) fee + 8)
      ≤ 9 ^ parents.length * (fee + 8) := by
  induction parents generalizing fee with
  | nil => simp
  | cons parent rest ih =>
    simp only [List.length_cons, List.foldl_cons, Nat.pow_succ]
    let nextFee := calculateBaseFeePerGas parent.1 parent.2 fee
    have hstep : 8 * (nextFee + 8) ≤ 9 * (fee + 8) := by
      have hrise := calculateBaseFeePerGas_le_of_le_two_mul fee (h parent (by simp))
      change nextFee ≤ fee + max (fee / 8) 1 at hrise
      omega
    have hrest : ∀ other ∈ rest, other.2 ≤ 2 * (other.1 / ELASTICITY_MULTIPLIER) :=
      fun other hmem => h other (List.mem_cons_of_mem _ hmem)
    calc
      _ = 8 * (8 ^ rest.length *
          (rest.foldl (fun fee parent => calculateBaseFeePerGas parent.1 parent.2 fee) nextFee
            + 8)) := by rw [Nat.mul_comm (8 ^ rest.length) 8, Nat.mul_assoc]
      _ ≤ 8 * (9 ^ rest.length * (nextFee + 8)) := Nat.mul_le_mul_left 8 (ih hrest nextFee)
      _ = 9 ^ rest.length * (8 * (nextFee + 8)) := Nat.mul_left_comm _ _ _
      _ ≤ 9 ^ rest.length * (9 * (fee + 8)) := Nat.mul_le_mul_left _ hstep
      _ = _ := (Nat.mul_assoc _ _ _).symm

/-- Take `k` parents with one gas limit, each at twice its positive target, and `c > 0`.

They take the fee `8 ^ k * c` to exactly `9 ^ k * c`. -/
theorem calculateBaseFeePerGas_foldl_replicate_two_mul {limit : Nat} (k c : Nat)
    (ht : 0 < limit / ELASTICITY_MULTIPLIER) (hc : 0 < c) :
    (List.replicate k (limit, 2 * (limit / ELASTICITY_MULTIPLIER))).foldl
        (fun fee parent => calculateBaseFeePerGas parent.1 parent.2 fee) (8 ^ k * c)
      = 9 ^ k * c := by
  induction k generalizing c with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.foldl_cons]
    -- The fee is a multiple of 8, and its eighth is at least 1, so the rise is exactly that eighth.
    have hdiv : 8 ^ (k + 1) * c / 8 = 8 ^ k * c := by
      rw [Nat.pow_succ, Nat.mul_right_comm, Nat.mul_div_cancel _ (show 0 < 8 by decide)]
    have hpos : 1 ≤ 8 ^ k * c := Nat.mul_pos (Nat.pow_pos (by decide)) hc
    have hstep : calculateBaseFeePerGas limit (2 * (limit / ELASTICITY_MULTIPLIER))
        (8 ^ (k + 1) * c) = 8 ^ k * (9 * c) := by
      rw [calculateBaseFeePerGas_two_mul _ ht]
      unfold BASE_FEE_MAX_CHANGE_DENOMINATOR
      rw [hdiv, Nat.max_eq_left hpos, Nat.pow_succ]
      have hleft : 8 ^ k * 8 * c = 8 * (8 ^ k * c) := by ac_rfl
      have hright : 8 ^ k * (9 * c) = 9 * (8 ^ k * c) := Nat.mul_left_comm _ _ _
      rw [hleft, hright]
      omega
    rw [hstep, ih (9 * c) (by omega), Nat.pow_succ, Nat.mul_assoc]

end EthLib.Execution.Fees.BaseFee
