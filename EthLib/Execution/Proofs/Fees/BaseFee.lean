module

public import EthLib.Execution.Fees.BaseFee

/-!
# Proofs: `BaseFee`

The theorems bound how far the base fee moves, in one block and over several.

They also show which parents reach those bounds, and how the fee depends on each input.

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
    -- Each scaled distance is at most its fee, and they differ by at most `d`.
    have hscaled := scaled_distance_sub_le hf hd (Nat.zero_lt_of_lt hlt)
    have hmono : fee * (target - used) / target ≤ fee' * (target - used) / target :=
      Nat.div_le_div_right (Nat.mul_le_mul_right _ hf)
    have hle := mul_div_le_of_le (fee := fee) hd
    have hle' := mul_div_le_of_le (fee := fee') hd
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


/-- The exact starting-fee ceiling below which one EIP-1559 step stays below a target fee. -/
def baseFeeThreshold (limit used target : Nat) : Nat :=
  if target = 0 then 0
  else if used = limit / 2 then target
  else if used < limit / 2 then
    1 + (8 * (limit / 2) * (target - 1)) / (8 * (limit / 2) - (limit / 2 - used))
  else
    min (target - 1)
      ((8 * (limit / 2) * target + (8 * (limit / 2) + (used - limit / 2)) - 1) /
        (8 * (limit / 2) + (used - limit / 2)))

private theorem lt_mul_div_succ {a b : Nat} (hb : 0 < b) : a < b * (a / b + 1) := by
  have h1 := (Nat.div_add_mod a b).symm
  have h2 := Nat.mod_lt a hb
  have h3 : b * (a / b + 1) = b * (a / b) + b := Nat.mul_succ b (a / b)
  omega

/-- One step stays below a target fee exactly when the starting fee is below the threshold. -/
theorem calculateBaseFeePerGas_lt_iff
    -- Let `limit` be a parent gas limit of at least 2, so the gas target is positive.
    {limit used fee target : Nat} (limitGe : 2 ≤ limit) :
    -- The next base fee is below `target`.
    calculateBaseFeePerGas limit used fee < target ↔
      -- The starting base fee is below the inverse threshold.
      fee < baseFeeThreshold limit used target := by
  have ht : 0 < limit / 2 := by omega
  by_cases htarget : target = 0
  · subst htarget
    simp [baseFeeThreshold]
  obtain ⟨m, rfl⟩ : ∃ m, target = m + 1 := ⟨target - 1, by omega⟩
  by_cases heq : used = limit / 2
  · rw [calculateBaseFeePerGas_of_eq _ heq]
    simp [baseFeeThreshold, heq]
  by_cases hlt : used < limit / 2
  · rw [calculateBaseFeePerGas_of_lt _ hlt]
    have hconst : ELASTICITY_MULTIPLIER = 2 := rfl
    have hden : BASE_FEE_MAX_CHANGE_DENOMINATOR = 8 := rfl
    rw [hconst, hden, Nat.div_div_eq_div_mul, Nat.mul_comm (limit / 2) 8]
    simp only [baseFeeThreshold, Nat.add_one_ne_zero, ↓reduceIte, heq, hlt, Nat.add_sub_cancel]
    generalize limit / 2 = t at ht heq hlt ⊢
    generalize hqdef : fee * (t - used) / (8 * t) = q
    generalize hcdef : 8 * t * m / (8 * t - (t - used)) = c
    have hDpos : 0 < 8 * t := by omega
    have hepos : 0 < 8 * t - (t - used) := by omega
    have hq_le : 8 * t * q ≤ fee * (t - used) := by rw [← hqdef]; exact Nat.mul_div_le _ _
    have hq_lt : fee * (t - used) < 8 * t * (q + 1) := by
      have h := lt_mul_div_succ (a := fee * (t - used)) hDpos
      rwa [hqdef] at h
    have hc_le : (8 * t - (t - used)) * c ≤ 8 * t * m := by rw [← hcdef]; exact Nat.mul_div_le _ _
    have hc_lt : 8 * t * m < (8 * t - (t - used)) * (c + 1) := by
      have h := lt_mul_div_succ (a := 8 * t * m) hepos
      rwa [hcdef] at h
    have hq_le_f : q ≤ fee := by
      rw [← hqdef]
      apply Nat.div_le_of_le_mul
      calc fee * (t - used) ≤ fee * (8 * t) := Nat.mul_le_mul_left fee (by omega)
        _ = 8 * t * fee := Nat.mul_comm _ _
    have hsum : fee * (8 * t - (t - used)) + fee * (t - used) = fee * (8 * t) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : t - used ≤ 8 * t)]
    constructor
    · intro h
      apply Classical.byContradiction; intro hnot
      have hcon : c + 1 ≤ fee := by omega
      have h1 : (c + 1) * (8 * t - (t - used)) ≤ fee * (8 * t - (t - used)) :=
        Nat.mul_le_mul_right _ hcon
      have h2 : fee * (8 * t) ≤ (m + q) * (8 * t) :=
        Nat.mul_le_mul_right (8 * t) (by omega)
      have h3 : (m + q) * (8 * t) = m * (8 * t) + q * (8 * t) := Nat.add_mul _ _ _
      have h4 : (c + 1) * (8 * t - (t - used)) = (8 * t - (t - used)) * (c + 1) := Nat.mul_comm _ _
      have h5 : m * (8 * t) = 8 * t * m := Nat.mul_comm _ _
      have h6 : q * (8 * t) = 8 * t * q := Nat.mul_comm _ _
      omega
    · intro h
      apply Classical.byContradiction; intro hnot
      have hcon : m + 1 ≤ fee - q := by omega
      have h1 : fee * (8 * t - (t - used)) ≤ c * (8 * t - (t - used)) :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 : (m + 1 + q) * (8 * t) ≤ fee * (8 * t) :=
        Nat.mul_le_mul_right (8 * t) (by omega)
      have h3 : (m + 1 + q) * (8 * t) = m * (8 * t) + 8 * t + q * (8 * t) := by
        rw [Nat.add_mul, Nat.add_mul]; simp [Nat.add_assoc]
      have h4 : c * (8 * t - (t - used)) = (8 * t - (t - used)) * c := Nat.mul_comm _ _
      have h5 : m * (8 * t) = 8 * t * m := Nat.mul_comm _ _
      have h6 : 8 * t * (q + 1) = 8 * t * q + 8 * t := Nat.mul_succ _ _
      have h7 : 8 * t * q = q * (8 * t) := Nat.mul_comm _ _
      omega
  · have hgt : limit / 2 < used := by omega
    rw [calculateBaseFeePerGas_of_gt _ hgt]
    have hconst : ELASTICITY_MULTIPLIER = 2 := rfl
    have hden : BASE_FEE_MAX_CHANGE_DENOMINATOR = 8 := rfl
    rw [hconst, hden, Nat.div_div_eq_div_mul, Nat.mul_comm (limit / 2) 8]
    simp only [baseFeeThreshold, Nat.add_one_ne_zero, ↓reduceIte, heq, hlt, Nat.add_sub_cancel]
    generalize limit / 2 = t at ht heq hlt hgt ⊢
    generalize hqdef : fee * (used - t) / (8 * t) = q
    generalize hsdef : 8 * t + (used - t) = s
    generalize hkdef : (8 * t * (m + 1) + s - 1) / s = k
    have hDpos : 0 < 8 * t := by omega
    have hspos : 0 < s := by omega
    have hq_le : 8 * t * q ≤ fee * (used - t) := by rw [← hqdef]; exact Nat.mul_div_le _ _
    have hq_lt : fee * (used - t) < 8 * t * (q + 1) := by
      have h := lt_mul_div_succ (a := fee * (used - t)) hDpos
      rwa [hqdef] at h
    have hsum : fee * s = fee * (8 * t) + fee * (used - t) := by rw [← hsdef, Nat.mul_add]
    have hk_iff : fee < k ↔ fee * s < 8 * t * (m + 1) := by
      have hk_le : s * k ≤ 8 * t * (m + 1) + s - 1 := by rw [← hkdef]; exact Nat.mul_div_le _ _
      have hk_lt : 8 * t * (m + 1) + s - 1 < s * (k + 1) := by
        have h := lt_mul_div_succ (a := 8 * t * (m + 1) + s - 1) hspos
        rwa [hkdef] at h
      constructor
      · intro h
        have h1 : (fee + 1) * s ≤ k * s := Nat.mul_le_mul_right s h
        have h2 : k * s = s * k := Nat.mul_comm _ _
        have h3 : (fee + 1) * s = fee * s + s := by rw [Nat.add_mul]; simp
        omega
      · intro h
        apply Classical.byContradiction; intro hnot
        have h1 : (k + 1) * s ≤ (fee + 1) * s := Nat.mul_le_mul_right s (by omega)
        have h2 : s * (k + 1) = (k + 1) * s := Nat.mul_comm _ _
        have h3 : (fee + 1) * s = fee * s + s := by rw [Nat.add_mul]; simp
        omega
    constructor
    · intro h
      have hfk : fee < k := by
        rw [hk_iff]
        have h3 : (fee + q + 1) * (8 * t) ≤ (m + 1) * (8 * t) :=
          Nat.mul_le_mul_right (8 * t) (by omega)
        have h4 : (fee + q + 1) * (8 * t) = fee * (8 * t) + 8 * t * q + 8 * t := by
          rw [Nat.add_mul, Nat.add_mul, Nat.mul_comm q (8 * t)]
          simp [Nat.add_assoc]
        have h5 : (m + 1) * (8 * t) = 8 * t * (m + 1) := Nat.mul_comm _ _
        have h6 : 8 * t * (q + 1) = 8 * t * q + 8 * t := Nat.mul_succ _ _
        omega
      omega
    · intro h
      have hfk : fee < k := by omega
      rw [hk_iff] at hfk
      have hfq : fee + q < m + 1 := by
        apply Classical.byContradiction; intro hnot
        have h1 : 8 * t * (m + 1) ≤ 8 * t * (fee + q) := Nat.mul_le_mul_left (8 * t) (by omega)
        have h2 : 8 * t * (fee + q) = fee * (8 * t) + 8 * t * q := by
          rw [Nat.mul_add, Nat.mul_comm (8 * t) fee]
        omega
      omega

/-- One constrained block step: a gas limit, a range of gas usages and a post-step fee window. -/
structure FeeStep where
  /-- The parent gas limit of the step. -/
  limit : Nat
  /-- The least gas used in the step. -/
  minUsed : Nat
  /-- The greatest gas used in the step. -/
  maxUsed : Nat
  /-- The inclusive lower bound on the base fee after the step. -/
  minFee : Nat
  /-- The exclusive upper bound on the base fee after the step. -/
  maxFee : Nat

/-- A starting fee stays inside every step and terminal window for all admissible gas usages. -/
def baseFeeWithinSteps (steps : List FeeStep) (minFinal maxFinal fee : Nat) : Prop :=
  steps.foldr
    (fun step rest cur =>
      ∀ used, step.minUsed ≤ used → used ≤ step.maxUsed →
        step.minFee ≤ calculateBaseFeePerGas step.limit used cur ∧
          calculateBaseFeePerGas step.limit used cur < step.maxFee ∧
          rest (calculateBaseFeePerGas step.limit used cur))
    (fun cur => minFinal ≤ cur ∧ cur < maxFinal)
    fee

/-- Backward propagation of the exact half-open starting-fee interval across constrained steps. -/
def baseFeeBackwardInterval (steps : List FeeStep) (minFinal maxFinal : Nat) : Nat × Nat :=
  steps.foldr
    (fun step acc =>
      (baseFeeThreshold step.limit step.minUsed (max step.minFee acc.1),
       baseFeeThreshold step.limit step.maxUsed (min step.maxFee acc.2)))
    (minFinal, maxFinal)

/-- A starting fee meets every window across all gas usages iff it lies in the backward interval. -/
theorem baseFeeWithinSteps_iff
    -- Let `steps` be the constrained steps in order.
    (steps : List FeeStep)
    -- Let `[minFinal, maxFinal)` be the terminal base-fee window and `fee` the starting base fee.
    (minFinal maxFinal fee : Nat)
    -- Every step has a positive gas target and a nonempty gas-usage range within its limit.
    (valid : ∀ step ∈ steps, 2 ≤ step.limit ∧ step.minUsed ≤ step.maxUsed ∧
      step.maxUsed ≤ step.limit) :
    -- The starting fee satisfies every step and terminal window for every admissible usage path.
    baseFeeWithinSteps steps minFinal maxFinal fee ↔
      -- The starting fee lies in the backward-propagated half-open interval.
      (baseFeeBackwardInterval steps minFinal maxFinal).1 ≤ fee ∧
        fee < (baseFeeBackwardInterval steps minFinal maxFinal).2 := by
  induction steps generalizing fee with
  | nil => simp [baseFeeWithinSteps, baseFeeBackwardInterval]
  | cons step rest ih =>
    have hstep := valid step (by simp)
    have hrest : ∀ other ∈ rest, 2 ≤ other.limit ∧ other.minUsed ≤ other.maxUsed ∧
        other.maxUsed ≤ other.limit := fun other mem => valid other (by simp [mem])
    have ih' : ∀ next, baseFeeWithinSteps rest minFinal maxFinal next ↔
        (baseFeeBackwardInterval rest minFinal maxFinal).1 ≤ next ∧
          next < (baseFeeBackwardInterval rest minFinal maxFinal).2 := fun next => ih next hrest
    have hinv : ∀ used target, calculateBaseFeePerGas step.limit used fee < target ↔
        fee < baseFeeThreshold step.limit used target :=
      fun used target => calculateBaseFeePerGas_lt_iff hstep.1
    change (∀ used, step.minUsed ≤ used → used ≤ step.maxUsed →
        step.minFee ≤ calculateBaseFeePerGas step.limit used fee ∧
          calculateBaseFeePerGas step.limit used fee < step.maxFee ∧
          baseFeeWithinSteps rest minFinal maxFinal (calculateBaseFeePerGas step.limit used fee)) ↔
      baseFeeThreshold step.limit step.minUsed
          (max step.minFee (baseFeeBackwardInterval rest minFinal maxFinal).1) ≤ fee ∧
        fee < baseFeeThreshold step.limit step.maxUsed
          (min step.maxFee (baseFeeBackwardInterval rest minFinal maxFinal).2)
    constructor
    · intro h
      obtain ⟨_, _, hlo⟩ := h step.minUsed (Nat.le_refl _) hstep.2.1
      obtain ⟨_, _, hhi⟩ := h step.maxUsed hstep.2.1 (Nat.le_refl _)
      have hlo1 := (h step.minUsed (Nat.le_refl _) hstep.2.1).1
      have hhi2 := (h step.maxUsed hstep.2.1 (Nat.le_refl _)).2.1
      rw [ih'] at hlo hhi
      constructor
      · apply Classical.byContradiction; intro hnot
        have hlt := (hinv step.minUsed
          (max step.minFee (baseFeeBackwardInterval rest minFinal maxFinal).1)).mpr (by omega)
        omega
      · exact (hinv step.maxUsed _).mp (by omega)
    · rintro ⟨hlo, hhi⟩ used hmin hmax
      have hlow : max step.minFee (baseFeeBackwardInterval rest minFinal maxFinal).1 ≤
          calculateBaseFeePerGas step.limit step.minUsed fee := by
        apply Classical.byContradiction; intro hnot
        have hlt := (hinv step.minUsed
          (max step.minFee (baseFeeBackwardInterval rest minFinal maxFinal).1)).mp (by omega)
        omega
      have hhigh : calculateBaseFeePerGas step.limit step.maxUsed fee <
          min step.maxFee (baseFeeBackwardInterval rest minFinal maxFinal).2 :=
        (hinv step.maxUsed _).mpr hhi
      have h1 := calculateBaseFeePerGas_mono step.limit fee hmin
      have h2 := calculateBaseFeePerGas_mono step.limit fee hmax
      refine ⟨by omega, by omega, ?_⟩
      rw [ih']
      omega

end EthLib.Execution.Fees.BaseFee
