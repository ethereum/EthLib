module

public import EthLib.Execution.Fees.GasLimit
public import EthLib.Base.Proofs.Fork
public import EthLib.Base.Proofs.GasLimit

/-!
# Proofs: the gas limit rule

The theorems bound how far the rule lets blocks move the gas limit.

The highest limit after a parent's limit is the greatest that the rule accepts.

They also show that a gas limit toward a target follows the rule.

They give the parent limits after which the rule accepts some gas limit.

Under the plain rule, steps toward a target reach it in as few blocks as any chain can.
-/

@[expose] public section

namespace EthLib.Execution.Fees.GasLimit

/-- The rule, in plain inequalities.

It holds exactly when the gas limit is within a 1024th of the parent's, and at least 5000. -/
theorem checkGasLimit_iff (gasLimit parentGasLimit : Nat) :
    checkGasLimit gasLimit parentGasLimit = true ↔
      gasLimit < parentGasLimit + parentGasLimit / 1024 ∧
        parentGasLimit - parentGasLimit / 1024 < gasLimit ∧ 5000 ≤ gasLimit := by
  unfold checkGasLimit LIMIT_ADJUSTMENT_FACTOR LIMIT_MINIMUM
  simp only [Bool.and_eq_true, and_assoc]
  exact ⟨fun ⟨a, b, c⟩ => ⟨of_decide_eq_true a, of_decide_eq_true b, of_decide_eq_true c⟩,
    fun ⟨a, b, c⟩ => ⟨decide_eq_true a, decide_eq_true b, decide_eq_true c⟩⟩

/-- The rule accepts some gas limit exactly when the parent's is at least 4997. -/
theorem exists_checkGasLimit_iff (parentGasLimit : Nat) :
    (∃ gasLimit, checkGasLimit gasLimit parentGasLimit = true) ↔ 4997 ≤ parentGasLimit := by
  constructor
  · rintro ⟨gasLimit, hCheck⟩
    have hBounds := (checkGasLimit_iff gasLimit parentGasLimit).mp hCheck
    -- Below 4997 the upper bound `p + p / 1024` is at most 5000, so the minimum is out of reach.
    omega
  · intro hParent
    -- Use the parent's limit if it reaches the minimum, and the minimum otherwise.
    exact ⟨max 5000 parentGasLimit, (checkGasLimit_iff _ _).mpr (by omega)⟩

/-- The rule rejects every gas limit when the parent's is below 4997. -/
theorem checkGasLimit_eq_false_of_lt {gasLimit parentGasLimit : Nat}
    (hParent : parentGasLimit < 4997) : checkGasLimit gasLimit parentGasLimit = false :=
  Bool.eq_false_iff.mpr fun hCheck =>
    absurd ((exists_checkGasLimit_iff parentGasLimit).mp ⟨gasLimit, hCheck⟩) (by omega)

/-- After a parent's limit of at least 5000, the rule accepts the highest limit. -/
theorem checkGasLimit_of_maxGasLimitAfter {parent high : UInt64}
    (hParent : LIMIT_MINIMUM ≤ parent.toNat) (hMax : Base.maxGasLimitAfter parent = .ok high) :
    checkGasLimit high.toNat parent.toNat = true := by
  rw [checkGasLimit_iff, Base.toNat_of_maxGasLimitAfter hMax]
  unfold LIMIT_MINIMUM at hParent
  -- A parent's limit of at least 5000 has a positive 1024th.
  --
  -- So the highest limit is exactly one below the strict upper bound of the rule.
  have : 0 < parent.toNat / 1024 := by omega
  omega

/-- Every limit that the rule accepts is at most the highest limit after the parent's. -/
theorem le_of_maxGasLimitAfter_of_checkGasLimit {parent high : UInt64} {candidate : Nat}
    (hMax : Base.maxGasLimitAfter parent = .ok high)
    (h : checkGasLimit candidate parent.toNat = true) : candidate ≤ high.toNat := by
  have := Base.toNat_of_maxGasLimitAfter hMax
  have := ((checkGasLimit_iff _ _).mp h).1
  omega

/-- One block multiplies the gas limit by less than `1025 / 1024`. -/
theorem mul_lt_of_checkGasLimit {gasLimit parentGasLimit : Nat}
    (h : checkGasLimit gasLimit parentGasLimit = true) :
    1024 * gasLimit < 1025 * parentGasLimit := by
  have hUp := ((checkGasLimit_iff _ _).mp h).1
  omega

/-- One block multiplies the gas limit by more than `1023 / 1024`. -/
theorem lt_mul_of_checkGasLimit {gasLimit parentGasLimit : Nat}
    (h : checkGasLimit gasLimit parentGasLimit = true) :
    1023 * parentGasLimit < 1024 * gasLimit := by
  have hDown := ((checkGasLimit_iff _ _).mp h).2.1
  have hDiv := Nat.div_mul_le_self parentGasLimit 1024
  omega

/-- One more step below `1025 / 1024` keeps `(1025 / 1024)^(k + 1)` times `c` strictly above.

Before the step, `a` is at most `(1025 / 1024)^k` times `c`. -/
theorem pow_succ_mul_lt_of_mul_lt {a b c k : Nat} (hLe : 1024 ^ k * a ≤ 1025 ^ k * c)
    (hStep : 1024 * b < 1025 * a) : 1024 ^ (k + 1) * b < 1025 ^ (k + 1) * c :=
  -- Scale the step by `1024^k`, then the bound on `a` by 1025.
  calc 1024 ^ (k + 1) * b
      = 1024 ^ k * (1024 * b) := by rw [Nat.pow_succ, Nat.mul_assoc]
    _ < 1024 ^ k * (1025 * a) := Nat.mul_lt_mul_of_pos_left hStep (Nat.pow_pos (by decide))
    _ = 1025 * (1024 ^ k * a) := by rw [Nat.mul_left_comm]
    _ ≤ 1025 * (1025 ^ k * c) := Nat.mul_le_mul_left _ hLe
    _ = 1025 ^ (k + 1) * c := by rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm 1025]

/-- After `k` steps that each multiply by less than `1025 / 1024`, `x` grows by that power at most.
-/
theorem pow_mul_le_of_mul_lt (x : Nat → Nat) :
    ∀ k : Nat, (∀ i < k, 1024 * x (i + 1) < 1025 * x i) → 1024 ^ k * x k ≤ 1025 ^ k * x 0
  | 0, _ => by simp
  | k + 1, h => Nat.le_of_lt <| pow_succ_mul_lt_of_mul_lt
      (pow_mul_le_of_mul_lt x k fun i hi => h i (by omega)) (h k (by omega))

/-- After `k` blocks that each follow the rule, the gas limit grows by `(1025 / 1024)^k` at most. -/
theorem pow_mul_le_of_checkGasLimit (limit : Nat → Nat) :
    ∀ k : Nat, (∀ i < k, checkGasLimit (limit (i + 1)) (limit i) = true) →
      1024 ^ k * limit k ≤ 1025 ^ k * limit 0 :=
  fun k h => pow_mul_le_of_mul_lt limit k fun i hi => mul_lt_of_checkGasLimit (h i hi)

/-- One more step above `1023 / 1024` keeps `b` strictly above `(1023 / 1024)^(k + 1)` times `c`.

Before the step, `a` is at least `(1023 / 1024)^k` times `c`. -/
theorem lt_pow_succ_mul_of_lt_mul {a b c k : Nat} (hLe : 1023 ^ k * c ≤ 1024 ^ k * a)
    (hStep : 1023 * a < 1024 * b) : 1023 ^ (k + 1) * c < 1024 ^ (k + 1) * b :=
  -- Scale the bound on `a` by 1023, then the step by `1024^k`.
  calc 1023 ^ (k + 1) * c
      = 1023 * (1023 ^ k * c) := by rw [Nat.pow_succ, Nat.mul_comm _ 1023, Nat.mul_assoc]
    _ ≤ 1023 * (1024 ^ k * a) := Nat.mul_le_mul_left _ hLe
    _ = 1024 ^ k * (1023 * a) := by rw [Nat.mul_left_comm]
    _ < 1024 ^ k * (1024 * b) := Nat.mul_lt_mul_of_pos_left hStep (Nat.pow_pos (by decide))
    _ = 1024 ^ (k + 1) * b := by rw [Nat.pow_succ, Nat.mul_assoc]

/-- After `k` steps each above `1023 / 1024`, `x` is at least that power times its start. -/
theorem le_pow_mul_of_lt_mul (x : Nat → Nat) :
    ∀ k : Nat, (∀ i < k, 1023 * x i < 1024 * x (i + 1)) → 1023 ^ k * x 0 ≤ 1024 ^ k * x k
  | 0, _ => by simp
  | k + 1, h => Nat.le_of_lt <| lt_pow_succ_mul_of_lt_mul
      (le_pow_mul_of_lt_mul x k fun i hi => h i (by omega)) (h k (by omega))

/-- After `k` blocks under the rule, the gas limit is at least `(1023 / 1024)^k` of the first. -/
theorem le_pow_mul_of_checkGasLimit (limit : Nat → Nat) :
    ∀ k : Nat, (∀ i < k, checkGasLimit (limit (i + 1)) (limit i) = true) →
      1023 ^ k * limit 0 ≤ 1024 ^ k * limit k :=
  fun k h => le_pow_mul_of_lt_mul limit k fun i hi => lt_mul_of_checkGasLimit (h i hi)

/-! ## The first London block

The first London block may double a parent's gas limit of at least 2500.

It admits a gas limit from a parent's limit of 2499, and the doubled one from 2500.

No block after a London parent may double a positive gas limit.
-/

open EthLib.Base

variable {parentFork fork : Fork}

/-- At the first London block, the rule reads twice the parent's gas limit. -/
theorem parentGasLimitForCheck_of_first_london (hParent : parentFork < .london)
    (hFork : .london ≤ fork) (parentGasLimit : Nat) :
    parentGasLimitForCheck parentFork fork parentGasLimit = 2 * parentGasLimit := by
  simp [parentGasLimitForCheck, hParent, hFork, BaseFee.ELASTICITY_MULTIPLIER, Nat.mul_comm]

/-- At any other block, the rule reads the parent's gas limit. -/
theorem parentGasLimitForCheck_of_not_first_london
    (h : ¬(parentFork < .london ∧ .london ≤ fork)) (parentGasLimit : Nat) :
    parentGasLimitForCheck parentFork fork parentGasLimit = parentGasLimit := by
  simp only [parentGasLimitForCheck, h, ↓reduceIte]

/-- The first London block admits a gas limit exactly when the parent's is at least 2499. -/
theorem exists_checkGasLimitAcross_iff_of_first_london (hParent : parentFork < .london)
    (hFork : .london ≤ fork) (parentGasLimit : Nat) :
    (∃ gasLimit, checkGasLimitAcross parentFork fork gasLimit parentGasLimit = true) ↔
      2499 ≤ parentGasLimit := by
  simp only [checkGasLimitAcross, parentGasLimitForCheck_of_first_london hParent hFork,
    exists_checkGasLimit_iff]
  omega

/-- Any other block admits a gas limit exactly when the parent's is at least 4997. -/
theorem exists_checkGasLimitAcross_iff_of_not_first_london
    (h : ¬(parentFork < .london ∧ .london ≤ fork)) (parentGasLimit : Nat) :
    (∃ gasLimit, checkGasLimitAcross parentFork fork gasLimit parentGasLimit = true) ↔
      4997 ≤ parentGasLimit := by
  simpa only [checkGasLimitAcross, parentGasLimitForCheck_of_not_first_london h] using
    exists_checkGasLimit_iff parentGasLimit

/-- Once the parent is at London or later, the rule is the plain rule. -/
theorem checkGasLimitAcross_of_london_le (h : .london ≤ parentFork)
    (gasLimit parentGasLimit : Nat) :
    checkGasLimitAcross parentFork fork gasLimit parentGasLimit =
      checkGasLimit gasLimit parentGasLimit := by
  rw [checkGasLimitAcross, parentGasLimitForCheck_of_not_first_london]
  exact fun ⟨hlt, _⟩ => absurd h (Nat.not_le_of_lt hlt)

/-- The first London block may double the gas limit of a parent of at least 2500. -/
theorem checkGasLimitAcross_double (hParent : parentFork < .london) (hFork : .london ≤ fork)
    {parentGasLimit : Nat} (h : 2500 ≤ parentGasLimit) :
    checkGasLimitAcross parentFork fork (2 * parentGasLimit) parentGasLimit = true := by
  rw [checkGasLimitAcross, parentGasLimitForCheck_of_first_london hParent hFork,
    checkGasLimit_iff]
  -- A 1024th of twice the limit is at least 4, so the doubled limit is strictly inside.
  have : 4 ≤ 2 * parentGasLimit / 1024 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  omega

/-- No block after a London parent may double a positive gas limit. -/
theorem checkGasLimitAcross_double_of_london_le (h : .london ≤ parentFork)
    {parentGasLimit : Nat} (hPos : 0 < parentGasLimit) :
    checkGasLimitAcross parentFork fork (2 * parentGasLimit) parentGasLimit = false := by
  rw [checkGasLimitAcross_of_london_le h]
  -- A 1024th of the limit is below the limit, so twice the limit is too far above it.
  have : parentGasLimit / 1024 < parentGasLimit := Nat.div_lt_self hPos (by decide)
  cases hc : checkGasLimit (2 * parentGasLimit) parentGasLimit
  · rfl
  · have := ((checkGasLimit_iff _ _).mp hc).1
    omega

/-- The gas limit that the rule reads is at most the one it reads at a London block. -/
theorem parentGasLimitForCheck_le_london (parentFork fork : Fork) (parentGasLimit : Nat) :
    parentGasLimitForCheck parentFork fork parentGasLimit ≤
      parentGasLimitForCheck parentFork .london parentGasLimit := by
  -- At a London block the rule doubles a parent before London, and at any block it doubles at most.
  unfold parentGasLimitForCheck
  by_cases hParent : parentFork < .london <;> by_cases hFork : Fork.london ≤ fork <;>
    simp [hParent, hFork, BaseFee.ELASTICITY_MULTIPLIER]
  omega

/-- Read at a London block, a parent's gas limit is the one a block at its fork or later reads.

It is doubled when that block is before London. -/
theorem parentGasLimitForCheck_london_eq (hFork : parentFork ≤ fork) (parentGasLimit : Nat) :
    parentGasLimitForCheck parentFork .london parentGasLimit =
      (if fork < .london then 2 else 1) *
        parentGasLimitForCheck parentFork fork parentGasLimit := by
  -- Before London both forks are before it, and from London the two readings agree.
  unfold parentGasLimitForCheck
  by_cases hBefore : fork < .london
  · have hParent : parentFork < .london := Nat.lt_of_le_of_lt hFork hBefore
    have hNot : ¬ Fork.london ≤ fork := Nat.not_le_of_lt hBefore
    simp [hBefore, hParent, hNot, BaseFee.ELASTICITY_MULTIPLIER, Nat.mul_comm]
  · have hAfter : Fork.london ≤ fork := Nat.le_of_not_lt hBefore
    simp [hBefore, hAfter]

/-- One block multiplies the gas limit read at a London block by less than `1025 / 1024`.

The fork of the parent is at most that of the block. -/
theorem mul_lt_london_of_checkGasLimitAcross {gasLimit parentGasLimit : Nat}
    (hFork : parentFork ≤ fork)
    (h : checkGasLimitAcross parentFork fork gasLimit parentGasLimit = true) :
    1024 * parentGasLimitForCheck fork .london gasLimit <
      1025 * parentGasLimitForCheck parentFork .london parentGasLimit := by
  have step := mul_lt_of_checkGasLimit h
  by_cases hBefore : fork < .london
  · -- Before London both gas limits double, and the rule reads the parent's own.
    have hParent : parentFork < .london := Nat.lt_of_le_of_lt hFork hBefore
    have hNot : ¬ Fork.london ≤ fork := Nat.not_le_of_lt hBefore
    have hLondon : Fork.london ≤ Fork.london := by decide
    simp only [parentGasLimitForCheck, hBefore, hParent, hNot, hLondon, and_false, and_self,
      ↓reduceIte, BaseFee.ELASTICITY_MULTIPLIER] at step ⊢
    omega
  · -- From London the block's gas limit is read as it is, and the parent's at most as at London.
    have hBlock : parentGasLimitForCheck fork .london gasLimit = gasLimit := by
      simp [parentGasLimitForCheck, hBefore]
    have hParent := parentGasLimitForCheck_le_london parentFork fork parentGasLimit
    rw [hBlock]
    omega

/-- One block multiplies the gas limit read at a London block by more than `1023 / 1024`.

The fork of the parent is at most that of the block. -/
theorem lt_mul_london_of_checkGasLimitAcross {gasLimit parentGasLimit : Nat}
    (hFork : parentFork ≤ fork)
    (h : checkGasLimitAcross parentFork fork gasLimit parentGasLimit = true) :
    1023 * parentGasLimitForCheck parentFork .london parentGasLimit <
      1024 * parentGasLimitForCheck fork .london gasLimit := by
  have step := lt_mul_of_checkGasLimit h
  -- Both sides of the check scale by the same factor, even at the first London block.
  rw [parentGasLimitForCheck_london_eq hFork, parentGasLimitForCheck_london_eq (Nat.le_refl _),
    parentGasLimitForCheck_of_not_first_london
      (fun both => absurd both.2 (Nat.not_le_of_lt both.1)),
    Nat.mul_left_comm 1023, Nat.mul_left_comm 1024]
  exact Nat.mul_lt_mul_of_pos_left step (by split <;> decide)

/-! ## The gas limit toward a target -/

/-- From a parent's limit of at least 4997, one step toward a target of 5000 or more passes. -/
private theorem checkGasLimit_gasLimitToward_of_le {parentGasLimit target : Nat}
    (hParent : 4997 ≤ parentGasLimit) (hTarget : 5000 ≤ target) :
    checkGasLimit (Base.gasLimitToward parentGasLimit target) parentGasLimit = true := by
  rw [checkGasLimit_iff]
  -- A parent of at least 4997 has a 1024th of at least 4, so one step stays strictly inside.
  have : 4 ≤ parentGasLimit / 1024 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  rcases Nat.le_total parentGasLimit target with rising | falling
  · rw [Base.gasLimitToward_eq_min_of_le rising]
    omega
  · rw [Base.gasLimitToward_eq_max_of_ge falling]
    omega

/-- The gas limit toward a target of at least 5000 follows the rule, after a parent of 5000 or more.
-/
theorem checkGasLimit_gasLimitToward {parentGasLimit target : Nat}
    (hParent : LIMIT_MINIMUM ≤ parentGasLimit) (hTarget : LIMIT_MINIMUM ≤ target) :
    checkGasLimit (Base.gasLimitToward parentGasLimit target) parentGasLimit = true := by
  unfold LIMIT_MINIMUM at hParent hTarget
  exact checkGasLimit_gasLimitToward_of_le (by omega) hTarget

/-- A target that the rule allows after the parent is the gas limit toward it. -/
theorem gasLimitToward_of_checkGasLimit {parentGasLimit target : Nat}
    (h : checkGasLimit target parentGasLimit = true) :
    Base.gasLimitToward parentGasLimit target = target := by
  have := (checkGasLimit_iff _ _).mp h
  exact Base.gasLimitToward_of_le_of_le (by omega) (by omega)

/-! ## The fewest blocks to a target

The plain rule is the one of every block but the first London block, which doubles the parent's.

Under it, each step toward a target moves as far as one block allows.

So such steps reach the target in as few blocks as any chain that the rule accepts.
-/

/-- A gas limit that the rule accepts is at most the parent's limit plus one step. -/
private theorem le_add_step_of_checkGasLimit {gasLimit parentGasLimit : Nat}
    (accepted : checkGasLimit gasLimit parentGasLimit = true) :
    gasLimit ≤ parentGasLimit + (parentGasLimit / 1024 - 1) := by
  have := (checkGasLimit_iff _ _).mp accepted
  omega

/-- A gas limit that the rule accepts is at least the parent's limit minus one step. -/
private theorem sub_step_le_of_checkGasLimit {gasLimit parentGasLimit : Nat}
    (accepted : checkGasLimit gasLimit parentGasLimit = true) :
    parentGasLimit - (parentGasLimit / 1024 - 1) ≤ gasLimit := by
  have := (checkGasLimit_iff _ _).mp accepted
  omega

/-- The highest limit after one block grows with the parent's limit. -/
private theorem add_step_mono {lowParent highParent : Nat} (ordered : lowParent ≤ highParent) :
    lowParent + (lowParent / 1024 - 1) ≤ highParent + (highParent / 1024 - 1) := by
  omega

/-- The lowest limit after one block grows with the parent's limit. -/
private theorem sub_step_mono {lowParent highParent : Nat} (ordered : lowParent ≤ highParent) :
    lowParent - (lowParent / 1024 - 1) ≤ highParent - (highParent / 1024 - 1) := by
  omega

/-- After `k` blocks under the rule, the gas limit is at most `k` highest steps from the first. -/
private theorem le_repeat_add_step (limit : Nat → Nat) :
    ∀ k, (∀ i < k, checkGasLimit (limit (i + 1)) (limit i) = true) →
      limit k ≤ Nat.repeat (fun parent => parent + (parent / 1024 - 1)) k (limit 0)
  | 0, _ => Nat.le_refl _
  | k + 1, chain =>
    Nat.le_trans (le_add_step_of_checkGasLimit (chain k (by omega)))
      (add_step_mono (le_repeat_add_step limit k fun i below => chain i (by omega)))

/-- After `k` blocks under the rule, the gas limit is at least `k` lowest steps from the first. -/
private theorem repeat_sub_step_le (limit : Nat → Nat) :
    ∀ k, (∀ i < k, checkGasLimit (limit (i + 1)) (limit i) = true) →
      Nat.repeat (fun parent => parent - (parent / 1024 - 1)) k (limit 0) ≤ limit k
  | 0, _ => Nat.le_refl _
  | k + 1, chain =>
    Nat.le_trans (sub_step_mono (repeat_sub_step_le limit k fun i below => chain i (by omega)))
      (sub_step_le_of_checkGasLimit (chain k (by omega)))

/-- Up to a target, `k` steps toward it are `k` highest steps, capped at the target. -/
private theorem repeat_gasLimitToward_of_le (target : Nat) :
    ∀ k start, start ≤ target →
      Nat.repeat (fun parent => gasLimitToward parent target) k start =
        min target (Nat.repeat (fun parent => parent + (parent / 1024 - 1)) k start)
  | 0, start, rising => by simp [Nat.repeat, Nat.min_eq_right rising]
  | k + 1, start, rising => by
    simp only [Nat.repeat]
    rw [repeat_gasLimitToward_of_le target k start rising,
      gasLimitToward_eq_min_of_le (Nat.min_le_left _ _)]
    rcases Nat.le_total target
        (Nat.repeat (fun parent => parent + (parent / 1024 - 1)) k start) with reached | below
    · rw [Nat.min_eq_left reached]
      have := add_step_mono reached
      omega
    · rw [Nat.min_eq_right below]

/-- Down to a target, `k` steps toward it are `k` lowest steps, floored at the target. -/
private theorem repeat_gasLimitToward_of_ge (target : Nat) :
    ∀ k start, target ≤ start →
      Nat.repeat (fun parent => gasLimitToward parent target) k start =
        max target (Nat.repeat (fun parent => parent - (parent / 1024 - 1)) k start)
  | 0, start, falling => by simp [Nat.repeat, Nat.max_eq_right falling]
  | k + 1, start, falling => by
    simp only [Nat.repeat]
    rw [repeat_gasLimitToward_of_ge target k start falling,
      gasLimitToward_eq_max_of_ge (Nat.le_max_left _ _)]
    rcases Nat.le_total target
        (Nat.repeat (fun parent => parent - (parent / 1024 - 1)) k start) with above | reached
    · rw [Nat.max_eq_right above]
    · rw [Nat.max_eq_left reached]
      have := sub_step_mono reached
      omega

/-- Steps toward a target never go below the lower of the start and the target. -/
private theorem min_le_repeat_gasLimitToward (target start : Nat) :
    ∀ k, min start target ≤ Nat.repeat (fun parent => gasLimitToward parent target) k start
  | 0 => Nat.min_le_left _ _
  | k + 1 => by
    have previous := min_le_repeat_gasLimitToward target start k
    simp only [Nat.repeat]
    rcases Nat.le_total (Nat.repeat (fun parent => gasLimitToward parent target) k start)
        target with rising | falling
    · rw [gasLimitToward_eq_min_of_le rising]
      omega
    · rw [gasLimitToward_eq_max_of_ge falling]
      omega

/-- Under the plain rule, `k` steps toward the end of a `k`-block chain land on it. -/
theorem repeat_gasLimitToward_of_checkGasLimit
    -- `limit 0` is the first gas limit, and `limit i` the gas limit after `i` blocks.
    (limit : Nat → Nat) (k : Nat)
    -- Each of the `k` blocks passes the plain rule, so none is the first London block.
    (chain : ∀ i < k, checkGasLimit (limit (i + 1)) (limit i) = true) :
    -- `k` steps from the first gas limit toward the last land on the last.
    Nat.repeat (fun parent => gasLimitToward parent (limit k)) k (limit 0) = limit k := by
  rcases Nat.le_total (limit 0) (limit k) with rising | falling
  · rw [repeat_gasLimitToward_of_le _ k _ rising]
    exact Nat.min_eq_left (le_repeat_add_step limit k chain)
  · rw [repeat_gasLimitToward_of_ge _ k _ falling]
    exact Nat.max_eq_left (repeat_sub_step_le limit k chain)

/-- Under the plain rule, each step toward the end of a `k`-block chain passes the rule.

So the steps form a chain of `k` blocks too. -/
theorem checkGasLimit_repeat_gasLimitToward
    -- `limit 0` is the first gas limit, and `limit i` the gas limit after `i` blocks.
    (limit : Nat → Nat) (k : Nat)
    -- Each of the `k` blocks passes the plain rule, so none is the first London block.
    (chain : ∀ i < k, checkGasLimit (limit (i + 1)) (limit i) = true) :
    -- Each of the first `k` steps from the first gas limit toward the last passes the rule.
    ∀ i < k,
      checkGasLimit (Nat.repeat (fun parent => gasLimitToward parent (limit k)) (i + 1) (limit 0))
        (Nat.repeat (fun parent => gasLimitToward parent (limit k)) i (limit 0)) = true := by
  intro i below
  -- The first parent's limit is at least 4997, and the last limit at least 5000.
  have first := (exists_checkGasLimit_iff (limit 0)).mp ⟨limit 1, chain 0 (by omega)⟩
  have last := ((checkGasLimit_iff _ _).mp (chain (k - 1) (by omega))).2.2
  rw [show k - 1 + 1 = k by omega] at last
  have floor := min_le_repeat_gasLimitToward (limit k) (limit 0) i
  exact checkGasLimit_gasLimitToward_of_le (by omega) last

end EthLib.Execution.Fees.GasLimit
