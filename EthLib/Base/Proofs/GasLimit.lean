module

public import EthLib.Base.GasLimit
import EthLib.Base.Proofs.Uint64

/-!
# Proofs: the gas limit toward a target

The gas limit toward a target stays within one step of the parent's limit.

A target within that step is the gas limit itself.

Toward a target above or below the parent's limit, the gas limit is one step that way.

It is capped at the target.

The highest limit after a parent's limit is that limit plus one step.

It fits in 64 bits exactly for a parent's limit up to 18428747250223005712.
-/

@[expose] public section

namespace EthLib.Base

/-- The gas limit toward a target is within one step of the parent's limit.

The step is a 1024th of the parent's limit, minus one. -/
theorem gasLimitToward_bounds (parentGasLimit target : Nat) :
    parentGasLimit - (parentGasLimit / 1024 - 1) ≤ gasLimitToward parentGasLimit target ∧
      gasLimitToward parentGasLimit target ≤ parentGasLimit + (parentGasLimit / 1024 - 1) := by
  unfold gasLimitToward
  dsimp only
  split
  · omega
  · split <;> omega

/-- A target within one step of the parent's limit is the gas limit itself. -/
theorem gasLimitToward_of_le_of_le {parentGasLimit target : Nat}
    (low : parentGasLimit - (parentGasLimit / 1024 - 1) ≤ target)
    (high : target ≤ parentGasLimit + (parentGasLimit / 1024 - 1)) :
    gasLimitToward parentGasLimit target = target := by
  unfold gasLimitToward
  dsimp only
  split
  · omega
  · split <;> omega

/-- Toward a target at or above the parent's limit, the gas limit is that limit plus one step.

It is capped at the target. -/
theorem gasLimitToward_eq_min_of_le {parentGasLimit target : Nat}
    (rising : parentGasLimit ≤ target) :
    gasLimitToward parentGasLimit target =
      min target (parentGasLimit + (parentGasLimit / 1024 - 1)) := by
  unfold gasLimitToward
  dsimp only
  split
  · omega
  · split <;> omega

/-- Toward a target at or below the parent's limit, the gas limit is that limit minus one step.

It is floored at the target. -/
theorem gasLimitToward_eq_max_of_ge {parentGasLimit target : Nat}
    (falling : target ≤ parentGasLimit) :
    gasLimitToward parentGasLimit target =
      max target (parentGasLimit - (parentGasLimit / 1024 - 1)) := by
  unfold gasLimitToward
  dsimp only
  split
  · omega
  · split <;> omega

/-! ## The highest limit after a parent's limit -/

private theorem toNat_gasLimitStep (parent : UInt64) :
    (Uint64.saturatingSub (parent / 1024) 1).toNat = parent.toNat / 1024 - 1 := by
  rw [Uint64.toNat_saturatingSub, UInt64.toNat_div]
  rfl

-- The bound is the largest `p` with `p + (floor(p / 1024) - 1) < 2^64`.
private theorem gasLimitSum_fits_iff (parent : UInt64) :
    parent.toNat + (parent.toNat / 1024 - 1) < 2 ^ 64 ↔
      parent.toNat ≤ 18428747250223005712 := by
  omega

/-- The highest limit succeeds exactly when the parent's limit plus one step fits in 64 bits.

The result is then that sum. -/
theorem maxGasLimitAfter_ok_iff {parent limit : UInt64} :
    maxGasLimitAfter parent = .ok limit ↔
      parent.toNat + (parent.toNat / 1024 - 1) < 2 ^ 64 ∧
        limit.toNat = parent.toNat + (parent.toNat / 1024 - 1) := by
  rw [maxGasLimitAfter, Uint64.addChecked_ok_iff, toNat_gasLimitStep]

/-- A highest limit that fits in 64 bits is the parent's limit plus one step. -/
theorem toNat_of_maxGasLimitAfter {parentGasLimit high : UInt64}
    (h : maxGasLimitAfter parentGasLimit = .ok high) :
    high.toNat = parentGasLimit.toNat + (parentGasLimit.toNat / 1024 - 1) :=
  (maxGasLimitAfter_ok_iff.mp h).2

/-- The highest limit fits in 64 bits exactly for a parent's limit up to 18428747250223005712. -/
theorem exists_maxGasLimitAfter_eq_ok_iff (parent : UInt64) :
    (∃ limit, maxGasLimitAfter parent = .ok limit) ↔ parent.toNat ≤ 18428747250223005712 := by
  constructor
  · rintro ⟨limit, ok⟩
    exact (gasLimitSum_fits_iff parent).mp (maxGasLimitAfter_ok_iff.mp ok).1
  · intro below
    have fits := (gasLimitSum_fits_iff parent).mpr below
    obtain ⟨limit, value⟩ := Uint64.exists_toNat_eq fits
    exact ⟨limit, maxGasLimitAfter_ok_iff.mpr ⟨fits, value⟩⟩

/-- The highest limit fails exactly for a parent's limit above 18428747250223005712.

Its only error is overflow. -/
theorem maxGasLimitAfter_error_iff {parent : UInt64} {fault : ArithError} :
    maxGasLimitAfter parent = .error fault ↔
      fault = .overflow ∧ 18428747250223005712 < parent.toNat := by
  rw [maxGasLimitAfter, Uint64.addChecked_error_iff, toNat_gasLimitStep]
  exact and_congr_right fun _ => by have := gasLimitSum_fits_iff parent; omega

end EthLib.Base
