module

public import EthLib.Base.GasLimit
import EthLib.Base.Proofs.Uint64

/-!
# Proofs: the gas limit toward a target

The gas limit toward a target stays within one step of the parent's limit.

A target within that step is the gas limit itself.

The highest limit after a parent's limit is that limit plus one step.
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

/-- A highest limit that fits in 64 bits is the parent's limit plus one step. -/
theorem toNat_of_maxGasLimitAfter {parentGasLimit high : UInt64}
    (h : maxGasLimitAfter parentGasLimit = .ok high) :
    high.toNat = parentGasLimit.toNat + (parentGasLimit.toNat / 1024 - 1) := by
  unfold maxGasLimitAfter at h
  have sum := (Uint64.addChecked_ok_iff.mp h).2
  simpa only [Uint64.toNat_saturatingSub, UInt64.toNat_div, UInt64.reduceToNat] using sum

/-! ## The maximum gas limit after a parent -/

private theorem toNat_gasLimitStep (parent : UInt64) :
    (Uint64.saturatingSub (parent / 1024) 1).toNat = parent.toNat / 1024 - 1 := by
  rw [Uint64.toNat_saturatingSub, UInt64.toNat_div]
  rfl

private theorem gasLimitSum_fits_iff (parent : UInt64) :
    parent.toNat + (parent.toNat / 1024 - 1) < 2 ^ 64 ↔
      parent.toNat ≤ 18428747250223005712 := by
  omega

/-- A successful maximum gas limit is the exact sum of the parent limit and its step. -/
theorem maxGasLimitAfter_ok_iff {parent limit : UInt64} :
    maxGasLimitAfter parent = .ok limit ↔
      parent.toNat + (parent.toNat / 1024 - 1) < 2 ^ 64 ∧
        limit.toNat = parent.toNat + (parent.toNat / 1024 - 1) := by
  rw [maxGasLimitAfter, Uint64.addChecked_ok_iff, toNat_gasLimitStep]

/-- The maximum gas limit succeeds up to and including the last parent limit whose sum fits. -/
theorem exists_maxGasLimitAfter_ok_iff (parent : UInt64) :
    (∃ limit, maxGasLimitAfter parent = .ok limit) ↔ parent.toNat ≤ 18428747250223005712 := by
  constructor
  · rintro ⟨limit, ok⟩
    exact (gasLimitSum_fits_iff parent).mp (maxGasLimitAfter_ok_iff.mp ok).1
  · intro below
    have fits := (gasLimitSum_fits_iff parent).mpr below
    obtain ⟨limit, value⟩ := Uint64.exists_toNat_eq fits
    exact ⟨limit, maxGasLimitAfter_ok_iff.mpr ⟨fits, value⟩⟩

/-- The maximum gas limit overflows exactly above the last parent limit whose sum fits. -/
theorem maxGasLimitAfter_overflow_iff (parent : UInt64) :
    maxGasLimitAfter parent = .error .overflow ↔ 18428747250223005712 < parent.toNat := by
  rw [maxGasLimitAfter]
  unfold Uint64.addChecked
  rw [toNat_gasLimitStep]
  split
  · rename_i fits
    have below := (gasLimitSum_fits_iff parent).mp fits
    constructor
    · intro impossible
      cases impossible
    · intro above
      omega
  · rename_i overflows
    have above : ¬ parent.toNat ≤ 18428747250223005712 :=
      fun below => overflows ((gasLimitSum_fits_iff parent).mpr below)
    exact iff_of_true rfl (Nat.lt_of_not_ge above)

end EthLib.Base
