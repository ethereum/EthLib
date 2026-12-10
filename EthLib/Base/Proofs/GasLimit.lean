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

end EthLib.Base
