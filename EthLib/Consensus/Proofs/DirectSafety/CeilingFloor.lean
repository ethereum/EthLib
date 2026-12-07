module

public import EthLib.Consensus.Proofs.DirectSafety.Apriori.Penalties

/-!
# The stake ceiling of a guarded window

The first a priori ceiling of a guarded window holds one increment, before and from Electra.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Apriori Apriori.Internal

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- Under the guard, the first ceiling of the window holds one increment, at any fork. -/
theorem increment_le_ceiling_of_guard {g x : ForkedBeaconState preset} {high : Nat}
    (shared : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    (caps : CapOrder preset) (aligned : MaxEffectiveBalancesAligned preset)
    (guard : aprioriGuardAt config x high) :
    preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ stakeCeilingAt config x high 0 := by
  by_cases electra : .pectra ≤ x.fork
  · exact ceiling_unit_of_guard shared genesis aligned electra guard
  -- Before Electra, the window has an epoch before the fork.
  have before : x.fork < .pectra := Nat.lt_of_not_le electra
  have positive : 0 < preElectraEpochs config x high := by
    unfold preElectraEpochs
    simp only [before, ↓reduceIte]
    split_ifs <;> omega
  -- The first ceiling is the activation balance times the active and scheduled keys.
  have first : stakeCeilingAt config x high 0 = preset.MIN_ACTIVATION_BALANCE.toNat *
      (referenceCount x + scheduledActivationCount x) := by
    simp [stakeCeilingAt, stakeCeilingAtWith, stakeCeilingWith, positive]
  -- Each active key holds at most the cap, which is at most the activation balance.
  have reference := refStake_le_cap_count shared genesis caps before
  have cap := Nat.mul_le_mul_right (referenceCount x)
    (UInt64.le_iff_toNat_le.mp caps.activation)
  have scheduled := Nat.mul_le_mul_left preset.MIN_ACTIVATION_BALANCE.toNat
    (Nat.le_add_right (referenceCount x) (scheduledActivationCount x))
  rw [first]
  exact (increment_le_reference shared genesis aligned guard).trans
    (reference.trans (cap.trans scheduled))

end EthLib.Consensus.DirectSafety
