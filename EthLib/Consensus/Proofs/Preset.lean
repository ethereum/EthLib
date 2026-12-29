module

public import EthLib.Consensus.Preset

/-!
# Proofs: committee divisors and fork parameters of a preset
-/

@[expose] public section

namespace EthLib.Consensus

/-- An epoch has at least one slot, which EthLib requires of every preset. -/
theorem Preset.slotsPerEpoch_toNat_pos (preset : Preset) : 0 < preset.SLOTS_PER_EPOCH.toNat :=
  Nat.pos_of_ne_zero fun zero => preset.SLOTS_PER_EPOCH_ne_zero (UInt64.toNat_inj.mp zero)

/-- Every preset has a positive target committee size. -/
theorem Preset.targetCommitteeSize_toNat_pos (preset : Preset) :
    0 < preset.TARGET_COMMITTEE_SIZE.toNat :=
  Nat.pos_of_ne_zero fun zero => preset.TARGET_COMMITTEE_SIZE_ne_zero (UInt64.toNat_inj.mp zero)

open Base (Fork) in
/-- From Electra the minimum slashing penalty quotient is the preset's Electra value. -/
theorem minSlashingPenaltyQuotient_of_electra {preset : Preset} {f : Fork} (h : .pectra ≤ f) :
    (parameters preset f).MIN_SLASHING_PENALTY_QUOTIENT =
      preset.MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA := by
  simp [parameters, ge_iff_le, h]

end EthLib.Consensus
