module

public import EthLib.Consensus.Preset

/-!
# Proofs: the fork parameters of a preset
-/

@[expose] public section

namespace EthLib.Consensus

open Base (Fork) in
/-- From Electra the minimum slashing penalty quotient is the preset's Electra value. -/
theorem minSlashingPenaltyQuotient_of_electra {preset : Preset} {f : Fork} (h : .pectra ≤ f) :
    (parameters preset f).MIN_SLASHING_PENALTY_QUOTIENT =
      preset.MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA := by
  simp [parameters, ge_iff_le, h]

end EthLib.Consensus
