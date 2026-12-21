module

public import EthLib.Consensus.Proofs.BeaconApi.Rewards
public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.Transition.ValidatorCaps

/-!
# Proofs: the attestation rewards answer on a state that a run reaches

Before Altair, a run from genesis keeps each effective balance at most its maximum.

On mainnet and minimal, the rewards of such a state then fit in signed 64 bits.

So the answer never fails because an amount is out of range.
-/

@[expose] public section

namespace EthLib.Consensus.BeaconApi

open Base

variable {preset : Preset}

/-- On mainnet and minimal, the preset bounds on the rewards before Altair hold at every fork. -/
private theorem rewardBoundsBeforeAltair_of_named
    -- The preset is mainnet or minimal.
    (named : preset = .mainnet ∨ preset = .minimal) (fork : Fork) :
    -- The increment of the effective balance is positive,
    0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat ∧
      -- the bound on the reward of a matched vote is below `2^63`,
      preset.baseRewardBoundBeforeAltair preset.MAX_EFFECTIVE_BALANCE.toNat *
        ((2 ^ 64 - 1) / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) < 2 ^ 63 ∧
      -- and the bound on an inactivity penalty is at most `2^63`.
      4 * preset.baseRewardBoundBeforeAltair preset.MAX_EFFECTIVE_BALANCE.toNat +
        (2 ^ 64 - 1) / (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat ≤ 2 ^ 63 := by
  rcases named with rfl | rfl
  · have root : (Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat).sqrt = 31622 :=
      (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
    simp only [Preset.baseRewardBoundBeforeAltair, root, parameters]
    split_ifs <;> decide
  · have root : (Preset.minimal.EFFECTIVE_BALANCE_INCREMENT.toNat).sqrt = 31622 :=
      (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
    simp only [Preset.baseRewardBoundBeforeAltair, root, parameters]
    split_ifs <;> decide

/-- Before Altair, on mainnet or minimal, a state reached from genesis never fails out of range. -/
theorem attestationRewardsResponse_ne_rewardOutOfRange_of_run_lt_altair
    -- The preset is mainnet or minimal.
    (named : preset = .mainnet ∨ preset = .minimal)
    {config : Config} {checks : SignatureChecks} {genesisState last : ForkedBeaconState preset}
    -- A run from a genesis state reaches `last`.
    (run : Run config checks genesisState last) (genesis : Genesis config checks genesisState)
    -- The state `last` is before Altair.
    (before : last.fork < .altair)
    -- The configuration of the answer, the epoch and the requested validators.
    (answer : Config) (epoch : Epoch) (ids : List ValidatorId) :
    -- The answer never gets the error of an amount out of range.
    attestationRewardsResponse answer last.state epoch ids ≠ .error rewardOutOfRange := by
  obtain ⟨positive, voteFits, penaltyFits⟩ := rewardBoundsBeforeAltair_of_named named last.fork
  have caps : CapOrder preset := by
    rcases named with rfl | rfl
    · exact CapOrder.mainnet
    · exact CapOrder.minimal
  -- Before Electra every validator has the one cap; EIP-7251 adds a second cap from Electra.
  have notElectra : ¬ Fork.pectra ≤ last.fork := fun atLeast => Nat.lt_irrefl _
    (Nat.lt_of_lt_of_le before (Nat.le_trans (by decide : Fork.altair ≤ .pectra) atLeast))
  refine attestationRewardsResponse_ne_rewardOutOfRange_of_lt_altair before positive
    voteFits penaltyFits (fun validator member => ?_) answer epoch ids
  have capped := run.effectiveBalance_capped genesis caps validator member
  simpa [maxEffectiveBalanceAtFork, notElectra] using capped

end EthLib.Consensus.BeaconApi
