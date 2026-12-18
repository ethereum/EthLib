module

public import EthLib.Consensus.Proofs.Transition.Totality.Potential
public import EthLib.Consensus.Proofs.Transition.Totality.PotentialEpochSteps
public import EthLib.Consensus.Proofs.Transition.Totality.Signers
import EthLib.Consensus.Proofs.Transition.Totality.EpochBounds

/-!
# Proofs: an epoch raises the supply potential by at most its issuance

The epoch transition raises the supply potential only through the rewards.

Those are at most the issuance, which bounds the rise of the supply too.

The other steps move amounts within the potential, or out of it.

- A pending deposit moves its amount from the queue to a balance.
- A pending consolidation moves a balance from its source to its target.
  - Its source has an exit and is withdrawable at the next epoch.
  - So the share of its source is its balance there.
- An update of an effective balance sets it to at most the balance, or lowers it.
- The penalties only lower the balances of slashed validators, which have no share.

The reset of the slashings lowers the potential, and the bound keeps that fall on its right side.

The potential after the epoch is read at the next epoch, where the slot of the state lands.
-/

@[expose] public section

namespace EthLib.Consensus

open Base EpochStage

variable {preset : Preset} {fork : Base.Fork} {state after : BeaconState preset fork}

/-- An epoch raises the supply potential without the slashed balances by at most the issuance. -/
theorem processEpoch_supplyPotential_le {config : Config} {checks : SignatureChecks}
    -- The registry must be within its limit.
    {budget : Nat} (within : state.RegistryWithinLimit)
    -- The increment must be positive.
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- One increment times the base reward factor fits in 64 bits.
    (perIncrement :
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- The sum of the effective balances fits in 64 bits.
    (summed : effectiveBalanceSum state < 2 ^ 64)
    -- The budget must be at least one increment and at least the sum of the effective balances.
    (budgeted : max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (effectiveBalanceSum state) ≤ budget)
    -- Each validator has a balance.
    (matched : BalancesMatch state)
    -- The sources of the pending consolidations keep their invariant.
    (consolidations : PendingConsolidationInvariant config state)
    -- From Altair, each list of participation flags must have one entry for each validator.
    (sized : ParticipationMatches state)
    -- Before Altair, the committee and the signers of each recent pending attestation must succeed.
    (resolved : PendingResolved config state)
    -- The signers of the previous epoch hold at most the total active balance.
    (signers : SignersWithinActive config state)
    -- The epoch transition takes `state` to `after`.
    (computed : processEpoch config checks state = .ok after) :
    -- The next potential of `after` plus the slashed balances of `state` is at most the sum below.
    supplyPotential after ((getCurrentEpoch state).toNat + 1) + slashedBalanceSum state ≤
      -- The bound sums the potential of `state`, the slashed balances of `after` and the issuance.
      supplyPotential state (getCurrentEpoch state).toNat + slashedBalanceSum after +
        -- The issuance is that before Altair of the budget, which is the larger one.
        preset.epochIssuanceBeforeAltair budget := by
  obtain ⟨scored, rewarded, head, rewardedOk, tail⟩ := processEpoch_cut .rewards computed
  -- The rewards raise the potential without the slashed balances by at most the issuance.
  have raised : sharedPotential rewarded ((getCurrentEpoch state).toNat + 1) ≤
      sharedPotential state ((getCurrentEpoch state).toNat + 1) +
        preset.epochIssuanceBeforeAltair budget :=
    measure_le_of_head_of_signers (deltasRaise_shared _) (readsSupply_shared _) within increment
      perIncrement summed budgeted sized resolved signers (head.snoc rewardedOk)
  -- The other steps do not raise it, read at the next epoch.
  have shape := EpochShape.head (head.snoc rewardedOk)
    (⟨consolidations, matched, rfl⟩ : EpochShape config (getCurrentEpoch state) state)
  have lowered := sharedPotential_tail shape (Nat.le_refl _) tail
  -- The shares do not grow with the epoch.
  have anti := supplyPotential_anti state (Nat.le_add_right (getCurrentEpoch state).toNat 1)
  rw [supplyPotential_eq_shared, supplyPotential_eq_shared] at anti
  rw [supplyPotential_eq_shared, supplyPotential_eq_shared]
  omega

/-- An epoch raises the supply potential by at most the issuance, under the same assumptions. -/
theorem processEpoch_supplyPotential_le_issuance {config : Config} {checks : SignatureChecks}
    -- The registry must be within its limit.
    {budget : Nat} (within : state.RegistryWithinLimit)
    -- The increment must be positive.
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- One increment times the base reward factor fits in 64 bits.
    (perIncrement :
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- The sum of the effective balances fits in 64 bits.
    (summed : effectiveBalanceSum state < 2 ^ 64)
    -- The budget must be at least one increment and at least the sum of the effective balances.
    (budgeted : max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (effectiveBalanceSum state) ≤ budget)
    -- Each validator has a balance.
    (matched : BalancesMatch state)
    -- The sources of the pending consolidations keep their invariant.
    (consolidations : PendingConsolidationInvariant config state)
    -- From Altair, each list of participation flags must have one entry for each validator.
    (sized : ParticipationMatches state)
    -- Before Altair, the committee and the signers of each recent pending attestation must succeed.
    (resolved : PendingResolved config state)
    -- The signers of the previous epoch hold at most the total active balance.
    (signers : SignersWithinActive config state)
    -- The epoch transition takes `state` to `after`.
    (computed : processEpoch config checks state = .ok after) :
    -- The potential of `after` at the next epoch is at most that of `state` plus the issuance.
    supplyPotential after ((getCurrentEpoch state).toNat + 1) ≤
      supplyPotential state (getCurrentEpoch state).toNat +
        -- The issuance is that before Altair of the budget.
        preset.epochIssuanceBeforeAltair budget := by
  have bound := processEpoch_supplyPotential_le within increment perIncrement summed budgeted
    matched consolidations sized resolved signers computed
  -- The epoch does not raise the slashed balances.
  have slashed := processEpoch_slashedBalanceSum_le computed
  omega

end EthLib.Consensus
