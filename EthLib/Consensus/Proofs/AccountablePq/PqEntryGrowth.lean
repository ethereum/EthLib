module

public import EthLib.Consensus.Proofs.AccountablePq.PqEntryExits
public import EthLib.Consensus.Proofs.AccountablePq.PqEntrySlashed

/-!
# The growth from the split state of the slack, the excess and the base

Each number here is read at the PQ entry state, and bounded by its value at the split state `x`.

The bound adds only what the window from `x` can change.

The slack of a key grows only when its balance falls, so the loss budget bounds its growth.

The excess of a key grows only when its balance rises, so the gain budget bounds its growth.

A key that activates in the window adds at most one band to each.

The slashable base grows with the gains of the window and with its deposits.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Apriori

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- From Electra, the slack at the PQ entry state is at most the slack at `x` plus its growth.

The growth is the loss budget of the window and one downward band per activation of the window.

The slashed keys add at most their stake. -/
theorem startSlack_le_growth_of_enterPq {g x s t : ForkedBeaconState preset}
    -- A run from a genesis state `g` reaches `x`, and a branch continues it to `s`.
    (shared : Run config checks g x) (tail : Run config checks x s)
    (genesis : Genesis config checks g)
    -- The preset meets the parameters of the bound and orders its caps.
    --
    -- Its largest effective balances are whole numbers of increments.
    --
    -- It has at least two slots per epoch, and a positive largest effective balance.
    (parameters : Parameters preset) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (positive : 0 < preset.MAX_EFFECTIVE_BALANCE.toNat)
    -- One increment is within the upward band, and the activation balance within the cap.
    (bands : preset.IncrementWithinUpwardBand) (activation : ActivationWithinMaxEffective preset)
    -- The withdrawal delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The start is from Electra, and the slot after `s` enters PQ at `t`.
    (electra : .pectra ≤ x.fork)
    (crossing : advanceSlotAcross config checks s = .ok t) (early : s.fork < .pq)
    (entered : .pq ≤ t.fork)
    -- Assume that the registry at `t` has at most `2^40` keys.
    (room : t.state.validators.data.size ≤ 2 ^ 40) {high : Nat}
    -- The epoch of `t` is at most `high + 1`, and the window ends before the far future.
    (window : (getCurrentEpoch t.state).toNat ≤ high + 1)
    (below : high + 3 < FAR_FUTURE_EPOCH.toNat)
    -- The guard of the window holds at `x` and `high`.
    (guard : forkGuardAt config x high) :
    startSlack t ≤ startSlack x + lossBudgetWith (config := config) true x high +
      windowActivationsWith preset config true (referenceCount x) (scheduledActivationCount x)
          (unassignedPreStake x) (fundingCarry x) (driftHorizon x high) 0 *
        preset.downwardBand +
      slashedLockedStake t := by
  sorry

/-- From Electra, the capped excess at the PQ entry state is at most that at `x` plus its growth.

The growth is the gain budget of the window and one upward band per activation of the window. -/
theorem initialCappedExcess_le_growth_of_enterPq {g x s t : ForkedBeaconState preset}
    -- A run from a genesis state `g` reaches `x`, and a branch continues it to `s`.
    (shared : Run config checks g x) (tail : Run config checks x s)
    (genesis : Genesis config checks g)
    -- The preset meets the parameters of the bound and orders its caps.
    --
    -- Its largest effective balances are whole numbers of increments.
    --
    -- It has at least two slots per epoch, and a positive largest effective balance.
    (parameters : Parameters preset) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (positive : 0 < preset.MAX_EFFECTIVE_BALANCE.toNat)
    -- One increment is within the upward band, and the activation balance within the cap.
    (bands : preset.IncrementWithinUpwardBand) (activation : ActivationWithinMaxEffective preset)
    -- The withdrawal delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The start is from Electra, and the slot after `s` enters PQ at `t`.
    (electra : .pectra ≤ x.fork)
    (crossing : advanceSlotAcross config checks s = .ok t) (early : s.fork < .pq)
    (entered : .pq ≤ t.fork)
    -- Assume that the registry at `t` has at most `2^40` keys.
    (room : t.state.validators.data.size ≤ 2 ^ 40) {high : Nat}
    -- The epoch of `t` is at most `high + 1`, and the window ends before the far future.
    (window : (getCurrentEpoch t.state).toNat ≤ high + 1)
    (below : high + 3 < FAR_FUTURE_EPOCH.toNat)
    -- The guard of the window holds at `x` and `high`.
    (guard : forkGuardAt config x high) :
    initialCappedExcess t ≤ initialCappedExcess x + gainBudgetWith (config := config) true x high +
      windowActivationsWith preset config true (referenceCount x) (scheduledActivationCount x)
          (unassignedPreStake x) (fundingCarry x) (driftHorizon x high) 0 *
        preset.upwardBand := by
  sorry

/-- From Electra, the slashable base at the PQ entry state is at most a sum of four terms.

They are the last ceiling of the window, the base at `x`, the gain budget, and the funding.

The funding is the unassigned stake and the deposit carry at `x`, and the deposit cap per epoch. -/
theorem slashableBase_le_of_enterPq {g x s t : ForkedBeaconState preset}
    -- A run from a genesis state `g` reaches `x`, and a branch continues it to `s`.
    (shared : Run config checks g x) (tail : Run config checks x s)
    (genesis : Genesis config checks g)
    -- The preset meets the parameters of the bound and orders its caps.
    --
    -- Its largest effective balances are whole numbers of increments.
    --
    -- It has at least two slots per epoch, and a positive largest effective balance.
    (parameters : Parameters preset) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (positive : 0 < preset.MAX_EFFECTIVE_BALANCE.toNat)
    -- One increment is within the upward band, and the activation balance within the cap.
    (bands : preset.IncrementWithinUpwardBand) (activation : ActivationWithinMaxEffective preset)
    -- The withdrawal delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The start is from Electra, and the slot after `s` enters PQ at `t`.
    (electra : .pectra ≤ x.fork)
    (crossing : advanceSlotAcross config checks s = .ok t) (early : s.fork < .pq)
    (entered : .pq ≤ t.fork)
    -- Assume that the registry at `t` has at most `2^40` keys.
    (room : t.state.validators.data.size ≤ 2 ^ 40) {high : Nat}
    -- The epoch of `t` is at most `high + 1`, and the window ends before the far future.
    (window : (getCurrentEpoch t.state).toNat ≤ high + 1)
    (below : high + 3 < FAR_FUTURE_EPOCH.toNat)
    -- The guard of the window holds at `x` and `high`.
    (guard : forkGuardAt config x high) :
    slashableBase t ≤
      stakeCeilingAtWith config true x high (driftHorizon x high + 1) + slashableBase x +
        gainBudgetWith (config := config) true x high +
        (unassignedPreStake x + fundingCarry x +
          depositCapFor config true * driftHorizon x high) := by
  sorry

end EthLib.Consensus.DirectSafety
