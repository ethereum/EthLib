module

public import EthLib.Consensus.Proofs.BeaconApi.Rewards
public import EthLib.Consensus.Proofs.Transition.Totality.ChainRun

/-!
# Proofs: the ideal attestation rewards compute on each state of a run before Altair

The attestation rewards answer reads the state after justification and finalization.

Before Altair, the bounds of a run give that state, and its ideal rewards compute.

On mainnet a chain with blocks keeps those bounds for 6500 epochs, from an epoch up to `2^40`.
-/

@[expose] public section

namespace EthLib.Consensus.BeaconApi

open Base

variable {preset : Preset} {config : Config} {fork : Fork}

/-- Before Altair, the ideal rewards of the state that the answer reads compute on a run.

The state is at the end of an epoch after the genesis epoch, and at most at the last epoch. -/
theorem idealAttestationRewards_ok_of_run {state : BeaconState preset fork}
    -- The bounds at the start, a budget, the epochs of the run, its last epoch, the epochs passed.
    {start : RunStart} {budget epochs lastEpoch elapsed : Nat}
    -- The fork is before Altair.
    (before : fork < .altair)
    -- The conditions of the run hold for that many epochs, up to the last epoch.
    (conditions : RunConditions preset config start budget epochs lastEpoch)
    -- The state is within the bounds of its epoch count.
    (holds : RunBounded config start budget elapsed state)
    -- The state keeps the invariant of the state transition.
    (invariant : Invariant state)
    -- The state keeps the shape that the epoch steps assume.
    (shaped : Shaped state)
    -- Each recent pending attestation is as inclusion in a block stored it.
    (wellFormed : PendingWellFormed state)
    -- The committee and the signers of each recent pending attestation succeed.
    (resolved : PendingResolved config state)
    -- The epoch count of the bounds is at most the epochs of the run.
    (counted : elapsed ≤ epochs)
    -- The epoch of the state is at most the last one.
    (ended : (getCurrentEpoch state).toNat ≤ lastEpoch)
    -- It is after the genesis epoch.
    (later : getCurrentEpoch state ≠ GENESIS_EPOCH)
    -- The state is at the last slot of its epoch.
    (last : (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0) :
    -- Justification and finalization give `rewarded`, the state that the answer reads.
    ∃ rewarded ideal, stateBeforeRewards config state = .ok rewarded ∧
      -- Its ideal attestation rewards compute.
      idealAttestationRewards config rewarded = .ok ideal := by
  have notAltair : ¬ .altair ≤ fork := Nat.not_le_of_lt before
  have room := conditions.slot_add_historicalRoot_lt (state := state) ended
  have within : state.RegistryWithinLimit := holds.size_le.trans conditions.load.1
  have summed := holds.effective_le conditions counted
  have tripled : 3 * (preset.EFFECTIVE_BALANCE_INCREMENT.toNat + effectiveBalanceSum state) <
      2 ^ 64 := by
    have := conditions.tripled
    omega
  obtain ⟨rewarded, justifiedOk⟩ := processJustificationAndFinalization_total conditions.roots
    last room within invariant.ordered invariant.settled tripled shaped.participationMatches
    resolved
  -- Justification and finalization change only the checkpoints and their bits.
  have kept : rewarded.slot = state.slot ∧ rewarded.validators = state.validators := by
    rw [processJustificationAndFinalization_eq justifiedOk]
    exact ⟨rfl, rfl⟩
  obtain ⟨slot, validators⟩ := kept
  have epoch : getCurrentEpoch rewarded = getCurrentEpoch state := by
    simp only [getCurrentEpoch, slot]
  -- They leave the finalized epoch at most the previous epoch.
  obtain ⟨ideal, idealOk⟩ := idealAttestationRewards_ok_of_lt_altair before
    conditions.positive.increment conditions.positive.proposerReward conditions.roots
    conditions.fitBefore (by rw [epoch]; exact later) (by rw [slot]; exact last)
    (by rw [slot]; exact room)
    (by unfold BeaconState.RegistryWithinLimit; rw [validators]; exact within)
    (by rw [validators]; exact shaped.le_largest)
    (by unfold effectiveBalanceSum; rw [validators]; exact summed)
    (processJustificationAndFinalization_finalizedSettled invariant.ordered invariant.settled
      justifiedOk)
    (resolved.of_processJustificationAndFinalization justifiedOk)
    (wellFormed.of_processJustificationAndFinalization justifiedOk)
  refine ⟨rewarded, ideal, ?_, idealOk⟩
  simp only [stateBeforeRewards, notAltair, ↓reduceDIte, justifiedOk, bind, Except.bind, pure,
    Except.pure]

/-- On mainnet before Altair, the ideal rewards of the state that the answer reads compute.

The state keeps the facts of a chain with blocks from a start epoch of at most `2^40`.

It is at the end of an epoch after the genesis epoch, within 6500 epochs of the start. -/
theorem idealAttestationRewards_ok_mainnet {state : BeaconState Preset.mainnet fork}
    -- The first epoch of the chain, and the blocks so far.
    {startEpoch blocks : Nat}
    -- That epoch is at most `2^40`.
    (early : startEpoch ≤ 2 ^ 40)
    -- The state keeps the facts of a chain from that epoch, with mainnet bounds and blocks.
    (holds : ChainHolds Config.mainnet (RunStart.mainnet startEpoch) BlockStep.mainnet (2 ^ 57)
      startEpoch blocks state)
    -- The fork is before Altair.
    (before : fork < .altair)
    -- The epoch of the state is at most 6500 epochs past the start.
    (ended : (getCurrentEpoch state).toNat ≤ startEpoch + 6500)
    -- It is after the genesis epoch.
    (later : getCurrentEpoch state ≠ GENESIS_EPOCH)
    -- The state is at the last slot of its epoch.
    (last : (state.slot.toNat + 1) % Preset.mainnet.SLOTS_PER_EPOCH.toNat = 0) :
    -- Justification and finalization give `rewarded`, the state that the answer reads.
    ∃ rewarded ideal, stateBeforeRewards Config.mainnet state = .ok rewarded ∧
      -- Its ideal attestation rewards compute.
      idealAttestationRewards Config.mainnet rewarded = .ok ideal := by
  -- At most one block lands in each slot, so the blocks fit the most blocks of 6500 epochs.
  have epoch := getCurrentEpoch_toNat state
  have counted := holds.counted
  have slots : Preset.mainnet.SLOTS_PER_EPOCH.toNat = 32 := by decide
  rw [slots] at epoch counted
  have within : blocks ≤ Preset.mainnet.chainBlocks 6500 := by
    rw [Preset.chainBlocks, slots]
    omega
  exact idealAttestationRewards_ok_of_run before
    ((chainConditions_mainnet early).at within (by omega)) holds.bounded holds.invariant
    holds.shaped holds.wellFormed holds.resolved (by omega) ended later last

end EthLib.Consensus.BeaconApi
