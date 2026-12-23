module

public import EthLib.Consensus.Proofs.BeaconApi.Rewards
public import EthLib.Consensus.Proofs.Transition.Totality.Run

/-!
# Proofs: the ideal attestation rewards compute on each state of a run before Altair

`idealAttestationRewards_ok_of_lt_altair` takes the bounds of the rewards step as hypotheses.

A bounded run keeps all of them, at the end of each epoch past the first.

On mainnet such a run starts at the empty state at genesis, and lasts up to the Altair fork.
-/

@[expose] public section

namespace EthLib.Consensus.BeaconApi

open Base

variable {preset : Preset} {config : Config} {fork : Fork} {state : BeaconState preset fork}

/-- Before Altair, the ideal attestation rewards compute at the end of each epoch of a run.

The epoch must be past the first, and before the last epoch of the run. -/
theorem idealAttestationRewards_ok_of_run
    -- The bounds at the start, a budget, a count of epochs, the last epoch and the epochs passed.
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
    (resolved : PendingResolved state)
    -- The state is at most as many epochs past the start as the run counts.
    (counted : elapsed ≤ epochs)
    -- Its epoch is before the last one.
    (ended : (getCurrentEpoch state).toNat < lastEpoch)
    -- Its epoch is past the first.
    (later : getCurrentEpoch state ≠ GENESIS_EPOCH)
    -- It is at the last slot of its epoch.
    (last : (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0) :
    -- The ideal attestation rewards compute.
    ∃ ideal, idealAttestationRewards state = .ok ideal := by
  -- The slot is before the first slot of the next epoch, so its sum with the buffer fits.
  have spe : 0 < preset.SLOTS_PER_EPOCH.toNat := by
    have := UInt64.toNat_inj.not.mpr conditions.positive.slotsPerEpoch
    simp only [UInt64.toNat_zero] at this
    omega
  have slotLt : state.slot.toNat <
      ((getCurrentEpoch state).toNat + 1) * preset.SLOTS_PER_EPOCH.toNat := by
    rw [getCurrentEpoch_toNat, Nat.succ_mul]
    exact Nat.lt_div_mul_add spe
  have slotMul : ((getCurrentEpoch state).toNat + 1) * preset.SLOTS_PER_EPOCH.toNat ≤
      (lastEpoch + preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat :=
    Nat.mul_le_mul_right _ (by omega)
  have slotRoom := conditions.slotRoom
  have room : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64 := by omega
  -- The finalized epoch is at most both justified epochs, and these are at most the previous one.
  have finalized : FinalizedSettled state := by
    have ordered := invariant.ordered
    have settled := invariant.settled
    unfold CheckpointsOrdered at ordered
    unfold JustifiedSettled at settled
    unfold FinalizedSettled
    simp only [UInt64.le_iff_toNat_le] at ordered settled ⊢
    omega
  exact idealAttestationRewards_ok_of_lt_altair before conditions.positive.increment
    conditions.positive.proposerReward conditions.roots conditions.fitBefore later last room
    (holds.size_le.trans conditions.load.1)
    (fun validator member => (UInt64.le_iff_toNat_le.mp (shaped.capped validator member)).trans
      (maxEffectiveBalanceAtFork_le_largestEffectiveBalance preset fork validator))
    (holds.effective_le conditions counted) finalized resolved wellFormed

/-- On mainnet before Altair, the ideal attestation rewards compute on each state of a run.

The state must be at the end of an epoch past the first.

It must be within `2.25 * 10^6` epochs of the start of the run, which is at most `2^40`.

`runHolds_emptyGenesisState` starts such a run at the empty state at genesis. -/
theorem idealAttestationRewards_ok_mainnet {state : BeaconState Preset.mainnet fork}
    -- The first epoch of the run.
    {startEpoch : Nat}
    -- That epoch is at most `2^40`.
    (early : startEpoch ≤ 2 ^ 40)
    -- The state keeps the facts of a run from that epoch, mainnet bounds, budget `2^57` Gwei.
    (holds : RunHolds Config.mainnet (RunStart.mainnet startEpoch) (2 ^ 57) startEpoch state)
    -- The fork is before Altair.
    (before : fork < .altair)
    -- The epoch of the state is within `2.25 * 10^6` epochs of the start.
    (ended : (getCurrentEpoch state).toNat < startEpoch + 2250000)
    -- Its epoch is past the first.
    (later : getCurrentEpoch state ≠ GENESIS_EPOCH)
    -- It is at the last slot of its epoch.
    (last : (state.slot.toNat + 1) % Preset.mainnet.SLOTS_PER_EPOCH.toNat = 0) :
    -- The ideal attestation rewards compute.
    ∃ ideal, idealAttestationRewards state = .ok ideal := by
  have started := holds.started
  exact idealAttestationRewards_ok_of_run before (runConditions_mainnet early) holds.bounded
    holds.invariant holds.shaped holds.wellFormed holds.resolved (by omega) ended later last

end EthLib.Consensus.BeaconApi
