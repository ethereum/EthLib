module

public import EthLib.Consensus.Proofs.PlausibleLiveness
public import EthLib.Consensus.Proofs.Transition.InactivityLeakRun

/-!
# Proofs: finality can resume after an inactivity leak

A long leak lowers the absent validators, so the voters can hold two thirds and a margin.

Plausible liveness then gives an honest run that finalizes the next epoch, from Altair.

The leak does not supply the other premises of plausible liveness.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Models Serialization.Ssz DirectSafety DirectSafety.Apriori

variable {preset : Preset} {fork : Base.Fork} {config : Config}

/-- **Finality can resume after a leak**, from Altair. -/
theorem finality_after_leakRun
    [∀ f, LawfulSszProjection (BeaconState preset f)]
    [∀ f, LawfulSszType (BeaconBlockBody preset f)]
    [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
    -- The mixes must span more than the seed lookahead plus two epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The increment must be positive and at most the upward band, as on mainnet.
    (bands : preset.IncrementWithinUpwardBand)
    -- The inactivity score bias must be positive.
    (biasPos : 0 < config.INACTIVITY_SCORE_BIAS.toNat)
    -- The inactivity penalty quotient of the fork must be positive.
    (quotientPos : 0 < (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat)
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- The activation balance is at most the compounding cap.
    (compounding : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    {states slotted : Nat → BeaconState preset fork} {epochs threshold start : Nat}
    {voters : List ValidatorIndex} {absents : List Nat} {removed bound : Nat}
    {keys : Nat → BLSPubkey}
    -- The run leaks long enough, and the absent validators miss the target while above threshold.
    (run : AbsentLeakRun config .bls altair states slotted epochs threshold start absents keys)
    -- Assume each active validator of the final state is a voter or an absent validator.
    (covered : ∀ j (inside : j < (states epochs).validators.data.size),
      isActiveValidator (states epochs).validators.data[j] (getCurrentEpoch (states epochs)) =
        true → j.toUInt64 ∈ voters ∨ j ∈ absents)
    -- Assume any `bound` validators hold at most `removed` of the voters' final stake.
    (removedLe : ∀ excluded : Finset ValidatorIndex, excluded.card ≤ bound →
      stake (fun index => balanceAt (states epochs) index.toNat)
        (voters.toFinset ∩ excluded) ≤ removed)
    -- The committee counts of the configuration are valid for the preset.
    (valid : config.CommitteeCountsValid preset)
    -- The preset meets the parameters of accountable safety; those of the honest block follow.
    (safety : DirectSafety.Parameters preset)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The caps of the preset are whole numbers of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- An epoch has two slots at least, and the buffer of block roots reaches the epoch before.
    (roots : preset.RootsReachPreviousEpoch)
    -- The slots of an eth1 voting period fit in 64 bits.
    (periodFits :
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The increment of an effective balance is not zero.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The increment times the base reward factor fits in 64 bits.
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- The increment is at most the largest cap on an effective balance.
    (incrementLe : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ preset.largestEffectiveBalance)
    -- The least inclusion delay of an attestation is at most one slot.
    (inclusion : preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat ≤ 1)
    -- The largest count of committees of a slot is positive.
    (committeesPositive : 0 < preset.MAX_COMMITTEES_PER_SLOT)
    -- A seed lookahead of at least two epochs fixes the active sets of the next two epochs.
    (lookahead : 2 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- A run from a genesis state `g` reaches the end of the leak run.
    {g : ForkedBeaconState preset} (shared : Run config .bls g ⟨fork, states epochs⟩)
    {vrfSeed : ValidatorIndex → Bytes32} {signing : XmssSigning}
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := .bls) g)
    -- The end of the leak run is in an epoch past the first.
    (late : 1 ≤ (getCurrentEpoch (states epochs)).toNat)
    -- When the window reaches Gloas, the block roots reach back two epochs.
    (gloasRoots : reachesGloas config ⟨fork, states epochs⟩
        ((getCurrentEpoch (states epochs)).toNat + 1) = true →
      2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The guard of the a priori drift holds at the end, through two more epochs.
    (guard : forkGuardAt config ⟨fork, states epochs⟩
      ((getCurrentEpoch (states epochs)).toNat + 1))
    {payloadVote : Slot → UInt64}
    {key : ValidatorIndex → Signatures.SecretKey}
    -- Assume the voters are active at the end, in its epoch and the next two epochs.
    (voterActive : ∀ i ∈ voters.toFinset, ∀ epoch : Epoch,
      epoch.toNat ≤ (getCurrentEpoch (states epochs)).toNat + 2 →
      (getCurrentEpoch (states epochs)).toNat ≤ epoch.toNat →
        i ∈ getActiveValidatorIndices (states epochs) epoch)
    -- Assume the voters are in the registry at the end, and not slashed.
    (unslashed : ∀ i ∈ voters.toFinset,
      ((states epochs).validators.data[i.toNat]?).map (·.slashed) = some false)
    {old : Set (ValidatorIndex × AttestationData)}
    -- Assume the voters signed no slashable pair among old votes.
    (safe : ∀ i ∈ voters.toFinset, ¬SlashableIn old i)
    -- Assume each old vote of a voter has the bounds below; the leak alone gives no source bound.
    (fresh : ∀ i ∈ voters.toFinset, ∀ data, (i, data) ∈ old →
      -- Its source is at most the justified epoch at the end; a later-justified branch breaks this.
      data.source.epoch ≤ (states epochs).currentJustifiedCheckpoint.epoch ∧
        -- Its target is at most the epoch of the end.
        data.target.epoch ≤ getCurrentEpoch (states epochs))
    {proposals : Set Slot} {gap : Nat}
    -- Assume every slot of the next two epochs but the last of each has a later proposal.
    (proposed : ∀ slot : Slot,
      (getCurrentEpoch (states epochs)).toNat < (computeEpochAtSlot preset slot).toNat →
      (computeEpochAtSlot preset slot).toNat ≤ (getCurrentEpoch (states epochs)).toNat + 2 →
      -- The slot is not last in its epoch; with 2 slots or more, the last needs an honest proposer.
      (slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat ≠ 0 →
      ∃ proposal ∈ proposals, slot < proposal ∧
        -- That proposal is in the epoch of the slot, and at most `gap` slots after it.
        computeEpochAtSlot preset proposal = computeEpochAtSlot preset slot ∧
        proposal.toNat ≤ slot.toNat + gap)
    -- Assume each state of an honest run from the end meets the conditions of the continuation.
    (continuation : ∀ (w : ForkedBeaconState preset)
      (run : Run config .bls ⟨fork, states epochs⟩ w),
      -- The run is honest, and its honest votes take the payload vote of their slot.
      run.Honest config voters.toFinset payloadVote key vrfSeed signing →
      -- The run has blocks only at the slots of proposals.
      run.BlocksAt proposals →
      -- The epoch of `w` is at most two after that of the end.
      (getCurrentEpoch w.state).toNat ≤ (getCurrentEpoch (states epochs)).toNat + 2 →
        -- The state `w` meets the conditions of the continuation.
        ForkContinuationConditions config voters.toFinset payloadVote key vrfSeed proposals gap
          w)
    -- Assume each removal that plausible liveness reads takes at most `bound` validators.
    (removals : ∀ epoch : Epoch, (getCurrentEpoch (states epochs)).toNat < epoch.toNat →
      epoch.toNat ≤ (getCurrentEpoch (states epochs)).toNat + 2 →
      (getActiveValidatorIndices (states epochs) epoch).length / preset.SLOTS_PER_EPOCH.toNat +
        1 ≤ bound)
    -- Assume the voters' stake covers twice the absent count times the threshold.
    (strong : 2 * absents.length * threshold +
        -- The voters' stake must also cover the margin of plausible liveness and `3 * removed`.
        forkStakeMargin config ⟨fork, states epochs⟩
          ((getCurrentEpoch (states epochs)).toNat + 1) +
        3 * removed ≤
      stake (fun index => balanceAt (states epochs) index.toNat) voters.toFinset) :
    -- Either some state of the leak run before its end does not leak.
    (∃ t < epochs, isInInactivityLeak (states t) ≠ .ok true ∨
      -- Or the slot step of its epoch transition raises the finalized epoch.
      (states t).finalizedCheckpoint.epoch < (slotted t).finalizedCheckpoint.epoch) ∨
      -- Or an honest run of the voters from the end reaches a state `y`.
      ∃ (y : ForkedBeaconState preset) (run : Run config .bls ⟨fork, states epochs⟩ y),
        -- The run is honest, and its honest votes take the payload vote of their slot.
        run.Honest config voters.toFinset payloadVote key vrfSeed signing ∧
        -- Its votes are votes of the voters.
        (∀ vote ∈ run.votes, vote.1 ∈ voters.toFinset) ∧
        -- The finalized epoch at `y` is the epoch after the end.
        y.state.finalizedCheckpoint.epoch.toNat = (getCurrentEpoch (states epochs)).toNat + 1 ∧
        -- The finalized epoch at `y` is above the current justified epoch at the end.
        (states epochs).currentJustifiedCheckpoint.epoch < y.state.finalizedCheckpoint.epoch ∧
        -- No voter is slashable among the old votes and the votes of the run.
        ∀ i ∈ voters.toFinset, ¬SlashableIn (old ∪ run.votes) i := by
  refine (twoThirdsMargin_of_leakRun altair apart bands biasPos quotientPos compounding aligned
    run covered removedLe strong).imp_right fun held => ?_
  exact plausible_liveness_beacon_fork valid safety caps aligned roots periodFits increment scaled
    incrementLe inclusion committeesPositive lookahead shared genesis altair late gloasRoots guard
    voterActive unslashed (fun epoch after upTo excluded _ few => held excluded
      (few.trans (removals epoch after upTo))) safe fresh proposed continuation

end EthLib.Consensus
