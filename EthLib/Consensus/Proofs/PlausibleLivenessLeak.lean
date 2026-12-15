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

/-- **Finality can resume after a leak**, from Altair.

Either some state of a long enough leak run does not leak, or finality rises during it.

Or an honest run of the voters from its end finalizes the next epoch, and no voter is slashable.

This assumes the stake premise below and the other premises of plausible liveness at the end. -/
theorem finality_after_leakRun
    [∀ f, LawfulSszProjection (BeaconState preset f)]
    [∀ f, LawfulSszType (BeaconBlockBody preset f)]
    [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
    -- The mixes must span more than the seed lookahead plus two epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The increment must be positive and at most the upward band, as on mainnet.
    (bands : preset.IncrementWithinUpwardBand)
    -- The score bias and the penalty quotient must be positive.
    (biasPos : 0 < config.INACTIVITY_SCORE_BIAS.toNat)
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
    -- The preset meets the parameters of accountable safety and of the honest block.
    --
    -- The caps of the preset are whole numbers of increments.
    (valid : config.CommitteeCountsValid preset)
    (safety : DirectSafety.Parameters preset) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) (roots : preset.RootsReachPreviousEpoch)
    (periodFits :
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    (incrementLe : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ preset.largestEffectiveBalance)
    (inclusion : preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat ≤ 1)
    (committeesPositive : 0 < preset.MAX_COMMITTEES_PER_SLOT)
    -- A seed lookahead of at least two epochs fixes the active sets of the next two epochs.
    (lookahead : 2 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- A run from a genesis state reaches the end of the leak run, in an epoch past the first.
    {g : ForkedBeaconState preset} (shared : Run config .bls g ⟨fork, states epochs⟩)
    {vrfSeed : ValidatorIndex → Bytes32} {signing : XmssSigning}
    (genesis : Genesis (config := config) (checks := .bls) g)
    (late : 1 ≤ (getCurrentEpoch (states epochs)).toNat)
    -- When the window reaches Gloas, the block roots reach back two epochs.
    (gloasRoots : reachesGloas config ⟨fork, states epochs⟩
        ((getCurrentEpoch (states epochs)).toNat + 1) = true →
      2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The guard of the a priori drift holds at the end, through two more epochs.
    (guard : forkGuardAt config ⟨fork, states epochs⟩
      ((getCurrentEpoch (states epochs)).toNat + 1))
    -- Assume the voters are active in the next two epochs, and not slashed.
    {payloadVote : Slot → UInt64}
    {key : ValidatorIndex → Signatures.SecretKey}
    (voterActive : ∀ i ∈ voters.toFinset, ∀ epoch : Epoch,
      epoch.toNat ≤ (getCurrentEpoch (states epochs)).toNat + 2 →
      (getCurrentEpoch (states epochs)).toNat ≤ epoch.toNat →
        i ∈ getActiveValidatorIndices (states epochs) epoch)
    (unslashed : ∀ i ∈ voters.toFinset,
      ((states epochs).validators.data[i.toNat]?).map (·.slashed) = some false)
    -- Assume the voters signed no slashable pair among old votes.
    --
    -- Assume each old vote of a voter has a source at most the justified epoch at the end.
    --
    -- The leak does not give this: a vote from a branch that justified a later epoch breaks it.
    {old : Set (ValidatorIndex × AttestationData)}
    (safe : ∀ i ∈ voters.toFinset, ¬SlashableIn old i)
    (fresh : ∀ i ∈ voters.toFinset, ∀ data, (i, data) ∈ old →
      data.source.epoch ≤ (states epochs).currentJustifiedCheckpoint.epoch ∧
        data.target.epoch ≤ getCurrentEpoch (states epochs))
    -- Assume every slot of the next two epochs but the last of each has a later proposal.
    --
    -- With two slots or more in an epoch, the last slot of each then needs an honest proposer.
    {proposals : Set Slot} {gap : Nat}
    (proposed : ∀ slot : Slot,
      (getCurrentEpoch (states epochs)).toNat < (computeEpochAtSlot preset slot).toNat →
      (computeEpochAtSlot preset slot).toNat ≤ (getCurrentEpoch (states epochs)).toNat + 2 →
      (slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat ≠ 0 →
      ∃ proposal ∈ proposals, slot < proposal ∧
        computeEpochAtSlot preset proposal = computeEpochAtSlot preset slot ∧
        proposal.toNat ≤ slot.toNat + gap)
    -- Assume each state of an honest run from the end meets the conditions of the continuation.
    (continuation : ∀ (w : ForkedBeaconState preset)
      (run : Run config .bls ⟨fork, states epochs⟩ w),
      run.Honest config voters.toFinset payloadVote key vrfSeed signing → run.BlocksAt proposals →
      (getCurrentEpoch w.state).toNat ≤ (getCurrentEpoch (states epochs)).toNat + 2 →
        ForkContinuationConditions config voters.toFinset payloadVote key vrfSeed proposals gap
          w)
    -- Assume each removal that plausible liveness reads takes at most `bound` validators.
    (removals : ∀ epoch : Epoch, (getCurrentEpoch (states epochs)).toNat < epoch.toNat →
      epoch.toNat ≤ (getCurrentEpoch (states epochs)).toNat + 2 →
      (getActiveValidatorIndices (states epochs) epoch).length / preset.SLOTS_PER_EPOCH.toNat +
        1 ≤ bound)
    -- Assume the voters' stake covers twice the absent count times the threshold.
    --
    -- It must also cover the margin of plausible liveness and three times `removed`.
    (strong : 2 * absents.length * threshold +
        forkStakeMargin config ⟨fork, states epochs⟩
          ((getCurrentEpoch (states epochs)).toNat + 1) +
        3 * removed ≤
      stake (fun index => balanceAt (states epochs) index.toNat) voters.toFinset) :
    (∃ t < epochs, isInInactivityLeak (states t) ≠ .ok true ∨
      (states t).finalizedCheckpoint.epoch < (slotted t).finalizedCheckpoint.epoch) ∨
      ∃ (y : ForkedBeaconState preset) (run : Run config .bls ⟨fork, states epochs⟩ y),
        run.Honest config voters.toFinset payloadVote key vrfSeed signing ∧
        (∀ vote ∈ run.votes, vote.1 ∈ voters.toFinset) ∧
        y.state.finalizedCheckpoint.epoch.toNat = (getCurrentEpoch (states epochs)).toNat + 1 ∧
        (states epochs).currentJustifiedCheckpoint.epoch < y.state.finalizedCheckpoint.epoch ∧
        ∀ i ∈ voters.toFinset, ¬SlashableIn (old ∪ run.votes) i := by
  refine (twoThirdsMargin_of_leakRun altair apart bands biasPos quotientPos compounding aligned
    run covered removedLe strong).imp_right fun held => ?_
  exact plausible_liveness_beacon_fork valid safety caps aligned roots periodFits increment scaled
    incrementLe inclusion committeesPositive lookahead shared genesis altair late gloasRoots guard
    voterActive unslashed (fun epoch after upTo excluded _ few => held excluded
      (few.trans (removals epoch after upTo))) safe fresh proposed continuation

end EthLib.Consensus
