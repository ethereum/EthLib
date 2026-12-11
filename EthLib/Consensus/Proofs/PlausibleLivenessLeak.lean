module

public import EthLib.Consensus.Proofs.PlausibleLiveness
public import EthLib.Consensus.Proofs.Transition.InactivityLeakRun

/-!
# Proofs: finality can resume after an inactivity leak

The result covers Altair to Fulu, since plausible liveness here asks for states before Gloas.

A leak lowers the effective balances of the validators that do not vote.

Once it has lasted long enough, the voters hold two thirds of the active stake and a margin.

From there the honest voters can finalize the next epoch, as plausible liveness shows.

Otherwise some epoch of the run stops leaking or raises the finalized epoch.

The leak does not supply the other premises of plausible liveness, and two of them can fail.

Each earlier vote of a voter must have a source at most the justified epoch at the end.

A vote from a branch that justifies a later epoch breaks this.

The last slot of each of the next two epochs must have an honest proposer.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Models Serialization.Ssz DirectSafety DirectSafety.Apriori

variable {preset : Preset} {fork : Base.Fork} {config : Config}

/-- **Finality can resume after a leak.**

Assume a long enough leak run, from Altair to Fulu, in which the voters keep voting.

Assume its voters, as the honest set, meet the other assumptions of plausible liveness.

Then some state of the run does not leak, or finality rises during it.

Otherwise an honest run from its end finalizes the next epoch, and no voter is slashable. -/
theorem finality_after_leakRun
    [∀ f, LawfulSszType (BeaconState preset f)]
    [∀ f, LawfulSszType (BeaconBlockBody preset f)]
    [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
    -- The mixes must span more than the seed lookahead plus two epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The increment must be positive and at most the upward band, as on mainnet.
    (bands : preset.IncrementWithinUpwardBand)
    -- The score bias and the penalty quotient must be positive.
    (biasPos : 0 < config.INACTIVITY_SCORE_BIAS.toNat)
    (quotientPos : 0 < (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat)
    -- The activation balance is at most the compounding cap.
    --
    -- The caps of the preset are whole numbers of increments.
    (compounding : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    {states slotted : Nat → BeaconState preset fork} {epochs threshold start : Nat}
    {voters : List ValidatorIndex} {absents : List Nat} {removed bound : Nat}
    {keys : Nat → Cryptography.Bls.BLSPubkey}
    -- The run visits a state before each of its epoch transitions.
    --
    -- The slot that leaves each such state ends an epoch, and leads to a second state.
    (ends : ∀ t < epochs, ((states t).slot + 1) % preset.SLOTS_PER_EPOCH = 0)
    (epochSlot : ∀ t < epochs, advanceSlot config .bls (states t) = .ok (slotted t))
    -- Steps that credit nothing to any absent validator then lead to the next visited state.
    (quiet : ∀ j ∈ absents, ∀ t < epochs,
      Relation.ReflTransGen (QuietStep config .bls j (keys j)) (slotted t) (states (t + 1)))
    -- The registry stays within its limit, up to the final state.
    (within : ∀ t ≤ epochs, (states t).RegistryWithinLimit)
    -- No pending deposit carries the key of one, and no pending consolidation targets one.
    (unnamed : ∀ j ∈ absents, ∀ t < epochs, ∀ electra : .pectra ≤ fork,
      ∀ deposit ∈ ((states t).pendingDeposits electra).data, deposit.pubkey ≠ keys j)
    (untargeted : ∀ t < epochs, ∀ electra : .pectra ≤ fork,
      ∀ consolidation ∈ ((states t).pendingConsolidations electra).data,
        consolidation.targetIndex.toNat ∉ absents)
    -- While the effective balance of one is above the threshold, it is eligible.
    --
    -- It then misses the target.
    (absent : ∀ j ∈ absents, ∀ t < epochs, ∀ validator,
      (states t).validators.data[j]? = some validator →
        threshold < validator.effectiveBalance.toNat →
        isEligibleValidator (getPreviousEpoch (states t)) validator = .ok true ∧
          ∀ flags, ((states t).previousEpochParticipation altair).data[j]? = some flags →
            hasFlag flags TIMELY_TARGET_FLAG_INDEX = false)
    -- Each one is in the registry at the start, with its key and a balance at most a common limit.
    --
    -- At the start its effective balance is a whole number of increments.
    --
    -- At the start its balance is at most its effective balance plus the upward band.
    --
    -- Otherwise its effective balance is at least its cap.
    (started : ∀ j ∈ absents, ∃ validator balance,
      (states 0).validators.data[j]? = some validator ∧ validator.pubkey = keys j ∧
      (states 0).balances.data[j]? = some balance ∧
      validator.effectiveBalance % preset.EFFECTIVE_BALANCE_INCREMENT = 0 ∧
      (balance.toNat ≤ validator.effectiveBalance.toNat + preset.upwardBand ∨
        maxEffectiveBalanceAtFork preset fork validator ≤ validator.effectiveBalance) ∧
      balance.toNat ≤ start)
    -- The threshold is a whole number of increments.
    --
    -- With an increment, the threshold exceeds the downward band.
    (thresholdAligned : threshold % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0)
    (wide : preset.downwardBand < threshold + preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- The run lasts at least the number of epochs of the trace bound, from that common limit.
    (long : leakEpochs (threshold + preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
      config.INACTIVITY_SCORE_BIAS.toNat
      (config.INACTIVITY_SCORE_BIAS.toNat *
        (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat)
      (start + preset.downwardBand + 1 -
        (threshold + preset.EFFECTIVE_BALANCE_INCREMENT.toNat)) ≤ epochs)
    -- Assume each active validator of the final state is a voter or an absent validator.
    (covered : ∀ j (inside : j < (states epochs).validators.data.size),
      isActiveValidator (states epochs).validators.data[j] (getCurrentEpoch (states epochs)) =
        true → j.toUInt64 ∈ voters ∨ j ∈ absents)
    -- Assume any `bound` validators hold at most `removed` of the voters' final stake.
    (removedLe : ∀ excluded : Finset ValidatorIndex, excluded.card ≤ bound →
      Models.stake (fun index => balanceAt (states epochs) index.toNat)
        (voters.toFinset ∩ excluded) ≤ removed)
    (parameters : DirectSafety.Parameters preset) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) (roots : preset.RootsReachPreviousEpoch)
    (periodFits :
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    (incrementLe : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ preset.largestEffectiveBalance)
    (inclusion : preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat ≤ 1)
    (committeesPositive : 0 < preset.MAX_COMMITTEES_PER_SLOT)
    -- A seed lookahead of two epochs fixes the activity of `e + 1` and `e + 2` at `x`.
    (lookahead : 2 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {g : ForkedBeaconState preset} (shared : Run config .bls g ⟨fork, states epochs⟩)
    (genesis : Genesis (config := config) (checks := .bls) g)
    (late : 1 ≤ (getCurrentEpoch (states epochs)).toNat)
    (guard : aprioriGuardAt config ⟨fork, states epochs⟩
      ((getCurrentEpoch (states epochs)).toNat + 1))
    {payloadVote : Slot → UInt64}
    {key : ValidatorIndex → Signatures.SecretKey}
    (voterActive : ∀ i ∈ voters.toFinset, ∀ epoch : Epoch,
      epoch.toNat ≤ (getCurrentEpoch (states epochs)).toNat + 2 →
      (getCurrentEpoch (states epochs)).toNat ≤ epoch.toNat →
        i ∈ getActiveValidatorIndices (states epochs) epoch)
    (unslashed : ∀ i ∈ voters.toFinset,
      ((states epochs).validators.data[i.toNat]?).map (·.slashed) = some false)
    {old : Set (ValidatorIndex × AttestationData)}
    (safe : ∀ i ∈ voters.toFinset, ¬SlashableIn old i)
    (fresh : ∀ i ∈ voters.toFinset, ∀ data, (i, data) ∈ old →
      data.source.epoch ≤ (states epochs).currentJustifiedCheckpoint.epoch ∧
        data.target.epoch ≤ getCurrentEpoch (states epochs))
    {proposals : Set Slot} {gap : Nat}
    (proposed : ∀ slot : Slot,
      (getCurrentEpoch (states epochs)).toNat < (computeEpochAtSlot preset slot).toNat →
      (computeEpochAtSlot preset slot).toNat ≤ (getCurrentEpoch (states epochs)).toNat + 2 →
      (slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat ≠ 0 →
      ∃ proposal ∈ proposals, slot < proposal ∧
        computeEpochAtSlot preset proposal = computeEpochAtSlot preset slot ∧
        proposal.toNat ≤ slot.toNat + gap)
    (continuation : ∀ (w : ForkedBeaconState preset)
      (run : Run config .bls ⟨fork, states epochs⟩ w),
      run.Honest config voters.toFinset payloadVote key → run.BlocksAt proposals →
      (getCurrentEpoch w.state).toNat ≤ (getCurrentEpoch (states epochs)).toNat + 2 →
        ContinuationConditions config voters.toFinset payloadVote key proposals gap w)
    -- Assume each removal that plausible liveness reads takes at most `bound` validators.
    (removals : ∀ epoch : Epoch, (getCurrentEpoch (states epochs)).toNat < epoch.toNat →
      epoch.toNat ≤ (getCurrentEpoch (states epochs)).toNat + 2 →
      (getActiveValidatorIndices (states epochs) epoch).length / preset.SLOTS_PER_EPOCH.toNat +
        1 ≤ bound)
    -- Assume the voters' stake covers twice the absent bound, the margin and three removals.
    (strong : 2 * absents.length * threshold +
        stakeMargin config ⟨fork, states epochs⟩ ((getCurrentEpoch (states epochs)).toNat + 1) +
        3 * removed ≤
      Models.stake (fun index => balanceAt (states epochs) index.toNat) voters.toFinset) :
    (∃ t < epochs, isInInactivityLeak (states t) ≠ .ok true ∨
      (states t).finalizedCheckpoint.epoch < (slotted t).finalizedCheckpoint.epoch) ∨
      ∃ (y : ForkedBeaconState preset) (run : Run config .bls ⟨fork, states epochs⟩ y),
        run.Honest config voters.toFinset payloadVote key ∧
        (∀ vote ∈ run.votes, vote.1 ∈ voters.toFinset) ∧
        y.state.finalizedCheckpoint.epoch.toNat = (getCurrentEpoch (states epochs)).toNat + 1 ∧
        (states epochs).currentJustifiedCheckpoint.epoch < y.state.finalizedCheckpoint.epoch ∧
        ∀ i ∈ voters.toFinset, ¬SlashableIn (old ∪ run.votes) i := by
  refine (twoThirdsMargin_of_leakRun altair apart bands biasPos quotientPos compounding aligned
    ends epochSlot quiet within unnamed untargeted absent started thresholdAligned wide long covered
    removedLe strong).imp_right fun held => ?_
  exact plausible_liveness_beacon parameters caps aligned roots periodFits increment scaled
    incrementLe inclusion committeesPositive lookahead shared genesis altair late guard voterActive
    unslashed (fun epoch after upTo excluded _ few => held excluded
      (few.trans (removals epoch after upTo))) safe fresh proposed continuation

end EthLib.Consensus
