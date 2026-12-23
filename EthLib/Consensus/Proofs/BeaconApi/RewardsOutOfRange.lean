module

public import EthLib.Consensus.Proofs.BeaconApi.Rewards
public import EthLib.Consensus.Proofs.Transition.Totality.AltairWitness

/-!
# Proofs: an attestation rewards answer with the error of an amount out of range

A state built by hand, under a preset with an inactivity penalty quotient of 1, gets that error.
-/

@[expose] public section

namespace EthLib.Consensus.BeaconApi

open Base

/-- The mainnet preset with an inactivity penalty quotient of 1 at Altair. -/
def unitQuotientPreset : Preset :=
  { Preset.mainnet with INACTIVITY_PENALTY_QUOTIENT_ALTAIR := 1 }

/-- The mainnet configuration with an inactivity score bias of 1. -/
def unitBiasConfig : Config :=
  { Config.mainnet with INACTIVITY_SCORE_BIAS := 1 }

/-- The one validator of the state: the Altair witness with an effective balance of 2048 ETH. -/
def outOfRangeValidator : Validator :=
  { witnessValidator with effectiveBalance := 2048 * 10 ^ 9 }

/-- An Altair state at the last slot of epoch 1, with one validator that did not vote.

Its inactivity score is `5 * 10^6`.

Each other field that no comment describes is zero or empty. -/
def outOfRangeState : BeaconState unitQuotientPreset .altair where
  genesisTime := 0
  genesisValidatorsRoot := Vector.replicate 32 0
  -- The slot is the last one of epoch 1.
  slot := 63
  forkVersions :=
    { previousVersion := Config.mainnet.GENESIS_FORK_VERSION
      currentVersion := Config.mainnet.ALTAIR_FORK_VERSION
      epoch := 0 }
  latestBlockHeader :=
    { slot := 0
      proposerIndex := 0
      parentRoot := Vector.replicate 32 0
      stateRoot := Vector.replicate 32 0
      bodyRoot := Vector.replicate 32 0 }
  blockRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  stateRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  historicalRoots := ⟨#[], by simp⟩
  eth1Data :=
    { depositRoot := Vector.replicate 32 0, depositCount := 1, blockHash := Vector.replicate 32 0 }
  eth1DataVotes := ⟨#[], by simp⟩
  eth1DepositIndex := 1
  -- The registry holds the one validator.
  validators := .ofData #[outOfRangeValidator]
    (Serialization.Ssz.withinBound_forkLimit_none fun _ => by decide)
  -- The validator holds `10^5` ETH.
  balances := ⟨#[10 ^ 14], Serialization.Ssz.withinBound_forkLimit_none fun _ => by decide⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun before => absurd before (by decide)
  currentEpochAttestations := fun before => absurd before (by decide)
  -- No one has voted.
  previousEpochParticipation := fun _ => ⟨#[0],
    Serialization.Ssz.withinBound_forkLimit_none fun _ => by decide⟩
  currentEpochParticipation := fun _ => ⟨#[0],
    Serialization.Ssz.withinBound_forkLimit_none fun _ => by decide⟩
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := { epoch := GENESIS_EPOCH, root := Vector.replicate 32 0 }
  currentJustifiedCheckpoint := { epoch := GENESIS_EPOCH, root := Vector.replicate 32 0 }
  finalizedCheckpoint := { epoch := GENESIS_EPOCH, root := Vector.replicate 32 0 }
  -- The inactivity score of the validator.
  inactivityScores := fun _ => ⟨#[5000000],
    Serialization.Ssz.withinBound_forkLimit_none fun _ => by decide⟩
  -- Both sync committees hold the key of the validator at every seat.
  currentSyncCommittee := fun _ =>
    .of { pubkeys := Vector.replicate _ witnessKey, aggregatePubkey := witnessKey }
  nextSyncCommittee := fun _ =>
    .of { pubkeys := Vector.replicate _ witnessKey, aggregatePubkey := witnessKey }
  latestExecutionPayloadHeader := fun during => absurd during.1 (by decide)
  latestBlockHash := fun since => absurd since (by decide)
  nextWithdrawalIndex := fun since => absurd since (by decide)
  nextWithdrawalValidatorIndex := fun since => absurd since (by decide)
  historicalSummaries := fun since => absurd since (by decide)
  depositRequestsStartIndex := fun since => absurd since (by decide)
  depositBalanceToConsume := fun since => absurd since (by decide)
  exitBalanceToConsume := fun since => absurd since (by decide)
  earliestExitEpoch := fun since => absurd since (by decide)
  consolidationBalanceToConsume := fun since => absurd since (by decide)
  earliestConsolidationEpoch := fun since => absurd since (by decide)
  pendingDeposits := fun since => absurd since (by decide)
  pendingPartialWithdrawals := fun since => absurd since (by decide)
  pendingConsolidations := fun since => absurd since (by decide)
  proposerLookahead := fun since => absurd since (by decide)
  builders := fun since => absurd since (by decide)
  nextWithdrawalBuilderIndex := fun since => absurd since (by decide)
  executionPayloadAvailability := fun since => absurd since (by decide)
  builderPendingPayments := fun since => absurd since (by decide)
  builderPendingWithdrawals := fun since => absurd since (by decide)
  latestExecutionPayloadBid := fun since => absurd since (by decide)
  payloadExpectedWithdrawals := fun since => absurd since (by decide)
  ptcWindow := fun since => absurd since (by decide)

/-- The rewards fit under that preset and that configuration, as on mainnet. -/
private theorem rewardsFit_unit :
    RewardsFit unitQuotientPreset unitBiasConfig (2 ^ 57) (2 ^ 23) := by
  have root : (unitQuotientPreset.EFFECTIVE_BALANCE_INCREMENT.toNat).sqrt = 31622 :=
    (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  constructor
  · decide
  · decide
  · intro weight member
    simp only [PARTICIPATION_FLAG_WEIGHTS, List.mem_cons, List.not_mem_nil, or_false] at member
    simp only [Preset.baseRewardCeiling, root]
    rcases member with rfl | rfl | rfl <;> decide
  · simp only [Preset.rewardsCeiling, Preset.baseRewardCeiling, root]
    decide
  · decide
  · intro fork
    simp only [parameters]
    split_ifs <;> decide

/-- The state is in epoch 1. -/
private theorem outOfRange_epoch : getCurrentEpoch outOfRangeState = 1 := by
  rw [getCurrentEpoch, computeEpochAtSlot]
  rfl

/-- Under a penalty quotient and a score bias of 1, the answer for that state gets the error.

Its validator pays 2048 ETH times its score, which is above `2^63` Gwei. -/
theorem attestationRewardsResponse_outOfRangeState :
    attestationRewardsResponse unitBiasConfig outOfRangeState 0 [] = .error rewardOutOfRange := by
  have altair : Fork.altair ≤ .altair := Nat.le_refl _
  have epoch := outOfRange_epoch
  have later : getCurrentEpoch outOfRangeState ≠ GENESIS_EPOCH := by
    rw [epoch]
    decide
  have previous : getPreviousEpoch outOfRangeState = 0 := by
    rw [getPreviousEpoch, epoch]
    rfl
  have within : outOfRangeState.RegistryWithinLimit := by
    unfold BeaconState.RegistryWithinLimit
    decide
  have finalized : FinalizedSettled outOfRangeState := by
    unfold FinalizedSettled
    rw [previous]
    exact UInt64.le_refl _
  have scoresMatch : InactivityScoresMatch outOfRangeState := fun _ => rfl
  have sized : ParticipationMatches outOfRangeState := fun _ => ⟨rfl, rfl⟩
  have start : ∀ score ∈ (outOfRangeState.inactivityScores altair).data,
      score.toNat ≤ 5000000 := by
    intro score member
    change score ∈ #[(5000000 : UInt64)] at member
    rw [Array.mem_singleton] at member
    subst member
    decide
  have bias : unitBiasConfig.INACTIVITY_SCORE_BIAS.toNat = 1 := rfl
  -- Justification changes nothing in epoch 1, so the rewards read the state with its new scores.
  obtain ⟨rewarded, updated⟩ := processInactivityUpdates_total unitBiasConfig altair within
    finalized scoresMatch sized fun score member => by
      have := start score member
      omega
  have before : stateBeforeRewards unitBiasConfig outOfRangeState = .ok rewarded := by
    simp only [stateBeforeRewards, processJustificationAndFinalization_early_altair altair
      (by rw [epoch]; decide), altair, ↓reduceDIte, bind, Except.bind, updated]
  -- The new score of the validator is its old score, moved by at most the recovery rate.
  have scoreAt : ∃ score, (rewarded.inactivityScores altair).data[0]? = some score ∧
      4999983 ≤ score.toNat := by
    obtain ⟨eligible, -, kept, changed⟩ := processInactivityUpdates_scores later updated
    by_cases hit : ∀ index ∈ eligible, index.toNat ≠ 0
    · exact ⟨5000000, (kept 0 hit).trans rfl, by decide⟩
    · push Not at hit
      obtain ⟨index, member, zero⟩ := hit
      obtain ⟨hitters, leak, old, new, -, -, olds, news, value⟩ := changed index member
      rw [zero] at olds news
      obtain rfl : (5000000 : UInt64) = old := Option.some.inj olds
      have rate : unitBiasConfig.INACTIVITY_SCORE_RECOVERY_RATE.toNat = 16 := rfl
      have five : (5000000 : UInt64).toNat = 5000000 := rfl
      refine ⟨new, news, ?_⟩
      rw [value, bias, rate, five]
      split <;> split <;> omega
  have scored := processInactivityUpdates_scoreBound updated start
  have sizes := (processInactivityUpdates_sizes updated).2
  -- The other fields are those of the state.
  have frame := processInactivityUpdates_frame updated
  have validators : rewarded.validators = outOfRangeState.validators := by rw [frame]
  have balances : rewarded.balances = outOfRangeState.balances := by rw [frame]
  have slot : rewarded.slot = outOfRangeState.slot := by rw [frame]
  have checkpoint : rewarded.finalizedCheckpoint = outOfRangeState.finalizedCheckpoint := by
    rw [frame]
  have flagsBefore : rewarded.previousEpochParticipation =
      outOfRangeState.previousEpochParticipation := by rw [frame]
  have flagsNow : rewarded.currentEpochParticipation =
      outOfRangeState.currentEpochParticipation := by rw [frame]
  have epoch' : getCurrentEpoch rewarded = 1 := by
    rw [getCurrentEpoch, slot]
    exact epoch
  have later' : getCurrentEpoch rewarded ≠ GENESIS_EPOCH := by
    rw [epoch']
    decide
  have previous' : getPreviousEpoch rewarded = 0 := by
    rw [getPreviousEpoch, epoch']
    rfl
  -- So each bound of the rewards step holds.
  have within' : rewarded.RegistryWithinLimit := by
    unfold BeaconState.RegistryWithinLimit
    rw [validators]
    exact within
  have finalized' : FinalizedSettled rewarded := by
    unfold FinalizedSettled
    rw [previous', checkpoint]
    exact UInt64.le_refl _
  have sized' : ParticipationMatches rewarded := fun _ => by
    rw [flagsBefore, flagsNow, validators]
    exact ⟨rfl, rfl⟩
  have matched : BalancesMatch rewarded := by
    unfold BalancesMatch
    rw [balances, validators]
    rfl
  have positive : unitQuotientPreset.DivisorsPositive := by constructor <;> decide
  have configPositive : unitBiasConfig.DivisorsPositive := by constructor <;> decide
  have capped : ∀ validator ∈ rewarded.validators.data,
      validator.effectiveBalance.toNat ≤ unitQuotientPreset.largestEffectiveBalance := by
    intro validator member
    rw [validators] at member
    change validator ∈ #[outOfRangeValidator] at member
    rw [Array.mem_singleton] at member
    subst member
    decide
  have summed : effectiveBalanceSum rewarded ≤ 2 ^ 57 := by
    unfold effectiveBalanceSum
    rw [validators]
    decide
  have funded : ∀ balance ∈ rewarded.balances.data, balance.toNat ≤ 2 ^ 57 := by
    intro balance member
    rw [balances] at member
    change balance ∈ #[(10 ^ 14 : Gwei)] at member
    rw [Array.mem_singleton] at member
    subst member
    decide
  have one : 0 < rewarded.validators.data.size := by
    rw [validators]
    decide
  have first : rewarded.validators.data[0] = outOfRangeValidator := by
    simp only [validators]
    rfl
  obtain ⟨after, applied, -⟩ := processRewardsAndPenalties_total altair positive configPositive
    rewardsFit_unit within' matched capped summed funded
    (fun score member => by
      have := scored score member
      omega)
    finalized' (fun _ => by rw [sizes, validators]; rfl) sized'
  obtain ⟨entries, answered⟩ := attestationRewards_ok later' applied []
  obtain ⟨ideal, idealed⟩ := idealAttestationRewards_ok_of_altair altair positive.increment
    rewardsFit_unit within' capped summed finalized' sized'
  -- The answer has an entry for the validator, whose inactivity part is minus its penalty.
  have selected : (0 : ValidatorIndex) ∈ selectValidators rewarded [] :=
    mem_selectValidators.mpr (Or.inl ⟨rfl, one⟩)
  rw [← attestationRewards_indices answered, List.mem_map] at selected
  obtain ⟨entry, member, named⟩ := selected
  have parts := answered
  simp only [attestationRewards, altair, ↓reduceDIte, bind_ok_iff] at parts
  obtain ⟨⟨rewards, penalties⟩, penalized, flags, flagged, -⟩ := parts
  obtain ⟨-, -, -, -, inactive⟩ :=
    attestationRewards_parts_of_altair altair answered flagged penalized member
  rw [named] at inactive
  have value := (netDelta_ok_iff.mp inactive).2.2
  obtain ⟨matching, matchingOk, each⟩ :=
    getInactivityPenaltyDeltas_getD_of_altair altair within'.indexable penalized
  obtain ⟨eligible, eligibleOk, noReward, -, pays⟩ := each 0 one
  rw [previous', first] at eligibleOk
  obtain rfl : true = eligible := Except.ok.inj eligibleOk
  -- The validator set no flag, so it is not among those that hit the target.
  have missed : (0 : Nat).toUInt64 ∉ matching := fun hit => by
    obtain ⟨-, -, flags, read, set⟩ := mem_getUnslashedParticipatingIndices matchingOk _ hit
    rw [previous', epoch', ite_eq_right (by decide), flagsBefore] at read
    obtain rfl : (0 : ParticipationFlags) = flags := Option.some.inj read
    exact absurd set (by decide)
  obtain ⟨score, scoreRead, paid⟩ := pays rfl missed
  obtain ⟨score', scoreRead', large⟩ := scoreAt
  obtain rfl : score = score' := Option.some.inj (scoreRead.symm.trans scoreRead')
  rw [first] at paid
  change _ = 2048000000000 * score.toNat / (1 * 1) at paid
  change (rewards.getD 0 0) = 0 at noReward
  change entry.inactivity = ((rewards.getD 0 0).toNat : Int) - (penalties.getD 0 0).toNat at value
  rw [noReward, paid, UInt64.toNat_zero] at value
  -- That penalty is above `2^63`, so the entry does not fit.
  have unfit : entries.all (·.fitsInt64) = false := by
    rw [List.all_eq_false]
    refine ⟨entry, member, ?_⟩
    simp only [AttestationRewards.fitsInt64, int64Fits, Bool.and_eq_true, decide_eq_true_eq]
    omega
  exact attestationRewardsResponse_eq_rewardOutOfRange_iff.mpr
    ⟨later, previous, by decide, rewarded, ideal, entries, before, idealed, answered,
      Or.inr unfit⟩

end EthLib.Consensus.BeaconApi
