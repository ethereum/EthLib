module

public import EthLib.Consensus.Proofs.LivenessBlock
public import EthLib.Consensus.Proofs.LivenessVotes
public import EthLib.Consensus.Proofs.SlotCommitteeStake
import EthLib.Consensus.Proofs.Accessors
import EthLib.Consensus.Proofs.Containers.State
import EthLib.Consensus.Proofs.PlausibleLivenessSteps
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.Chain
import EthLib.Consensus.Proofs.Transition.ChainRoots
import EthLib.Consensus.Proofs.Transition.FfgSlotSteps

/-!
# Proofs: plausible liveness of the beacon chain, from Altair until PQ

Take a state reached from a genesis state, in some epoch.

Honest validators with two thirds of the stake and a margin can extend the chain from it.

This is Theorem 2 of Casper FFG on the beacon chain.

From PQ, a PQ form of the committee bounds gives the shuffle room and committees of a state.

The paper is [arXiv 1710.09437v4](https://arxiv.org/abs/1710.09437v4).
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Models Serialization.Ssz DirectSafety DirectSafety.Apriori

variable {preset : Preset} {config : Config}

variable {signing : XmssSigning}

/-- The conditions on a state of the continuation. -/
structure ContinuationConditions (config : Config) (honest : Finset ValidatorIndex)
    (payloadVote : Slot → UInt64) (key : ValidatorIndex → Signatures.SecretKey)
    (vrfSeed : ValidatorIndex → Bytes32)
    (proposals : Set Slot) (gap : Nat)
    (w : ForkedBeaconState preset) : Prop where
  /-- The state is before Gloas, since the bounds on the drift of the stake stop before Gloas. -/
  beforeGloas : w.fork < .glamsterdam
  /-- The slot step from the state succeeds. -/
  slot : ∃ next, advanceSlotAcross config .bls w = .ok next
  /-- The active validators times the committees of the current epoch fit in 64 bits. -/
  shuffleRoom : (getActiveValidatorIndices w.state (getCurrentEpoch w.state)).length *
    ((getCommitteeCountPerSlot config w.state (getCurrentEpoch w.state)).toNat *
      preset.SLOTS_PER_EPOCH.toNat) < 2 ^ 64
  /-- The committees of each slot of the current epoch have values. -/
  committees : ∀ slot : Slot, computeEpochAtSlot preset slot = getCurrentEpoch w.state →
    ∃ committees : List (Array ValidatorIndex), (List.range
        (getCommitteeCountPerSlot config w.state (getCurrentEpoch w.state)).toNat).mapM
      (fun position => getBeaconCommittee config w.state slot position.toUInt64) = .ok committees
  /-- At a slot of a proposal after the latest block header, the proposer is honest.

  There the state meets the conditions of its honest proposal, for some budget. -/
  propose : w.state.slot ∈ proposals → w.state.latestBlockHeader.slot < w.state.slot →
    ∃ (budget scoreBound : Nat) (proposer : ValidatorIndex),
      getBeaconProposerIndex w.state = .ok proposer ∧ proposer ∈ honest ∧
        ProposalConditions config .bls honest payloadVote key vrfSeed budget scoreBound gap
          w.state proposer

/-- The conditions on a state of the continuation, at every fork before PQ. -/
structure ForkContinuationConditions (config : Config) (honest : Finset ValidatorIndex)
    (payloadVote : Slot → UInt64) (key : ValidatorIndex → Signatures.SecretKey)
    (vrfSeed : ValidatorIndex → Bytes32)
    (proposals : Set Slot) (gap : Nat)
    (w : ForkedBeaconState preset) : Prop where
  /-- The state is before PQ.

  At PQ an honest block needs the leanXMSS and STARK assumptions, which the proposal does not state.
  -/
  beforePq : w.fork < .pq
  /-- Assume that from Gloas the registry has at most `2^40` keys.

  Then no index carries the flag of a builder index. -/
  room : .glamsterdam ≤ w.fork → w.state.validators.data.size ≤ 2 ^ 40
  /-- The slot step from the state succeeds. -/
  slot : ∃ next, advanceSlotAcross config .bls w = .ok next
  /-- The active validators times the committees of the current epoch fit in 64 bits. -/
  shuffleRoom : (getActiveValidatorIndices w.state (getCurrentEpoch w.state)).length *
    ((getCommitteeCountPerSlot config w.state (getCurrentEpoch w.state)).toNat *
      preset.SLOTS_PER_EPOCH.toNat) < 2 ^ 64
  /-- The committees of each slot of the current epoch have values. -/
  committees : ∀ slot : Slot, computeEpochAtSlot preset slot = getCurrentEpoch w.state →
    ∃ committees : List (Array ValidatorIndex), (List.range
        (getCommitteeCountPerSlot config w.state (getCurrentEpoch w.state)).toNat).mapM
      (fun position => getBeaconCommittee config w.state slot position.toUInt64) = .ok committees
  /-- At a slot of a proposal after the latest block header, the proposer is honest.

  There the state meets the conditions of its honest proposal, for some budget. -/
  propose : w.state.slot ∈ proposals → w.state.latestBlockHeader.slot < w.state.slot →
    ∃ (budget scoreBound : Nat) (proposer : ValidatorIndex),
      getBeaconProposerIndex w.state = .ok proposer ∧ proposer ∈ honest ∧
        ProposalConditions config .bls honest payloadVote key vrfSeed budget scoreBound gap
          w.state proposer

/-- The conditions of a state before Gloas are its conditions at every fork. -/
theorem ContinuationConditions.toFork {honest : Finset ValidatorIndex}
    {payloadVote : Slot → UInt64} {key : ValidatorIndex → Signatures.SecretKey}
    {vrfSeed : ValidatorIndex → Bytes32}
    {proposals : Set Slot} {gap : Nat} {w : ForkedBeaconState preset}
    (conditions : ContinuationConditions config honest payloadVote key vrfSeed proposals gap w) :
    ForkContinuationConditions config honest payloadVote key vrfSeed proposals gap w :=
  ⟨Nat.lt_trans conditions.beforeGloas (by decide),
    fun gloas => absurd gloas (Nat.not_le_of_lt conditions.beforeGloas), conditions.slot,
    conditions.shuffleRoom, conditions.committees, conditions.propose⟩

/-- The bounds on the preset that let every committee of a state with at most `2^40` keys read.

Unlike the bounds of the committee windows, they bound the epoch of the latest slot, not time.

The committee bound counts `2^40` keys, not the registry limit, so it serves from Gloas too. -/
structure Preset.ContinuationCommitteesFit (preset : Preset) : Prop where
  /-- The epoch of the latest slot, plus the history of mixes, fits in 64 bits. -/
  seeds : (2 ^ 64 - 1) / preset.SLOTS_PER_EPOCH.toNat +
    preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64
  /-- `2^40` keys plus one, times a bound on the committees of an epoch, fit in 64 bits. -/
  committeeRoom : (2 ^ 40 + 1) * (preset.MAX_COMMITTEES_PER_SLOT.toNat + 1) *
    preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64
  /-- The registry limit is at most `2^40`. -/
  registry : preset.VALIDATOR_REGISTRY_LIMIT.toNat ≤ 2 ^ 40
  /-- The shuffle has at most 256 rounds, so each round number fits in one byte.

  The Phase 0 beacon chain specification encodes it so, §Helpers, Misc. -/
  rounds : preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256

/-- The committees of mainnet fit. -/
theorem Preset.continuationCommitteesFit_mainnet : Preset.mainnet.ContinuationCommitteesFit := by
  constructor <;> decide

/-- The committees of minimal fit. -/
theorem Preset.continuationCommitteesFit_minimal : Preset.minimal.ContinuationCommitteesFit := by
  constructor <;> decide

/-- Preset bounds under which each PQ committee of a state with at most `2^40` keys has a value.

They are the bounds before PQ, with the PQ limit on the committees of a slot.

They leave out the registry limit, since the registry type has no limit from Gloas.

The cap of `2^40` keys on the state is then a hypothesis of its own. -/
structure Preset.PqContinuationCommitteesFit (preset : Preset) : Prop where
  /-- The epoch of the latest slot, plus the history of mixes, fits in 64 bits. -/
  seeds : (2 ^ 64 - 1) / preset.SLOTS_PER_EPOCH.toNat +
    preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64
  /-- `2^40` keys plus one, times a bound on the PQ committees of an epoch, fit in 64 bits. -/
  committeeRoom : (2 ^ 40 + 1) * (preset.MAX_COMMITTEES_PER_SLOT_PQ.toNat + 1) *
    preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64
  /-- The shuffle has at most 256 rounds, so each round number fits in one byte.

  The Phase 0 beacon chain specification encodes it so, §Helpers, Misc. -/
  rounds : preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256

/-- The PQ committees of mainnet fit. -/
theorem Preset.pqContinuationCommitteesFit_mainnet :
    Preset.mainnet.PqContinuationCommitteesFit := by
  constructor <;> decide

/-- The PQ committees of minimal fit. -/
theorem Preset.pqContinuationCommitteesFit_minimal :
    Preset.minimal.PqContinuationCommitteesFit := by
  constructor <;> decide

/-- Before PQ, with at most `2^40` keys, the keys plus one times a bound on the committees fit. -/
private theorem committeeRoom_of_size_le {fork : Base.Fork} (state : BeaconState preset fork)
    (fit : preset.ContinuationCommitteesFit) (before : fork < .pq)
    (few : state.validators.data.size ≤ 2 ^ 40) :
    (state.validators.data.size + 1) * ((maxCommitteesPerSlot preset fork).toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 := by
  have notPq : ¬.pq ≤ fork := Nat.not_le_of_lt before
  simp only [maxCommitteesPerSlot, notPq, ↓reduceIte]
  exact Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.succ_le_succ few))) fit.committeeRoom

/-- With at most `2^40` keys, the active validators times the committees of the epoch fit. -/
theorem shuffleRoom_of_size_le (valid : config.CommitteeCountsValid preset) {fork : Base.Fork}
    (state : BeaconState preset fork)
    -- Assume the committee bounds hold; one fits `2^40` keys times the committees in 64 bits.
    (fit : preset.ContinuationCommitteesFit) (before : fork < .pq)
    -- Assume the registry has at most `2^40` keys.
    (few : state.validators.data.size ≤ 2 ^ 40) :
    -- The active validators times the committees of the current epoch fit in 64 bits.
    (getActiveValidatorIndices state (getCurrentEpoch state)).length *
      ((getCommitteeCountPerSlot config state (getCurrentEpoch state)).toNat *
        preset.SLOTS_PER_EPOCH.toNat) < 2 ^ 64 :=
  (committeeCount_fits valid _ (committeeRoom_of_size_le state fit before few)).2

/-- With at most `2^40` keys and room for the committees, every committee of the epoch has a value.

The room is that of the keys plus one times a bound on the committees of the epoch, in 64 bits. -/
private theorem committees_of_committeeRoom (valid : config.CommitteeCountsValid preset)
    {fork : Base.Fork} (state : BeaconState preset fork)
    -- Assume the preset meets the parameters of accountable safety.
    (parameters : DirectSafety.Parameters preset)
    -- Assume the epoch of the latest slot, plus the history of mixes, fits in 64 bits.
    (seeds : (2 ^ 64 - 1) / preset.SLOTS_PER_EPOCH.toNat +
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    -- Assume the shuffle has at most 256 rounds.
    (rounds : preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256)
    -- Assume the registry has at most `2^40` keys.
    (few : state.validators.data.size ≤ 2 ^ 40)
    -- Assume the keys plus one times a bound on the committees of the epoch fit in 64 bits.
    (committeeRoom : (state.validators.data.size + 1) *
      ((maxCommitteesPerSlot preset fork).toNat + 1) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64) :
    -- The facts below hold for every slot in the current epoch.
    ∀ slot : Slot, computeEpochAtSlot preset slot = getCurrentEpoch state →
      -- The committees of the slot, one for each committee index of a slot, have values.
      ∃ committees : List (Array ValidatorIndex), (List.range
          (getCommitteeCountPerSlot config state (getCurrentEpoch state)).toNat).mapM
        (fun position => getBeaconCommittee config state slot position.toUInt64) =
          .ok committees := by
  intro slot epochEq
  -- The epoch of a slot is at most that of the latest slot, so its seed fits.
  have seedRoom : (computeEpochAtSlot preset slot).toNat +
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64 := by
    have epochLe : (computeEpochAtSlot preset slot).toNat ≤
        (2 ^ 64 - 1) / preset.SLOTS_PER_EPOCH.toNat := by
      simp only [computeEpochAtSlot, UInt64.toNat_div]
      exact Nat.div_le_div_right (by have := slot.toNat_lt; omega)
    omega
  -- The seed lookahead of accountable safety is shorter than the history of mixes.
  have lookahead : preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat := by
    have := parameters.lookahead
    omega
  rw [← epochEq]
  exact getBeaconCommittees_exists valid seedRoom lookahead few rounds
    committeeRoom parameters.slots

/-- With at most `2^40` keys, every committee of each slot of the current epoch has a value. -/
theorem committees_of_size_le (valid : config.CommitteeCountsValid preset) {fork : Base.Fork}
    (state : BeaconState preset fork)
    -- Assume the preset meets the parameters of accountable safety.
    (parameters : DirectSafety.Parameters preset)
    -- Assume the preset meets the committee bounds.
    (fit : preset.ContinuationCommitteesFit)
    -- Assume the state is before PQ.
    (before : fork < .pq)
    -- Assume the registry has at most `2^40` keys.
    (few : state.validators.data.size ≤ 2 ^ 40) :
    -- The facts below hold for every slot in the current epoch.
    ∀ slot : Slot, computeEpochAtSlot preset slot = getCurrentEpoch state →
      -- The committees of the slot, one for each committee index of a slot, have values.
      ∃ committees : List (Array ValidatorIndex), (List.range
          (getCommitteeCountPerSlot config state (getCurrentEpoch state)).toNat).mapM
        (fun position => getBeaconCommittee config state slot position.toUInt64) =
          .ok committees :=
  committees_of_committeeRoom valid state parameters fit.seeds fit.rounds few
    (committeeRoom_of_size_le state fit before few)

/-- From PQ, with at most `2^40` keys, the keys plus one times a bound on the committees fit. -/
private theorem committeeRoom_of_size_le_of_pq {fork : Base.Fork} (state : BeaconState preset fork)
    (fit : preset.PqContinuationCommitteesFit) (pq : .pq ≤ fork)
    (few : state.validators.data.size ≤ 2 ^ 40) :
    (state.validators.data.size + 1) * ((maxCommitteesPerSlot preset fork).toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 := by
  simp only [maxCommitteesPerSlot, pq, ↓reduceIte]
  exact Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.succ_le_succ few))) fit.committeeRoom

/-- From PQ, with at most `2^40` keys, the active validators times the committees fit. -/
theorem shuffleRoom_of_size_le_of_pq (valid : config.CommitteeCountsValid preset) {fork : Base.Fork}
    (state : BeaconState preset fork)
    -- Assume the preset meets the PQ committee bounds.
    (fit : preset.PqContinuationCommitteesFit)
    -- Assume the state is at PQ or later.
    (pq : .pq ≤ fork)
    -- Assume the registry has at most `2^40` keys.
    (few : state.validators.data.size ≤ 2 ^ 40) :
    -- The active validators times the committees of the current epoch fit in 64 bits.
    (getActiveValidatorIndices state (getCurrentEpoch state)).length *
      ((getCommitteeCountPerSlot config state (getCurrentEpoch state)).toNat *
        preset.SLOTS_PER_EPOCH.toNat) < 2 ^ 64 :=
  (committeeCount_fits valid _ (committeeRoom_of_size_le_of_pq state fit pq few)).2

/-- From PQ, with at most `2^40` keys, every committee of each slot of the epoch has a value. -/
theorem committees_of_size_le_of_pq (valid : config.CommitteeCountsValid preset) {fork : Base.Fork}
    (state : BeaconState preset fork)
    -- Assume the preset meets the parameters of accountable safety.
    (parameters : DirectSafety.Parameters preset)
    -- Assume the preset meets the PQ committee bounds.
    (fit : preset.PqContinuationCommitteesFit)
    -- Assume the state is at PQ or later.
    (pq : .pq ≤ fork)
    -- Assume the registry has at most `2^40` keys.
    (few : state.validators.data.size ≤ 2 ^ 40) :
    -- The facts below hold for every slot in the current epoch.
    ∀ slot : Slot, computeEpochAtSlot preset slot = getCurrentEpoch state →
      -- The committees of the slot, one for each committee index of a slot, have values.
      ∃ committees : List (Array ValidatorIndex), (List.range
          (getCommitteeCountPerSlot config state (getCurrentEpoch state)).toNat).mapM
        (fun position => getBeaconCommittee config state slot position.toUInt64) =
          .ok committees :=
  committees_of_committeeRoom valid state parameters fit.seeds fit.rounds few
    (committeeRoom_of_size_le_of_pq state fit pq few)

/-- The bounds on the preset that let a count of active validators bound every committee.

The parameters of accountable safety give neither. -/
structure Preset.CommitteeSizesFit (preset : Preset) : Prop where
  /-- The target size of a committee is not zero. -/
  target : 0 < preset.TARGET_COMMITTEE_SIZE.toNat
  /-- Twice the target size of a committee is at most the largest size. -/
  twice : 2 * preset.TARGET_COMMITTEE_SIZE.toNat ≤ preset.MAX_VALIDATORS_PER_COMMITTEE.toNat

/-- The committee sizes of mainnet fit. -/
theorem Preset.committeeSizesFit_mainnet : Preset.mainnet.CommitteeSizesFit := by
  constructor <;> decide

/-- The committee sizes of minimal fit. -/
theorem Preset.committeeSizesFit_minimal : Preset.minimal.CommitteeSizesFit := by
  constructor <;> decide

/-- With few active validators, no committee of the current epoch exceeds the largest size. -/
theorem committeeSizes_of_length_le {fork : Base.Fork} (state : BeaconState preset fork)
    -- Assume the preset meets the committee size bounds.
    (fit : preset.CommitteeSizesFit) (before : fork < .pq)
    -- Assume few validators are active in the current epoch.
    (few : (getActiveValidatorIndices state (getCurrentEpoch state)).length ≤
      -- The bound is `SLOTS_PER_EPOCH * MAX_COMMITTEES_PER_SLOT * MAX_VALIDATORS_PER_COMMITTEE`.
      preset.SLOTS_PER_EPOCH.toNat * preset.MAX_COMMITTEES_PER_SLOT.toNat *
        preset.MAX_VALIDATORS_PER_COMMITTEE.toNat) :
    -- The facts below hold for every slot, committee index and committee.
    ∀ (slot : Slot) (index : CommitteeIndex) committee,
      -- The slot is in the current epoch.
      computeEpochAtSlot preset slot = getCurrentEpoch state →
      -- The index is less than the count of committees of a slot in the current epoch.
      index < getCommitteeCountPerSlot config state (getCurrentEpoch state) →
      -- The committee at that slot and index is `committee`.
      getBeaconCommittee config state slot index = .ok committee →
        -- The committee has at most `MAX_VALIDATORS_PER_COMMITTEE` members.
        committee.size ≤ preset.MAX_VALIDATORS_PER_COMMITTEE.toNat :=
  fun _ _ _ epochEq _ computed =>
    size_le_of_getBeaconCommittee_of_length_le before
      fit.target fit.twice (epochEq ▸ few) computed

/-- From PQ with no list of counts, few active validators keep every committee within size. -/
theorem committeeSizes_of_length_le_of_pq {fork : Base.Fork} (state : BeaconState preset fork)
    -- Assume the preset meets the committee size bounds.
    (fit : preset.CommitteeSizesFit)
    -- Assume the fork is PQ or later.
    (pq : .pq ≤ fork)
    -- Assume no list of committee counts is configured.
    (empty : config.X_COMMITTEE_COUNTS = [])
    -- Assume few validators are active in the current epoch.
    (few : (getActiveValidatorIndices state (getCurrentEpoch state)).length ≤
      preset.SLOTS_PER_EPOCH.toNat * config.X_MAX_COMMITTEE_COUNT_PER_SLOT.toNat *
        preset.MAX_VALIDATORS_PER_COMMITTEE.toNat) :
    -- The facts below hold for every slot, committee index and committee.
    ∀ (slot : Slot) (index : CommitteeIndex) committee,
      -- The slot is in the current epoch.
      computeEpochAtSlot preset slot = getCurrentEpoch state →
      -- The index is less than the count of committees of a slot in the current epoch.
      index < getCommitteeCountPerSlot config state (getCurrentEpoch state) →
      -- The committee at that slot and index is `committee`.
      getBeaconCommittee config state slot index = .ok committee →
        -- The committee has at most `MAX_VALIDATORS_PER_COMMITTEE` members.
        committee.size ≤ preset.MAX_VALIDATORS_PER_COMMITTEE.toNat :=
  fun _ _ _ epochEq _ computed =>
    size_le_of_getBeaconCommittee_of_length_le_of_pq pq empty
      fit.target fit.twice (epochEq ▸ few) computed

/-- From PQ with a list of counts, committees fit the largest size for few active validators.

Few means at most the listed count of the epoch times its slots and the largest size. -/
theorem committeeSizes_of_rotation {fork : Base.Fork} {first : UInt64}
    {rest : List UInt64} (state : BeaconState preset fork)
    -- Assume the fork is PQ or later.
    (pq : .pq ≤ fork)
    -- Assume the configured list of counts is nonempty.
    (listed : config.X_COMMITTEE_COUNTS = first :: rest)
    -- Assume few validators are active in the current epoch.
    (few : (getActiveValidatorIndices state (getCurrentEpoch state)).length ≤
      preset.SLOTS_PER_EPOCH.toNat *
        ((first :: rest)[(getCurrentEpoch state / 8).toNat % (rest.length + 1)]'
          (Nat.mod_lt _ (Nat.succ_pos _))).toNat *
        preset.MAX_VALIDATORS_PER_COMMITTEE.toNat) :
    -- The facts below hold for every slot, committee index and committee.
    ∀ (slot : Slot) (index : CommitteeIndex) committee,
      -- The slot is in the current epoch.
      computeEpochAtSlot preset slot = getCurrentEpoch state →
      -- The index is less than the count of committees of a slot in the current epoch.
      index < getCommitteeCountPerSlot config state (getCurrentEpoch state) →
      -- The committee at that slot and index is `committee`.
      getBeaconCommittee config state slot index = .ok committee →
        -- The committee has at most `MAX_VALIDATORS_PER_COMMITTEE` members.
        committee.size ≤ preset.MAX_VALIDATORS_PER_COMMITTEE.toNat :=
  fun _ _ _ epochEq _ computed => by
    -- The list fixes the count of the epoch, whatever the state.
    refine size_le_of_getBeaconCommittee computed ?_
    rw [epochEq, getCommitteeCountPerSlot_of_rotation pq listed,
      Nat.mul_comm _ preset.SLOTS_PER_EPOCH.toNat]
    exact few

/-- The conditions on a state of the continuation other than its committees, before Gloas. -/
structure ContinuationSteps (config : Config) (honest : Finset ValidatorIndex)
    (payloadVote : Slot → UInt64)
    (key : ValidatorIndex → Signatures.SecretKey) (vrfSeed : ValidatorIndex → Bytes32)
    (proposals : Set Slot) (gap : Nat) (w : ForkedBeaconState preset) : Prop where
  /-- The state is before Gloas, since the bounds on the drift of the stake stop before Gloas. -/
  beforeGloas : w.fork < .glamsterdam
  /-- The slot step from the state succeeds. -/
  slot : ∃ next, advanceSlotAcross config .bls w = .ok next
  /-- At a slot of a proposal after the latest block header, the proposer is honest.

  There the state meets the conditions of its honest proposal, for some budget. -/
  propose : w.state.slot ∈ proposals → w.state.latestBlockHeader.slot < w.state.slot →
    ∃ (budget scoreBound : Nat) (proposer : ValidatorIndex),
      getBeaconProposerIndex w.state = .ok proposer ∧ proposer ∈ honest ∧
        ProposalConditions config .bls honest payloadVote key vrfSeed budget scoreBound gap
          w.state proposer

/-- The conditions on a state of the continuation other than its committees, before PQ. -/
structure ForkContinuationSteps (config : Config) (honest : Finset ValidatorIndex)
    (payloadVote : Slot → UInt64)
    (key : ValidatorIndex → Signatures.SecretKey) (vrfSeed : ValidatorIndex → Bytes32)
    (proposals : Set Slot) (gap : Nat) (w : ForkedBeaconState preset) : Prop where
  /-- The state is before PQ.

  At PQ an honest block needs the leanXMSS and STARK assumptions, which the proposal does not state.
  -/
  beforePq : w.fork < .pq
  /-- Assume that from Gloas the registry has at most `2^40` keys.

  Then no index carries the flag of a builder index. -/
  room : .glamsterdam ≤ w.fork → w.state.validators.data.size ≤ 2 ^ 40
  /-- The slot step from the state succeeds. -/
  slot : ∃ next, advanceSlotAcross config .bls w = .ok next
  /-- At a slot of a proposal after the latest block header, the proposer is honest.

  There the state meets the conditions of its honest proposal, for some budget. -/
  propose : w.state.slot ∈ proposals → w.state.latestBlockHeader.slot < w.state.slot →
    ∃ (budget scoreBound : Nat) (proposer : ValidatorIndex),
      getBeaconProposerIndex w.state = .ok proposer ∧ proposer ∈ honest ∧
        ProposalConditions config .bls honest payloadVote key vrfSeed budget scoreBound gap
          w.state proposer

/-- Before Gloas, the steps of a state give its conditions.

The registry type bounds its keys by the registry limit, and the preset bounds that by `2^40`. -/
theorem ContinuationSteps.toConditions (valid : config.CommitteeCountsValid preset)
    {honest : Finset ValidatorIndex}
    {payloadVote : Slot → UInt64} {key : ValidatorIndex → Signatures.SecretKey}
    {vrfSeed : ValidatorIndex → Bytes32}
    {proposals : Set Slot} {gap : Nat} {w : ForkedBeaconState preset}
    -- Assume the preset meets the parameters of accountable safety and the committee bounds.
    (parameters : DirectSafety.Parameters preset) (fit : preset.ContinuationCommitteesFit)
    (steps : ContinuationSteps config honest payloadVote key vrfSeed proposals gap w) :
    ContinuationConditions config honest payloadVote key vrfSeed proposals gap w :=
  have few := Nat.le_trans (BeaconState.registryWithinLimit_of_lt steps.beforeGloas w.state)
    fit.registry
  have before : w.fork < .pq := Nat.lt_trans steps.beforeGloas (by decide)
  ⟨steps.beforeGloas, steps.slot, shuffleRoom_of_size_le valid w.state fit before few,
    committees_of_size_le valid w.state parameters fit before few, steps.propose⟩

/-- The steps of a state give its conditions at every fork before PQ.

Before Gloas the registry type and the preset bound its keys, and from Gloas the steps assume it. -/
theorem ForkContinuationSteps.toConditions (valid : config.CommitteeCountsValid preset)
    {honest : Finset ValidatorIndex}
    {payloadVote : Slot → UInt64} {key : ValidatorIndex → Signatures.SecretKey}
    {vrfSeed : ValidatorIndex → Bytes32}
    {proposals : Set Slot} {gap : Nat} {w : ForkedBeaconState preset}
    -- Assume the preset meets the parameters of accountable safety and the committee bounds.
    (parameters : DirectSafety.Parameters preset) (fit : preset.ContinuationCommitteesFit)
    (steps : ForkContinuationSteps config honest payloadVote key vrfSeed proposals gap w) :
    ForkContinuationConditions config honest payloadVote key vrfSeed proposals gap w := by
  have few : w.state.validators.data.size ≤ 2 ^ 40 := by
    by_cases gloas : .glamsterdam ≤ w.fork
    · exact steps.room gloas
    · exact Nat.le_trans
        (BeaconState.registryWithinLimit_of_lt (Nat.lt_of_not_le gloas) w.state) fit.registry
  exact ⟨steps.beforePq, steps.room, steps.slot,
    shuffleRoom_of_size_le valid w.state fit steps.beforePq few,
    committees_of_size_le valid w.state parameters fit steps.beforePq few, steps.propose⟩

/-- An honest continuation through a later epoch, from its first state, reaches its last slot. -/
private theorem exists_epochStage
    [∀ fork, LawfulSszProjection (BeaconState preset fork)]
    [∀ fork, LawfulSszType (BeaconBlockBody preset fork)]
    [NeZero preset.SYNC_COMMITTEE_SIZE.toNat] (valid : config.CommitteeCountsValid preset)
    -- The preset meets the parameters of accountable safety.
    (parameters : DirectSafety.Parameters preset)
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
    {x s : ForkedBeaconState preset}
    -- The fork of `x` is Altair or later.
    (altair : .altair ≤ x.fork)
    {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64}
    {key : ValidatorIndex → Signatures.SecretKey}
    {vrfSeed : ValidatorIndex → Bytes32}
    {proposals : Set Slot} {gap : Nat}
    -- In the two epochs after that of `x`, every slot but the last of each has a later proposal.
    (covered : ∀ slot : Slot,
      (getCurrentEpoch x.state).toNat < (computeEpochAtSlot preset slot).toNat →
      (computeEpochAtSlot preset slot).toNat ≤ (getCurrentEpoch x.state).toNat + 2 →
      (slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat ≠ 0 →
      ∃ proposal ∈ proposals, slot < proposal ∧
        -- That proposal is in the epoch of the slot, and at most `gap` slots after it.
        computeEpochAtSlot preset proposal = computeEpochAtSlot preset slot ∧
        proposal.toNat ≤ slot.toNat + gap)
    -- Each state of an honest run from `x` through two more epochs meets the conditions.
    (continuation : ∀ (w : ForkedBeaconState preset) (run : Run config .bls x w),
      -- The run is honest, and its honest votes take the payload vote of their slot.
      run.Honest config honest payloadVote key vrfSeed signing → run.BlocksAt proposals →
      -- The epoch of `w` is at most two after that of `x`.
      (getCurrentEpoch w.state).toNat ≤ (getCurrentEpoch x.state).toNat + 2 →
        -- The state `w` meets the conditions of the continuation.
        ForkContinuationConditions config honest payloadVote key vrfSeed proposals gap w)
    -- A state of the continuation from Gloas has the block roots of two epochs.
    (gloasRoots : ∀ (w : ForkedBeaconState preset) (run : Run config .bls x w),
      run.Honest config honest payloadVote key vrfSeed signing → run.BlocksAt proposals →
      (getCurrentEpoch w.state).toNat ≤ (getCurrentEpoch x.state).toNat + 2 →
      -- The fork of `w` is Gloas or later.
      .glamsterdam ≤ w.fork →
        -- The block roots reach back two epochs.
        2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- A run from `x` reaches the first state `s`.
    (pre : Run config .bls x s) (honestPre : pre.Honest config honest payloadVote key vrfSeed
        signing)
    -- The run has blocks only at the slots of proposals.
    (blocksPre : pre.BlocksAt proposals)
    -- The epoch of `s` is after that of `x`.
    (low : (getCurrentEpoch x.state).toNat < (getCurrentEpoch s.state).toNat)
    -- The epoch of `s` is at most two after that of `x`.
    (high : (getCurrentEpoch s.state).toNat ≤ (getCurrentEpoch x.state).toNat + 2)
    -- The state `s` is at the first slot of its epoch.
    (first : s.state.slot.toNat % preset.SLOTS_PER_EPOCH.toNat = 0)
    -- The slot of `s` is after its latest block header.
    (fresh : s.state.latestBlockHeader.slot < s.state.slot)
    -- The state `s` has no upgrade due.
    (notDue : upgradeDue config s = false) :
    -- A run from `s` reaches a state `z`.
    ∃ (z : ForkedBeaconState preset) (run : Run config .bls s z),
      run.Honest config honest payloadVote key vrfSeed signing ∧ run.BlocksAt proposals ∧
      -- The fork of `z` is that of `s`.
      z.fork = s.fork ∧
      -- The epoch of `z` is that of `s`.
      getCurrentEpoch z.state = getCurrentEpoch s.state ∧
      -- The state `z` is at the last slot of its epoch.
      (z.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 ∧
      -- The latest block header of `z` is at or before its slot.
      z.state.latestBlockHeader.slot ≤ z.state.slot ∧
      -- The current justified checkpoint of `z` is that of `s`.
      z.state.currentJustifiedCheckpoint = s.state.currentJustifiedCheckpoint ∧
      -- The justification bits of `z` are those of `s`.
      z.state.justificationBits = s.state.justificationBits ∧
      -- In `z`, each honest member of a committee of a slot but the last has the target flag.
      VotesGathered config honest z.state := by
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by
    have := roots.twoSlots
    omega
  have altairS : .altair ≤ s.fork := Nat.le_trans altair (fork_le_of_chainSteps pre.chainSteps)
  -- The conditions of the continuation give the slot steps and the honest blocks of the epoch.
  refine exists_epochContinuation (gap := gap) positive parameters.lookahead altairS first fresh
    ?_ ?_ ?_
  · -- Each slot step of the epoch is a slot step of a continuation from `x`.
    intro w run honestRun blocksRun same
    exact (continuation w (pre.append run) (honestPre.append honestRun)
      (blocksPre.append blocksRun) (by rw [same]; exact high)).slot
  · intro slot epoch notLast
    have epochNat := congrArg UInt64.toNat epoch
    obtain ⟨proposal, member, after, sameEpoch, within⟩ :=
      covered slot (by omega) (by omega) notLast
    exact ⟨proposal, member, after, sameEpoch.trans epoch, within⟩
  · -- At a slot of a proposal the honest proposer builds its block, with no upgrade due.
    intro fork w run honestRun blocksRun same proposed fresh'
    have within : (getCurrentEpoch w).toNat ≤ (getCurrentEpoch x.state).toNat + 2 := by
      rw [same]
      exact high
    have conditions := continuation ⟨fork, w⟩ (pre.append run) (honestPre.append honestRun)
      (blocksPre.append blocksRun) within
    obtain ⟨budget, scoreBound, proposer, proposerOk, honestProposer, proposal⟩ :=
      conditions.propose proposed fresh'
    have altairW : .altair ≤ fork :=
      Nat.le_trans altair (fork_le_of_chainSteps (pre.append run).chainSteps)
    exact exists_honestBlock_gathersVotes valid (checks := .bls)
      (blsChecked := fun _ => ⟨rfl, rfl⟩) altairW conditions.beforePq parameters.lookahead
      periodFits roots
      (gloasRoots ⟨fork, w⟩ (pre.append run) (honestPre.append honestRun)
        (blocksPre.append blocksRun) within) increment scaled
      incrementLe inclusion committeesPositive
      proposerOk honestProposer fresh' (run.notDue_of_fresh notDue fresh') proposal

/-- Plausible liveness of the beacon chain, from Altair, with the Gloas flag. -/
theorem plausible_liveness_beaconWith
    [∀ fork, LawfulSszProjection (BeaconState preset fork)]
    [∀ fork, LawfulSszType (BeaconBlockBody preset fork)]
    [NeZero preset.SYNC_COMMITTEE_SIZE.toNat] (valid : config.CommitteeCountsValid preset)
    -- The preset meets the parameters of accountable safety.
    (parameters : DirectSafety.Parameters preset)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- Each largest effective balance of the preset is a whole number of increments.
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
    -- `MAX_SEED_LOOKAHEAD` is at least two, so the activity of `e + 1` and `e + 2` is fixed at `x`.
    (lookahead : 2 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- A run from a genesis state `g` reaches `x`.
    {g x : ForkedBeaconState preset} (shared : Run config .bls g x)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := .bls) g)
    -- The fork of `x` is Altair or later.
    (altair : .altair ≤ x.fork)
    -- The current epoch `e` of `x` is past the first.
    (late : 1 ≤ (getCurrentEpoch x.state).toNat)
    -- The Gloas flag selects whether the guard and the margin take the churns of Gloas.
    (gloas : Bool)
    -- With the flag on, the block roots reach back two epochs.
    (gloasRoots : gloas = true →
      2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The guard of the a priori drift holds at `x` through `e + 2`.
    (guard : aprioriGuardAtWith config gloas x ((getCurrentEpoch x.state).toNat + 1))
    {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64}
    {key : ValidatorIndex → Signatures.SecretKey}
    {vrfSeed : ValidatorIndex → Bytes32}
    -- The honest validators are active at `x` in `e`, `e + 1` and `e + 2`.
    (active : ∀ i ∈ honest, ∀ epoch : Epoch,
      epoch.toNat ≤ (getCurrentEpoch x.state).toNat + 2 →
      (getCurrentEpoch x.state).toNat ≤ epoch.toNat →
        i ∈ getActiveValidatorIndices x.state epoch)
    -- The honest validators are in the registry of `x`, and not slashed.
    (unslashed : ∀ i ∈ honest,
      (x.state.validators.data[i.toNat]?).map (·.slashed) = some false)
    -- In `e + 1` or `e + 2`, the rest holds for each active set of at most a slot's share plus one.
    (margin : ∀ epoch : Epoch, (getCurrentEpoch x.state).toNat < epoch.toNat →
      epoch.toNat ≤ (getCurrentEpoch x.state).toNat + 2 →
      ∀ excluded ⊆ (getActiveValidatorIndices x.state epoch).toFinset,
        excluded.card ≤ (getActiveValidatorIndices x.state epoch).length /
          preset.SLOTS_PER_EPOCH.toNat + 1 →
        -- Thrice the honest stake outside the set covers twice the active stake plus the margin.
        2 * stake (fun i => balanceAt x.state i.toNat)
            (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).toFinset +
          stakeMarginWith config gloas x ((getCurrentEpoch x.state).toNat + 1) ≤
        3 * stake (fun i => balanceAt x.state i.toNat) (honest \ excluded))
    {old : Set (ValidatorIndex × AttestationData)}
    -- Each honest validator signed no slashable pair among old votes.
    (safe : ∀ i ∈ honest, ¬SlashableIn old i)
    -- Each old vote of an honest validator has a source at most the justified epoch at `x`.
    (fresh : ∀ i ∈ honest, ∀ data, (i, data) ∈ old →
      data.source.epoch ≤ x.state.currentJustifiedCheckpoint.epoch ∧
        -- Its target is at most `e`.
        data.target.epoch ≤ getCurrentEpoch x.state)
    {proposals : Set Slot} {gap : Nat}
    -- Every slot of `e + 1` and `e + 2` but the last of each has a proposal after it in its epoch.
    (covered : ∀ slot : Slot,
      (getCurrentEpoch x.state).toNat < (computeEpochAtSlot preset slot).toNat →
      (computeEpochAtSlot preset slot).toNat ≤ (getCurrentEpoch x.state).toNat + 2 →
      (slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat ≠ 0 →
      ∃ proposal ∈ proposals, slot < proposal ∧
        computeEpochAtSlot preset proposal = computeEpochAtSlot preset slot ∧
        -- That proposal is at most `gap` slots after the slot.
        proposal.toNat ≤ slot.toNat + gap)
    -- Each state of an honest run from `x` up to `e + 2` meets the conditions of the continuation.
    -- The run has blocks only at the slots of proposals.
    (continuation : ∀ (w : ForkedBeaconState preset) (run : Run config .bls x w),
      -- The run is honest, and its honest votes take the payload vote of their slot.
      run.Honest config honest payloadVote key vrfSeed signing → run.BlocksAt proposals →
      -- The epoch of `w` is at most `e + 2`.
      (getCurrentEpoch w.state).toNat ≤ (getCurrentEpoch x.state).toNat + 2 →
        -- The state `w` meets the conditions of the continuation.
        ForkContinuationConditions config honest payloadVote key vrfSeed proposals gap w)
    -- With the flag off, each state of the continuation up to `e + 2` is before Gloas.
    (flag : gloas = false → ∀ (w : ForkedBeaconState preset) (run : Run config .bls x w),
      run.Honest config honest payloadVote key vrfSeed signing → run.BlocksAt proposals →
      (getCurrentEpoch w.state).toNat ≤ (getCurrentEpoch x.state).toNat + 2 →
        -- The state `w` is before Gloas.
        w.fork < .glamsterdam) :
    -- Then a run from `x` reaches a state `y`.
    ∃ (y : ForkedBeaconState preset) (run : Run config .bls x y),
      run.Honest config honest payloadVote key vrfSeed signing ∧ (∀ vote ∈ run.votes, vote.1 ∈
        honest) ∧
      -- The finalized epoch at `y` is `e + 1`.
      y.state.finalizedCheckpoint.epoch.toNat = (getCurrentEpoch x.state).toNat + 1 ∧
      -- The finalized epoch at `y` is above the current justified epoch at `x`.
      x.state.currentJustifiedCheckpoint.epoch < y.state.finalizedCheckpoint.epoch ∧
      -- No honest validator is slashable among the old votes and the votes of the run.
      ∀ i ∈ honest, ¬SlashableIn (old ∪ run.votes) i := by
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by
    have := roots.twoSlots
    omega
  have invariantX := Run.invariant (Genesis.invariant genesis) shared
  -- A state of the continuation from Gloas has the flag on, so the block roots reach far enough.
  have rootsOf : ∀ (w : ForkedBeaconState preset) (run : Run config .bls x w),
      run.Honest config honest payloadVote key vrfSeed signing → run.BlocksAt proposals →
      (getCurrentEpoch w.state).toNat ≤ (getCurrentEpoch x.state).toNat + 2 →
      .glamsterdam ≤ w.fork →
        2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat := by
    intro w run honestRun blocksRun within later
    cases on : gloas
    · exact absurd later (Nat.not_le_of_lt (flag on w run honestRun blocksRun within))
    · exact gloasRoots on
  -- The extension runs to the end of the epoch, then through two more epochs.
  -- Empty slots lead from `x` to the first slot of the next epoch.
  obtain ⟨s1, r1, honest1, none1, epoch1, first1, fresh1⟩ :=
    exists_slotsContinuation (honest := honest) (key := key) (vrfSeed := vrfSeed) positive
      (headerSlot_le_of_run genesis shared) fun w run none same =>
        (continuation w run (run.honest_of_blockCount none) (run.blocksAt_of_blockCount none)
          (by rw [same]; omega)).slot
  have blocks1 : r1.BlocksAt proposals := r1.blocksAt_of_blockCount none1
  have notDue1 : upgradeDue config s1 = false := by
    refine r1.notDue_of_moved (fun same => ?_) fresh1
    have := congrArg UInt64.toNat same
    omega
  -- In each of the two epochs, honest proposers carry the honest votes of every slot but the last.
  -- The first epoch of the continuation gathers its votes.
  obtain ⟨z1, q1, honestQ1, blocksQ1, forkZ1, epochZ1, lastZ1, behindZ1, justifiedZ1, bitsZ1,
      gatheredZ1⟩ :=
    exists_epochStage valid parameters roots periodFits increment scaled incrementLe inclusion
      committeesPositive altair covered continuation rootsOf r1 honest1 blocks1 (by omega)
      (by omega) first1 fresh1 notDue1
  have epochZ1Nat : (getCurrentEpoch z1.state).toNat = (getCurrentEpoch x.state).toNat + 1 := by
    rw [epochZ1, epoch1]
  have conditions1 := continuation z1 (r1.append q1) (honest1.append honestQ1)
    (blocks1.append blocksQ1) (by omega)
  -- The slot step out of its last slot starts the second epoch.
  obtain ⟨s2, ok1⟩ := conditions1.slot
  obtain ⟨header2, moved2⟩ := headerSlot_of_advanceSlotAcross ok1
  have fresh2 : s2.state.latestBlockHeader.slot < s2.state.slot := by
    rw [header2, UInt64.lt_iff_toNat_lt, moved2]
    have := UInt64.le_iff_toNat_le.mp behindZ1
    omega
  have first2 : s2.state.slot.toNat % preset.SLOTS_PER_EPOCH.toNat = 0 := by
    rw [moved2]
    exact lastZ1
  have epoch2 : (getCurrentEpoch s2.state).toNat = (getCurrentEpoch x.state).toNat + 2 := by
    rw [getCurrentEpoch_toNat, moved2, Nat.succ_div_of_dvd (Nat.dvd_of_mod_eq_zero lastZ1),
      ← getCurrentEpoch_toNat, epochZ1Nat]
  have honest2 : (r1.append (q1.snoc (.slot ok1))).Honest config honest payloadVote key vrfSeed
      signing :=
    honest1.append (Run.Honest.snoc (step := .slot ok1) honestQ1 trivial)
  have blocks2 : (r1.append (q1.snoc (.slot ok1))).BlocksAt proposals :=
    blocks1.append (blocksQ1.snoc (step := .slot ok1) trivial)
  -- The second epoch of the continuation gathers its votes.
  obtain ⟨z2, q2, honestQ2, blocksQ2, forkZ2, epochZ2, lastZ2, behindZ2, justifiedZ2, bitsZ2,
      gatheredZ2⟩ :=
    exists_epochStage valid parameters roots periodFits increment scaled incrementLe inclusion
      committeesPositive altair covered continuation rootsOf (r1.append (q1.snoc (.slot ok1)))
      honest2 blocks2 (by omega) (by omega) first2 fresh2 ((Step.slot ok1).notDue_of_fresh fresh2)
  have epochZ2Nat : (getCurrentEpoch z2.state).toNat = (getCurrentEpoch x.state).toNat + 2 := by
    rw [epochZ2, epoch2]
  let tail := (q1.snoc (.slot ok1)).append q2
  have honestTail : tail.Honest config honest payloadVote key vrfSeed signing :=
    Run.Honest.append (Run.Honest.snoc (step := .slot ok1) honestQ1 trivial) honestQ2
  have honest3 : (r1.append tail).Honest config honest payloadVote key vrfSeed signing :=
    honest1.append honestTail
  have blocks3 : (r1.append tail).BlocksAt proposals :=
    blocks1.append (Run.BlocksAt.append (blocksQ1.snoc (step := .slot ok1) trivial) blocksQ2)
  have conditions2 := continuation z2 (r1.append tail) honest3 blocks3 (by omega)
  obtain ⟨y, ok2⟩ := conditions2.slot
  -- The tests at the ends of the two epochs count the honest validators outside the last slots.
  have altairZ1 : .altair ≤ z1.fork :=
    Nat.le_trans altair (fork_le_of_chainSteps (r1.append q1).chainSteps)
  have altairZ2 : .altair ≤ z2.fork :=
    Nat.le_trans altair (fork_le_of_chainSteps (r1.append tail).chainSteps)
  -- The margin keeps their stake at two thirds of the active stake at both ends.
  obtain ⟨counted1, counted1Ok, quorum1⟩ :=
    exists_counted_quorumWith valid shared (r1.append q1) genesis parameters caps aligned roots
      lookahead gloas (fun off => flag off z1 (r1.append q1) (honest1.append honestQ1)
        (blocks1.append blocksQ1) (by omega)) conditions1.beforePq conditions1.room
      guard (honest1.append honestQ1) active unslashed margin altairZ1
      (by omega) (by omega) lastZ1 conditions1.shuffleRoom
      (conditions1.committees z1.state.slot rfl) gatheredZ1
  obtain ⟨counted2, counted2Ok, quorum2⟩ :=
    exists_counted_quorumWith valid shared (r1.append tail) genesis parameters caps aligned roots
      lookahead gloas (fun off => flag off z2 (r1.append tail) honest3 blocks3 (by omega))
      conditions2.beforePq conditions2.room guard honest3 active unslashed margin altairZ2
      (by omega) (by omega) lastZ2 conditions2.shuffleRoom
      (conditions2.committees z2.state.slot rfl) gatheredZ2
  have lateZ1 : GENESIS_EPOCH + 1 < getCurrentEpoch z1.state := by
    rw [UInt64.lt_iff_toNat_lt, epochZ1Nat]
    have one : (GENESIS_EPOCH + 1 : Epoch).toNat = 1 := rfl
    omega
  -- So the two epochs are justified, and the first is finalized.
  obtain ⟨-, finalizedEpoch, -⟩ := advanceSlotAcross_finalizesTwoEpochs altairZ1 altairZ2 ok1
    lastZ1 lateZ1 counted1Ok quorum1
    justifiedZ2 bitsZ2 (by omega) ok2 lastZ2 counted2Ok quorum2
  -- The votes of the run are those of its honest blocks, all after the empty slots.
  have votesOf : ∀ {vote}, vote ∈ ((r1.append tail).snoc (.slot ok2)).votes →
      vote ∈ (r1.append tail).votes ∧ vote ∈ tail.votes := fun member =>
    ⟨Run.mem_votes_of_snocSlot member,
      Run.mem_votes_of_append none1 (Run.mem_votes_of_snocSlot member)⟩
  have invariant1 := Run.invariant invariantX r1
  -- Before each step of the run the active validators times the committees fit in 64 bits.
  have room : ∀ (before after : ForkedBeaconState preset)
      (step : Step config .bls before after), (r1.append tail).Contains step →
      (getActiveValidatorIndices before.state (getCurrentEpoch before.state)).length *
        ((getCommitteeCountPerSlot config before.state (getCurrentEpoch before.state)).toNat *
          preset.SLOTS_PER_EPOCH.toNat) < 2 ^ 64 := by
    intro before after step member
    obtain ⟨pre, post, split⟩ := (r1.append tail).contains_split step member
    have inside : ∀ {u v : ForkedBeaconState preset} {other : Step config .bls u v},
        pre.Contains other → (r1.append tail).Contains other := by
      intro _ _ other contained
      rw [split]
      exact (Run.contains_append _ post other).mpr (.inl (.earlier contained step))
    have later := UInt64.le_iff_toNat_le.mp
      (currentEpoch_le_of_chainSteps ((Run.nil.snoc step).append post).chainSteps)
    exact (continuation before pre (fun other contained => honest3 other (inside contained))
      (fun other contained => blocks3 other (inside contained)) (by omega)).shuffleRoom
  refine ⟨y, (r1.append tail).snoc (.slot ok2), honest3.snoc (step := .slot ok2) trivial,
    fun vote member => (honest3.vote_fresh invariantX (votesOf member).1).1, ?_, ?_, ?_⟩
  · -- The finalized epoch is the first epoch of the continuation.
    rw [finalizedEpoch, epochZ1Nat]
  · -- The finalized epoch is the first epoch of the continuation, past the justified one at `x`.
    have settled := invariantX.settled
    unfold JustifiedSettled at settled
    have previous := getPreviousEpoch_le x.state
    rw [finalizedEpoch, UInt64.lt_iff_toNat_lt, epochZ1Nat]
    have := UInt64.le_iff_toNat_le.mp (UInt64.le_trans settled previous)
    omega
  · -- The honest validators vote once in each epoch, from the justified source of that epoch.
    -- New votes have a fresh source and a target from the first epoch of the continuation on.
    -- So none of them becomes slashable.
    intro i member
    refine not_slashableIn_union_of_fresh (source := x.state.currentJustifiedCheckpoint.epoch)
      (target := getCurrentEpoch s1.state) (safe i member) (fun data old => ?_)
      (fun data new => ?_) (fun data1 data2 one two same => ?_)
      (fun data1 data2 one two before => ?_)
    · obtain ⟨source, target⟩ := fresh i member data old
      refine ⟨source, ?_⟩
      rw [UInt64.lt_iff_toNat_lt, epoch1]
      have := UInt64.le_iff_toNat_le.mp target
      omega
    · exact ⟨(honest3.vote_fresh invariantX (votesOf new).1).2.1,
        (honestTail.vote_fresh invariant1 (votesOf new).2).2.2⟩
    · exact honest3.vote_eq parameters.lookahead room (votesOf one).1 (votesOf two).1 same
    · exact honest3.source_le invariantX (votesOf one).1 (votesOf two).1 before

/-- Plausible liveness of the beacon chain, from Altair until Gloas. -/
theorem plausible_liveness_beacon
    [∀ fork, LawfulSszProjection (BeaconState preset fork)]
    [∀ fork, LawfulSszType (BeaconBlockBody preset fork)]
    [NeZero preset.SYNC_COMMITTEE_SIZE.toNat] (valid : config.CommitteeCountsValid preset)
    -- The preset meets the parameters of accountable safety.
    (parameters : DirectSafety.Parameters preset)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- Each largest effective balance of the preset is a whole number of increments.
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
    -- `MAX_SEED_LOOKAHEAD` is at least two, so the activity of `e + 1` and `e + 2` is fixed at `x`.
    (lookahead : 2 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- A run from a genesis state `g` reaches `x`.
    {g x : ForkedBeaconState preset} (shared : Run config .bls g x)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := .bls) g)
    -- The fork of `x` is Altair or later.
    (altair : .altair ≤ x.fork)
    -- The current epoch `e` of `x` is past the first.
    (late : 1 ≤ (getCurrentEpoch x.state).toNat)
    -- The guard of the a priori drift holds at `x` through `e + 2`.
    (guard : aprioriGuardAt config x ((getCurrentEpoch x.state).toNat + 1))
    -- The payload vote of each slot plays no part before Gloas.
    {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64}
    {key : ValidatorIndex → Signatures.SecretKey}
    {vrfSeed : ValidatorIndex → Bytes32}
    -- The honest validators are active at `x` in `e`, `e + 1` and `e + 2`.
    (active : ∀ i ∈ honest, ∀ epoch : Epoch,
      epoch.toNat ≤ (getCurrentEpoch x.state).toNat + 2 →
      (getCurrentEpoch x.state).toNat ≤ epoch.toNat →
        i ∈ getActiveValidatorIndices x.state epoch)
    -- The honest validators are in the registry of `x`, and not slashed.
    (unslashed : ∀ i ∈ honest,
      (x.state.validators.data[i.toNat]?).map (·.slashed) = some false)
    -- In `e + 1` or `e + 2`, the rest holds for each active set of at most a slot's share plus one.
    (margin : ∀ epoch : Epoch, (getCurrentEpoch x.state).toNat < epoch.toNat →
      epoch.toNat ≤ (getCurrentEpoch x.state).toNat + 2 →
      ∀ excluded ⊆ (getActiveValidatorIndices x.state epoch).toFinset,
        excluded.card ≤ (getActiveValidatorIndices x.state epoch).length /
          preset.SLOTS_PER_EPOCH.toNat + 1 →
        -- Thrice the honest stake outside the set covers twice the active stake plus the margin.
        2 * stake (fun i => balanceAt x.state i.toNat)
            (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).toFinset +
          stakeMargin config x ((getCurrentEpoch x.state).toNat + 1) ≤
        3 * stake (fun i => balanceAt x.state i.toNat) (honest \ excluded))
    {old : Set (ValidatorIndex × AttestationData)}
    -- Each honest validator signed no slashable pair among old votes.
    (safe : ∀ i ∈ honest, ¬SlashableIn old i)
    -- Each old vote of an honest validator has a source at most the justified epoch at `x`.
    (fresh : ∀ i ∈ honest, ∀ data, (i, data) ∈ old →
      data.source.epoch ≤ x.state.currentJustifiedCheckpoint.epoch ∧
        -- Its target is at most `e`.
        data.target.epoch ≤ getCurrentEpoch x.state)
    {proposals : Set Slot} {gap : Nat}
    -- Every slot of `e + 1` and `e + 2` but the last of each has a proposal after it in its epoch.
    (covered : ∀ slot : Slot,
      (getCurrentEpoch x.state).toNat < (computeEpochAtSlot preset slot).toNat →
      (computeEpochAtSlot preset slot).toNat ≤ (getCurrentEpoch x.state).toNat + 2 →
      (slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat ≠ 0 →
      ∃ proposal ∈ proposals, slot < proposal ∧
        computeEpochAtSlot preset proposal = computeEpochAtSlot preset slot ∧
        -- That proposal is at most `gap` slots after the slot.
        proposal.toNat ≤ slot.toNat + gap)
    -- Each state of an honest run from `x` up to `e + 2` meets the conditions of the continuation.
    (continuation : ∀ (w : ForkedBeaconState preset) (run : Run config .bls x w),
      -- The run is honest, and its honest votes take the payload vote of their slot.
      run.Honest config honest payloadVote key vrfSeed signing → run.BlocksAt proposals →
      -- The epoch of `w` is at most `e + 2`.
      (getCurrentEpoch w.state).toNat ≤ (getCurrentEpoch x.state).toNat + 2 →
        -- The state `w` meets the conditions of the continuation, which include being before Gloas.
        ContinuationConditions config honest payloadVote key vrfSeed proposals gap w) :
    -- Then a run from `x` reaches a state `y`.
    ∃ (y : ForkedBeaconState preset) (run : Run config .bls x y),
      run.Honest config honest payloadVote key vrfSeed signing ∧ (∀ vote ∈ run.votes, vote.1 ∈
        honest) ∧
      -- The finalized epoch at `y` is `e + 1`.
      y.state.finalizedCheckpoint.epoch.toNat = (getCurrentEpoch x.state).toNat + 1 ∧
      -- The finalized epoch at `y` is above the current justified epoch at `x`.
      x.state.currentJustifiedCheckpoint.epoch < y.state.finalizedCheckpoint.epoch ∧
      -- No honest validator is slashable among the old votes and the votes of the run.
      ∀ i ∈ honest, ¬SlashableIn (old ∪ run.votes) i :=
  plausible_liveness_beaconWith valid parameters caps aligned roots periodFits increment scaled
    incrementLe inclusion committeesPositive lookahead shared genesis altair late false
    (fun on => absurd on Bool.false_ne_true) guard active unslashed margin safe fresh covered
    (fun w run honestRun blocksRun within => (continuation w run honestRun blocksRun within).toFork)
    (fun _ w run honestRun blocksRun within =>
      (continuation w run honestRun blocksRun within).beforeGloas)

/-- Plausible liveness of the beacon chain, from Altair, at every fork. -/
theorem plausible_liveness_beacon_fork
    [∀ fork, LawfulSszProjection (BeaconState preset fork)]
    [∀ fork, LawfulSszType (BeaconBlockBody preset fork)]
    [NeZero preset.SYNC_COMMITTEE_SIZE.toNat] (valid : config.CommitteeCountsValid preset)
    -- The preset meets the parameters of accountable safety.
    (parameters : DirectSafety.Parameters preset)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- Each largest effective balance of the preset is a whole number of increments.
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
    -- `MAX_SEED_LOOKAHEAD` is at least two, so the activity of `e + 1` and `e + 2` is fixed at `x`.
    (lookahead : 2 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- A run from a genesis state `g` reaches `x`.
    {g x : ForkedBeaconState preset} (shared : Run config .bls g x)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := .bls) g)
    -- The fork of `x` is Altair or later.
    (altair : .altair ≤ x.fork)
    -- The current epoch `e` of `x` is past the first.
    (late : 1 ≤ (getCurrentEpoch x.state).toNat)
    -- When the window reaches Gloas, the block roots reach back two epochs.
    (gloasRoots : reachesGloas config x ((getCurrentEpoch x.state).toNat + 1) = true →
      2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The guard of the a priori drift holds at `x` through `e + 2`.
    (guard : forkGuardAt config x ((getCurrentEpoch x.state).toNat + 1))
    {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64}
    {key : ValidatorIndex → Signatures.SecretKey}
    {vrfSeed : ValidatorIndex → Bytes32}
    -- The honest validators are active at `x` in `e`, `e + 1` and `e + 2`.
    (active : ∀ i ∈ honest, ∀ epoch : Epoch,
      epoch.toNat ≤ (getCurrentEpoch x.state).toNat + 2 →
      (getCurrentEpoch x.state).toNat ≤ epoch.toNat →
        i ∈ getActiveValidatorIndices x.state epoch)
    -- The honest validators are in the registry of `x`, and not slashed.
    (unslashed : ∀ i ∈ honest,
      (x.state.validators.data[i.toNat]?).map (·.slashed) = some false)
    -- In `e + 1` or `e + 2`, the rest holds for each active set of at most a slot's share plus one.
    (margin : ∀ epoch : Epoch, (getCurrentEpoch x.state).toNat < epoch.toNat →
      epoch.toNat ≤ (getCurrentEpoch x.state).toNat + 2 →
      ∀ excluded ⊆ (getActiveValidatorIndices x.state epoch).toFinset,
        excluded.card ≤ (getActiveValidatorIndices x.state epoch).length /
          preset.SLOTS_PER_EPOCH.toNat + 1 →
        -- Thrice the honest stake outside the set covers twice the active stake plus the margin.
        2 * stake (fun i => balanceAt x.state i.toNat)
            (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).toFinset +
          -- The margin takes the churns of Gloas when the window through `e + 2` reaches Gloas.
          forkStakeMargin config x ((getCurrentEpoch x.state).toNat + 1) ≤
        3 * stake (fun i => balanceAt x.state i.toNat) (honest \ excluded))
    {old : Set (ValidatorIndex × AttestationData)}
    -- Each honest validator signed no slashable pair among old votes.
    (safe : ∀ i ∈ honest, ¬SlashableIn old i)
    -- Each old vote of an honest validator has a source at most the justified epoch at `x`.
    (fresh : ∀ i ∈ honest, ∀ data, (i, data) ∈ old →
      data.source.epoch ≤ x.state.currentJustifiedCheckpoint.epoch ∧
        -- Its target is at most `e`.
        data.target.epoch ≤ getCurrentEpoch x.state)
    {proposals : Set Slot} {gap : Nat}
    -- Every slot of `e + 1` and `e + 2` but the last of each has a proposal after it in its epoch.
    (covered : ∀ slot : Slot,
      (getCurrentEpoch x.state).toNat < (computeEpochAtSlot preset slot).toNat →
      (computeEpochAtSlot preset slot).toNat ≤ (getCurrentEpoch x.state).toNat + 2 →
      (slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat ≠ 0 →
      ∃ proposal ∈ proposals, slot < proposal ∧
        computeEpochAtSlot preset proposal = computeEpochAtSlot preset slot ∧
        -- That proposal is at most `gap` slots after the slot.
        proposal.toNat ≤ slot.toNat + gap)
    -- Each state of an honest run from `x` up to `e + 2` meets the conditions of the continuation.
    -- The run has blocks only at the slots of proposals.
    (continuation : ∀ (w : ForkedBeaconState preset) (run : Run config .bls x w),
      -- The run is honest, and its honest votes take the payload vote of their slot.
      run.Honest config honest payloadVote key vrfSeed signing → run.BlocksAt proposals →
      -- The epoch of `w` is at most `e + 2`.
      (getCurrentEpoch w.state).toNat ≤ (getCurrentEpoch x.state).toNat + 2 →
        -- The state `w` meets the conditions of the continuation.
        ForkContinuationConditions config honest payloadVote key vrfSeed proposals gap w) :
    -- Then a run from `x` reaches a state `y`.
    ∃ (y : ForkedBeaconState preset) (run : Run config .bls x y),
      run.Honest config honest payloadVote key vrfSeed signing ∧ (∀ vote ∈ run.votes, vote.1 ∈
        honest) ∧
      -- The finalized epoch at `y` is `e + 1`.
      y.state.finalizedCheckpoint.epoch.toNat = (getCurrentEpoch x.state).toNat + 1 ∧
      -- The finalized epoch at `y` is above the current justified epoch at `x`.
      x.state.currentJustifiedCheckpoint.epoch < y.state.finalizedCheckpoint.epoch ∧
      -- No honest validator is slashable among the old votes and the votes of the run.
      ∀ i ∈ honest, ¬SlashableIn (old ∪ run.votes) i :=
  plausible_liveness_beaconWith valid parameters caps aligned roots periodFits increment scaled
    incrementLe inclusion committeesPositive lookahead shared genesis altair late _ gloasRoots
    guard active unslashed margin safe fresh covered continuation
    (fun off _ run _ _ within => fork_lt_glamsterdam_of_not_reachesGloas run within off)

/-- Plausible liveness from Altair before Gloas, with the committee conditions from the preset. -/
theorem plausible_liveness_beacon_of_steps
    [∀ fork, LawfulSszProjection (BeaconState preset fork)]
    [∀ fork, LawfulSszType (BeaconBlockBody preset fork)]
    [NeZero preset.SYNC_COMMITTEE_SIZE.toNat] (valid : config.CommitteeCountsValid preset)
    -- The preset meets the parameters of accountable safety.
    (parameters : DirectSafety.Parameters preset)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- Each largest effective balance of the preset is a whole number of increments.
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
    -- `MAX_SEED_LOOKAHEAD` is at least two, so the activity of `e + 1` and `e + 2` is fixed at `x`.
    (lookahead : 2 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- A run from a genesis state `g` reaches `x`.
    {g x : ForkedBeaconState preset} (shared : Run config .bls g x)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := .bls) g)
    -- The fork of `x` is Altair or later.
    (altair : .altair ≤ x.fork)
    -- The current epoch `e` of `x` is past the first.
    (late : 1 ≤ (getCurrentEpoch x.state).toNat)
    -- The guard of the a priori drift holds at `x` through `e + 2`.
    (guard : aprioriGuardAt config x ((getCurrentEpoch x.state).toNat + 1))
    {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64}
    {key : ValidatorIndex → Signatures.SecretKey}
    {vrfSeed : ValidatorIndex → Bytes32}
    -- The honest validators are active at `x` in `e`, `e + 1` and `e + 2`.
    (active : ∀ i ∈ honest, ∀ epoch : Epoch,
      epoch.toNat ≤ (getCurrentEpoch x.state).toNat + 2 →
      (getCurrentEpoch x.state).toNat ≤ epoch.toNat →
        i ∈ getActiveValidatorIndices x.state epoch)
    -- The honest validators are in the registry of `x`, and not slashed.
    (unslashed : ∀ i ∈ honest,
      (x.state.validators.data[i.toNat]?).map (·.slashed) = some false)
    -- In `e + 1` or `e + 2`, the rest holds for each active set of at most a slot's share plus one.
    (margin : ∀ epoch : Epoch, (getCurrentEpoch x.state).toNat < epoch.toNat →
      epoch.toNat ≤ (getCurrentEpoch x.state).toNat + 2 →
      ∀ excluded ⊆ (getActiveValidatorIndices x.state epoch).toFinset,
        excluded.card ≤ (getActiveValidatorIndices x.state epoch).length /
          preset.SLOTS_PER_EPOCH.toNat + 1 →
        -- Thrice the honest stake outside the set covers twice the active stake plus the margin.
        2 * stake (fun i => balanceAt x.state i.toNat)
            (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).toFinset +
          stakeMargin config x ((getCurrentEpoch x.state).toNat + 1) ≤
        3 * stake (fun i => balanceAt x.state i.toNat) (honest \ excluded))
    {old : Set (ValidatorIndex × AttestationData)}
    -- Each honest validator signed no slashable pair among old votes.
    (safe : ∀ i ∈ honest, ¬SlashableIn old i)
    -- Each old vote of an honest validator has a source at most the justified epoch at `x`.
    (fresh : ∀ i ∈ honest, ∀ data, (i, data) ∈ old →
      data.source.epoch ≤ x.state.currentJustifiedCheckpoint.epoch ∧
        -- Its target is at most `e`.
        data.target.epoch ≤ getCurrentEpoch x.state)
    {proposals : Set Slot} {gap : Nat}
    -- Every slot of `e + 1` and `e + 2` but the last of each has a proposal after it in its epoch.
    (covered : ∀ slot : Slot,
      (getCurrentEpoch x.state).toNat < (computeEpochAtSlot preset slot).toNat →
      (computeEpochAtSlot preset slot).toNat ≤ (getCurrentEpoch x.state).toNat + 2 →
      (slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat ≠ 0 →
      ∃ proposal ∈ proposals, slot < proposal ∧
        computeEpochAtSlot preset proposal = computeEpochAtSlot preset slot ∧
        -- That proposal is at most `gap` slots after the slot.
        proposal.toNat ≤ slot.toNat + gap)
    -- Assume the committees of a state with at most `2^40` keys read.
    (fit : preset.ContinuationCommitteesFit)
    -- Assume each state of an honest run from `x` up to `e + 2` meets the other conditions.
    -- The run has blocks only at the slots of proposals.
    (continuation : ∀ (w : ForkedBeaconState preset) (run : Run config .bls x w),
      run.Honest config honest payloadVote key vrfSeed signing → run.BlocksAt proposals →
      -- The epoch of `w` is at most `e + 2`.
      (getCurrentEpoch w.state).toNat ≤ (getCurrentEpoch x.state).toNat + 2 →
        -- The state `w` meets the conditions of the continuation other than its committees.
        ContinuationSteps config honest payloadVote key vrfSeed proposals gap w) :
    -- Then a run from `x` reaches a state `y`.
    ∃ (y : ForkedBeaconState preset) (run : Run config .bls x y),
      -- The run is honest, and its honest votes take the payload vote of their slot.
      run.Honest config honest payloadVote key vrfSeed signing ∧
        -- Its votes are votes of honest validators.
        (∀ vote ∈ run.votes, vote.1 ∈ honest) ∧
      -- The finalized epoch at `y` is `e + 1`.
      y.state.finalizedCheckpoint.epoch.toNat = (getCurrentEpoch x.state).toNat + 1 ∧
      -- The finalized epoch at `y` is above the current justified epoch at `x`.
      x.state.currentJustifiedCheckpoint.epoch < y.state.finalizedCheckpoint.epoch ∧
      -- No honest validator is slashable among the old votes and the votes of the run.
      ∀ i ∈ honest, ¬SlashableIn (old ∪ run.votes) i :=
  plausible_liveness_beacon valid parameters caps aligned roots periodFits increment scaled
    incrementLe inclusion committeesPositive lookahead shared genesis altair late
    guard active unslashed margin safe fresh covered
    (fun w run honestRun blocksRun within =>
      (continuation w run honestRun blocksRun within).toConditions valid parameters fit)

/-- Plausible liveness from Altair at every fork, with the committee conditions from the preset. -/
theorem plausible_liveness_beacon_fork_of_steps
    [∀ fork, LawfulSszProjection (BeaconState preset fork)]
    [∀ fork, LawfulSszType (BeaconBlockBody preset fork)]
    [NeZero preset.SYNC_COMMITTEE_SIZE.toNat] (valid : config.CommitteeCountsValid preset)
    -- The preset meets the parameters of accountable safety.
    (parameters : DirectSafety.Parameters preset)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- Each largest effective balance of the preset is a whole number of increments.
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
    -- `MAX_SEED_LOOKAHEAD` is at least two, so the activity of `e + 1` and `e + 2` is fixed at `x`.
    (lookahead : 2 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- A run from a genesis state `g` reaches `x`.
    {g x : ForkedBeaconState preset} (shared : Run config .bls g x)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := .bls) g)
    -- The fork of `x` is Altair or later.
    (altair : .altair ≤ x.fork)
    -- The current epoch `e` of `x` is past the first.
    (late : 1 ≤ (getCurrentEpoch x.state).toNat)
    -- When the window reaches Gloas, the block roots reach back two epochs.
    (gloasRoots : reachesGloas config x ((getCurrentEpoch x.state).toNat + 1) = true →
      2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The guard of the a priori drift holds at `x` through `e + 2`.
    (guard : forkGuardAt config x ((getCurrentEpoch x.state).toNat + 1))
    {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64}
    {key : ValidatorIndex → Signatures.SecretKey}
    {vrfSeed : ValidatorIndex → Bytes32}
    -- The honest validators are active at `x` in `e`, `e + 1` and `e + 2`.
    (active : ∀ i ∈ honest, ∀ epoch : Epoch,
      epoch.toNat ≤ (getCurrentEpoch x.state).toNat + 2 →
      (getCurrentEpoch x.state).toNat ≤ epoch.toNat →
        i ∈ getActiveValidatorIndices x.state epoch)
    -- The honest validators are in the registry of `x`, and not slashed.
    (unslashed : ∀ i ∈ honest,
      (x.state.validators.data[i.toNat]?).map (·.slashed) = some false)
    -- In `e + 1` or `e + 2`, the rest holds for each active set of at most a slot's share plus one.
    (margin : ∀ epoch : Epoch, (getCurrentEpoch x.state).toNat < epoch.toNat →
      epoch.toNat ≤ (getCurrentEpoch x.state).toNat + 2 →
      ∀ excluded ⊆ (getActiveValidatorIndices x.state epoch).toFinset,
        excluded.card ≤ (getActiveValidatorIndices x.state epoch).length /
          preset.SLOTS_PER_EPOCH.toNat + 1 →
        -- Thrice the honest stake outside the set covers twice the active stake plus the margin.
        2 * stake (fun i => balanceAt x.state i.toNat)
            (getActiveValidatorIndices x.state (getCurrentEpoch x.state)).toFinset +
          -- The margin takes the churns of Gloas when the window through `e + 2` reaches Gloas.
          forkStakeMargin config x ((getCurrentEpoch x.state).toNat + 1) ≤
        3 * stake (fun i => balanceAt x.state i.toNat) (honest \ excluded))
    {old : Set (ValidatorIndex × AttestationData)}
    -- Each honest validator signed no slashable pair among old votes.
    (safe : ∀ i ∈ honest, ¬SlashableIn old i)
    -- Each old vote of an honest validator has a source at most the justified epoch at `x`.
    (fresh : ∀ i ∈ honest, ∀ data, (i, data) ∈ old →
      data.source.epoch ≤ x.state.currentJustifiedCheckpoint.epoch ∧
        -- Its target is at most `e`.
        data.target.epoch ≤ getCurrentEpoch x.state)
    {proposals : Set Slot} {gap : Nat}
    -- Every slot of `e + 1` and `e + 2` but the last of each has a proposal after it in its epoch.
    (covered : ∀ slot : Slot,
      (getCurrentEpoch x.state).toNat < (computeEpochAtSlot preset slot).toNat →
      (computeEpochAtSlot preset slot).toNat ≤ (getCurrentEpoch x.state).toNat + 2 →
      (slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat ≠ 0 →
      ∃ proposal ∈ proposals, slot < proposal ∧
        computeEpochAtSlot preset proposal = computeEpochAtSlot preset slot ∧
        -- That proposal is at most `gap` slots after the slot.
        proposal.toNat ≤ slot.toNat + gap)
    -- Assume the committees of a state with at most `2^40` keys read.
    (fit : preset.ContinuationCommitteesFit)
    -- Assume each state of an honest run from `x` up to `e + 2` meets the other conditions.
    -- The run has blocks only at the slots of proposals.
    (continuation : ∀ (w : ForkedBeaconState preset) (run : Run config .bls x w),
      run.Honest config honest payloadVote key vrfSeed signing → run.BlocksAt proposals →
      -- The epoch of `w` is at most `e + 2`.
      (getCurrentEpoch w.state).toNat ≤ (getCurrentEpoch x.state).toNat + 2 →
        -- The state `w` meets the other conditions, among them at most `2^40` keys from Gloas.
        ForkContinuationSteps config honest payloadVote key vrfSeed proposals gap w) :
    -- Then a run from `x` reaches a state `y`.
    ∃ (y : ForkedBeaconState preset) (run : Run config .bls x y),
      -- The run is honest, and its honest votes take the payload vote of their slot.
      run.Honest config honest payloadVote key vrfSeed signing ∧
        -- Its votes are votes of honest validators.
        (∀ vote ∈ run.votes, vote.1 ∈ honest) ∧
      -- The finalized epoch at `y` is `e + 1`.
      y.state.finalizedCheckpoint.epoch.toNat = (getCurrentEpoch x.state).toNat + 1 ∧
      -- The finalized epoch at `y` is above the current justified epoch at `x`.
      x.state.currentJustifiedCheckpoint.epoch < y.state.finalizedCheckpoint.epoch ∧
      -- No honest validator is slashable among the old votes and the votes of the run.
      ∀ i ∈ honest, ¬SlashableIn (old ∪ run.votes) i :=
  plausible_liveness_beacon_fork valid parameters caps aligned roots periodFits increment scaled
    incrementLe inclusion committeesPositive lookahead shared genesis altair late gloasRoots
    guard active unslashed margin safe fresh covered
    (fun w run honestRun blocksRun within =>
      (continuation w run honestRun blocksRun within).toConditions valid parameters fit)

end EthLib.Consensus
