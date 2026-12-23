module

public import EthLib.Consensus.Proofs.ForkChoice.HonestVotes
public import EthLib.Consensus.Proofs.PaymentWeight
public import EthLib.Consensus.Proofs.Transition.ChainRoots
public import EthLib.Consensus.Proofs.ProposerPayment
public import EthLib.Consensus.Proofs.Transition.EffectiveKept

import EthLib.Consensus.Proofs.HonestAggregation
import EthLib.Consensus.Proofs.Transition.RandaoRun
import EthLib.Consensus.Proofs.Transition.RunKept

/-!
# Proofs: builder withhold safety

A block withheld from up-to-date honest stores at its deadline gets no honest vote of its slot.

So along a run that holds it, only dishonest committee members of the slot weigh its payment.

If their stake keeps the payment below the quorum, the end of the next epoch does not release it.

[EIP-7732] states builder withhold safety under "Fork choice"; this is its half about the votes.

The duties of honest validators follow §2 of the fast confirmation paper, [arXiv 2405.00549v4][fcr].

[EIP-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#fork-choice
[fcr]: https://arxiv.org/abs/2405.00549v4
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- An assumption: each vote of an honest validator for a root at a slot in a run was sent.

A signature of an honest validator is not forged, and it signs only by sending a message.

The index that the run reads is the validator, and a store reachable from the anchor reads the vote.

Such a vote cast before the start of the execution breaks it. -/
def HonestVotesSent {x y : ForkedBeaconState preset} (e : Execution (honestForkChoice config checks
    sources anchorState anchorBlock assignment genesisTimeMs) J) (run : Run config checks x y)
    (slot : Slot) (root : Root) : Prop :=
  ∀ u w, ∀ step : Step config checks u w, run.Contains step →
    ∀ v ∈ J, ∀ data, (v, data) ∈ step.votes → data.slot = slot → data.beaconBlockRoot = root →
      ∃ n, ∃ m ∈ (e.world n).sent, (v, data) ∈ statements config checks anchorState anchorBlock m

/-- The payment of a withheld block grows along a run only by its dishonest committee members. -/
theorem Execution.slotPaymentWeight_le_of_withheld {x y : ForkedBeaconState preset}
    -- A run of states, with the slot and the root of the block.
    (run : Run config checks x y) {slot : Slot} {root : Root}
    -- The ring of RANDAO mixes holds more than the seed lookahead plus two epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- A vote at slot 0 counts as same-slot for any block, so the slot is later.
    (nonzero : slot ≠ 0)
    -- Each state of the run that reads a block root at the slot reads the root of the block.
    (atSlot : ∀ other, run.Records slot other → other = root)
    -- No up-to-date honest store of the slot holds the block at the attestation deadline.
    (withheld : ∀ v ∈ J, ∀ index, assignment.committee v slot = some index → ∀ k,
      IsAttestationDeadline fork config genesisTimeMs slot (e.world k).time →
      UpToDate config checks sources (e.world k).time ((e.world k).view v) ((e.world k).state v) →
      ((e.world k).state v).blocks[root]? = none)
    -- An assumption on signatures: each honest vote for the block at its slot was sent.
    (signedVotes : HonestVotesSent e run slot root) :
    -- Some voters, each weighed by a balance.
    ∃ (voters : Finset ValidatorIndex) (balance : ValidatorIndex → Nat),
      -- Each voter is not honest.
      (∀ i ∈ voters, i ∉ J ∧
        -- It has a vote in a block of the run.
        ∃ u w, ∃ step : Step config checks u w, run.Contains step ∧
        ∃ data validator, (i, data) ∈ step.votes ∧
          -- The vote is of the slot, same-slot on the state before that block, for the block.
          data.slot = slot ∧ isAttestationSameSlot u.state data = .ok true ∧
          data.beaconBlockRoot = root ∧
          -- It is a member of a committee of the slot, read on the state before that block.
          (∃ index committee, getBeaconCommittee config u.state slot index u.fork = .ok committee ∧
            i ∈ committee) ∧
          -- Its balance is its effective balance on that state.
          u.state.validators.data[i.toNat]? = some validator ∧
          balance i = validator.effectiveBalance.toNat) ∧
      -- The weight of the payment grows by at most the stake of the voters.
      y.slotPaymentWeight slot ≤ x.slotPaymentWeight slot + Models.stake balance voters := by
  -- The voters and balances of the run weigh the payment.
  obtain ⟨voters, balance, sources, below⟩ := run.slotPaymentWeight_le slot apart
  refine ⟨voters, balance, fun i member => ?_, below⟩
  obtain ⟨u, w, step, contains, data, validator, votes, atData, same, found, weighs⟩ :=
    sources i member
  have sameSlot := same
  -- A same-slot vote at a later slot names the root that its state reads at the slot.
  have named : data.beaconBlockRoot = root := by
    unfold isAttestationSameSlot at same
    rw [atData] at same
    simp only [nonzero, ↓reduceIte] at same
    cases read : getBlockRootAtSlot u.state slot with
    | error _ => simp [read, bind, Except.bind] at same
    | ok slotRoot =>
      cases previous : getBlockRootAtSlot u.state (slot - 1) with
      | error _ => simp [read, previous, bind, Except.bind] at same
      | ok _ =>
        simp only [read, previous, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
          Bool.and_eq_true, beq_iff_eq] at same
        rw [same.1, atSlot _ ⟨u, Run.mem_states_of_contains contains, read⟩]
  -- The vote comes from an attestation of the block, whose signers sit in committees of its slot.
  have seated : ∃ index committee,
      getBeaconCommittee config u.state slot index u.fork = .ok committee ∧ i ∈ committee := by
    cases step with
    | slot _ => simp [Step.votes] at votes
    | block _ signed _ _ =>
      obtain ⟨attestation, -, dataEq, indices, computed, mem⟩ := votes
      obtain ⟨index, committee, -, read, member⟩ :=
        exists_mem_getBeaconCommittee_of_getAttestingIndices computed mem
      have slotEq : attestation.data.slot = slot :=
        (show data = attestation.data from dataEq) ▸ atData
      exact ⟨index, committee, slotEq ▸ read, member⟩
  refine ⟨fun honest => ?_, u, w, step, contains, data, validator, votes, atData, sameSlot, named,
    seated, found, weighs⟩
  -- An honest voter signed the vote at the deadline of the slot, from the head of its store.
  obtain ⟨n, m, sent, signed⟩ := signedVotes u w step contains i honest data votes atData named
  obtain ⟨k, -, index, sits, deadline, -, upToDate, ⟨head, block, _, _, -, held, -, -, made⟩, -⟩ :=
    e.exists_maySign_of_signed sent signed honest
  -- That head is the block, which no up-to-date honest store holds at the deadline.
  have missing := withheld i honest index (atData ▸ sits) k (atData ▸ deadline) upToDate
  rw [← named, (getAttestationData_eq_ok_iff.mp made).2.2.2.1, held] at missing
  exact Option.some_ne_none block missing

/-! ## The payment of a withheld block at the end of the next epoch -/

section EndCommittees

variable {x y : ForkedBeaconState preset} {slot : Slot}

-- Two states agree on the committees of the epoch of a slot and on their count.
private def SlotCommitteeAgreement (config : Config) (slot : Slot)
    (x y : ForkedBeaconState preset) : Prop :=
  let epoch := computeEpochAtSlot preset slot
  CommitteesKept config epoch x.state y.state ∧
    getCommitteeCountPerSlot config x.state epoch = getCommitteeCountPerSlot config y.state epoch

-- A run keeps the committees of a slot and their count when its start fixes them and no mix wraps.
private theorem slotCommitteeAgreement_run (run : Run config checks x y)
    -- The seed of the slot's epoch is already fixed at `x`.
    (final : (computeEpochAtSlot preset slot).toNat ≤
      (getCurrentEpoch x.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The active set of the slot's epoch is already fixed at `x`.
    (fixed : computeEpochAtSlot preset slot ≤ activityFixedEpoch x.state)
    -- The RANDAO ring has not wrapped around the seed read by `y`.
    (inRing : (getCurrentEpoch y.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      (computeEpochAtSlot preset slot).toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The run does not cross into PQ, whose upgrade changes the registry and the committee count.
    (within : PqUncrossed x.fork y.fork) :
    -- The committees and committee count of `slot` agree at `x` and `y`.
    SlotCommitteeAgreement config slot x y := by
  have active := activeKept_of_chainSteps run.chainSteps within
  have seed := getSeed_eq_of_mixes_apart (state := x.state) (other := y.state)
    run.readCircular_randaoMixes final inRing DOMAIN_BEACON_ATTESTER
  -- Both ends are before PQ, or both are from PQ.
  have side : Fork.pq ≤ y.fork ↔ Fork.pq ≤ x.fork :=
    ⟨fun late => within.resolve_left (Nat.not_lt.mpr late),
      fun early => Nat.le_trans early (fork_le_of_chainSteps run.chainSteps)⟩
  exact ⟨CommitteesKept.of_seed side (active.getActiveValidatorIndicesChecked_eq fixed) seed,
    (getCommitteeCountPerSlot_eq_of_chainSteps fixed .refl run.chainSteps
      (PqUncrossed.refl x.fork) within).symm⟩

-- Splitting at any contained step gives committee agreement from before that step to the end.
private theorem slotCommitteeAgreement_contains (run : Run config checks x y)
    -- The seed of the slot's epoch is already fixed at `x`.
    (final : (computeEpochAtSlot preset slot).toNat ≤
      (getCurrentEpoch x.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The active set of the slot's epoch is already fixed at `x`.
    (fixed : computeEpochAtSlot preset slot ≤ activityFixedEpoch x.state)
    -- The RANDAO ring has not wrapped around the seed read by `y`.
    (inRing : (getCurrentEpoch y.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      (computeEpochAtSlot preset slot).toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The run does not cross into PQ, whose upgrade changes the registry and the committee count.
    (within : PqUncrossed x.fork y.fork) :
    -- Committee agreement holds from `x` and from the pre-state of every contained step.
    SlotCommitteeAgreement config slot x y ∧
      ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
        run.Contains step → SlotCommitteeAgreement config slot u y := by
  refine ⟨slotCommitteeAgreement_run run final fixed inRing within, ?_⟩
  intro u w step member
  obtain ⟨pre, post, -⟩ := run.contains_split step member
  have suffix := (Run.snoc .nil step).append post
  have later := currentEpoch_le_of_chainSteps pre.chainSteps
  exact slotCommitteeAgreement_run suffix
    (Nat.le_trans final (Nat.add_le_add_right (UInt64.le_iff_toNat_le.mp later) _))
    (UInt64.le_trans fixed (activityFixedEpoch_mono later)) inRing
    (within.suffix (fork_le_of_chainSteps pre.chainSteps))

-- A successful attestation check certifies that its committee index is below the slot count.
private theorem committeeIndex_lt_of_processAttestation {f : Fork}
    {state next : BeaconState preset f} {parent : Slot} {attestation : Attestation preset f}
    {index : CommitteeIndex}
    -- The attestation check succeeds.
    (ok : processAttestation config checks state parent attestation = .ok next)
    -- The index is named by the attestation.
    (named : if electra : .pectra ≤ f then
        index ∈ getCommitteeIndices (attestation.committeeBits electra)
      else index = attestation.data.index) :
    -- The index is below the committee count per slot.
    index <
      getCommitteeCountPerSlot config state (computeEpochAtSlot preset attestation.data.slot) := by
  by_cases altair : .altair ≤ f
  · rw [processAttestation_of_altair altair] at ok
    obtain ⟨run, -⟩ := processAttestationAltair_steps ok
    rw [← run.slotEpochOk]
    exact lt_getCommitteeCountPerSlot_of_checkAttestationCommittees run.committeesOk named
  · have early := Nat.lt_of_not_le altair
    have before : ¬ .pectra ≤ f := Nat.not_le_of_lt (Nat.lt_trans early (by decide))
    simp only [before, ↓reduceDIte] at named
    obtain ⟨-, epoch, -, -, below, -⟩ := processAttestation_checks early ok
    rw [named, ← epoch]
    exact below

-- Each committee index that an attestation of a successful block names is below the input count.
private theorem committeeIndex_lt_of_processBlock {f : Fork}
    {engine : ExecutionEngine preset f} {state next : BeaconState preset f}
    {block : BeaconBlock preset f} {attestation : Attestation preset f} {index : CommitteeIndex}
    -- The block succeeds.
    (processed : processBlock config checks engine state block = .ok next)
    -- The attestation is listed in the block body.
    (listed : attestation ∈ block.body.attestations.data)
    -- The index is named by the attestation.
    (named : if electra : .pectra ≤ f then
        index ∈ getCommitteeIndices (attestation.committeeBits electra)
      else index = attestation.data.index) :
    -- The index is below the committee count per slot on the input state.
    index <
      getCommitteeCountPerSlot config state (computeEpochAtSlot preset attestation.data.slot) := by
  obtain ⟨_, _, _, _, started, proposers, slashings, attested, -⟩ := processBlock_folds processed
  obtain ⟨earlier, later, split⟩ := List.append_of_mem (Array.mem_toList_iff.mpr listed)
  rw [split, List.foldlM_append] at attested
  obtain ⟨mid, earlierOk, rest⟩ := bind_ok_iff.mp attested
  rw [List.foldlM_cons] at rest
  obtain ⟨_, applied, -⟩ := bind_ok_iff.mp rest
  obtain ⟨frame, active, -⟩ := kept_attestationsPrefix started proposers slashings earlierOk
  have recent : computeEpochAtSlot preset attestation.data.slot ≤ getCurrentEpoch mid := by
    rcases processAttestation_slotEpoch applied with previous | current
    · exact UInt64.le_trans (UInt64.le_of_eq previous) (getPreviousEpoch_le mid)
    · exact UInt64.le_of_eq current
  have fixed := UInt64.le_trans recent (getCurrentEpoch_le_activityFixedEpoch mid)
  rw [activityFixedEpoch_eq_of_slot frame.slot] at fixed
  rw [← active.getCommitteeCountPerSlot_eq fixed]
  exact committeeIndex_lt_of_processAttestation applied named

-- Validator `i` sits in a committee of `slot` on state `s`, at an index below the count.
private def SeatedAt (config : Config) (s : ForkedBeaconState preset) (slot : Slot)
    (i : ValidatorIndex) : Prop :=
  ∃ index committee,
    index < getCommitteeCountPerSlot config s.state (computeEpochAtSlot preset slot) ∧
    getBeaconCommittee config s.state slot index = .ok committee ∧ i ∈ committee

-- A voter in a block step sits in a committee of the slot of its vote, read before the block.
private theorem seatedAt_of_vote {i : ValidatorIndex} {data : AttestationData}
    (step : Step config checks x y) (vote : (i, data) ∈ step.votes) (atSlot : data.slot = slot) :
    SeatedAt config x slot i := by
  cases step with
  | slot _ => simp [Step.votes] at vote
  | block engine signed _ ok =>
    obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
    obtain ⟨attestation, listed, dataEq, _, signers, member⟩ := vote
    obtain ⟨index, committee, named, read, inside⟩ :=
      exists_mem_getBeaconCommittee_of_getAttestingIndices signers member
    have slotEq : attestation.data.slot = slot :=
      (show data = attestation.data from dataEq) ▸ atSlot
    rw [← slotEq]
    exact ⟨index, committee, committeeIndex_lt_of_processBlock run.processedOk listed named,
      read, inside⟩

-- Two states that agree on the committees of a slot seat the same validators in them.
private theorem seatedAt_of_agreement {i : ValidatorIndex}
    (agreement : SlotCommitteeAgreement config slot x y) (seat : SeatedAt config x slot i) :
    SeatedAt config y slot i := by
  obtain ⟨index, committee, below, read, member⟩ := seat
  obtain ⟨committees, count⟩ := agreement
  exact ⟨index, committee, count ▸ below, (committees slot index rfl).trans read, member⟩

-- A validator seated on the end state is in the registry of the start state.
private theorem lt_size_of_seatedAt {i : ValidatorIndex}
    (agreement : SlotCommitteeAgreement config slot x y) (seat : SeatedAt config y slot i) :
    i.toNat < x.state.validators.data.size := by
  obtain ⟨index, _, -, read, member⟩ := seat
  rw [agreement.1 slot index rfl] at read
  exact lt_size_of_mem_getActiveValidatorIndices
    (mem_getActiveValidatorIndices_of_getBeaconCommittee read member)

-- Within a run that changes epoch at most once, an effective balance is at most an end value.
private theorem effectiveBalance_le_max_of_near {u : ForkedBeaconState preset}
    -- Prefix and suffix runs splitting at `u`.
    (pre : Run config checks x u) (rest : Run config checks u y)
    -- The run spans at most one epoch transition.
    (near : (getCurrentEpoch y.state).toNat ≤ (getCurrentEpoch x.state).toNat + 1)
    -- The validator already existed at `x`.
    {i : ValidatorIndex} (initial : i.toNat < x.state.validators.data.size)
    -- The validator record at `u`.
    {validator : Validator} (found : u.state.validators.data[i.toNat]? = some validator) :
    -- The effective balance at `u` is at most the larger of those at `x` and at `y`.
    validator.effectiveBalance.toNat ≤ max (effectiveAt x i.toNat) (effectiveAt y i.toNat) := by
  have value : effectiveAt u i.toNat = validator.effectiveBalance.toNat := by
    simp only [effectiveAt, found, Option.map_some, Option.getD_some]
  have low := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
  have high := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps rest.chainSteps)
  rw [← value]
  -- The state `u` is in the epoch of `x` or in that of `y`, which keeps its effective balances.
  by_cases same : getCurrentEpoch u.state = getCurrentEpoch x.state
  · rw [pre.effectiveKept_of_same_epoch same i.toNat initial]
    exact Nat.le_max_left _ _
  · have different := mt UInt64.toNat_inj.mp same
    have last : getCurrentEpoch y.state = getCurrentEpoch u.state :=
      UInt64.toNat_inj.mp (by omega)
    obtain ⟨present, -⟩ := Array.getElem?_eq_some_iff.mp found
    rw [← rest.effectiveKept_of_same_epoch last i.toNat present]
    exact Nat.le_max_right _ _

/-- A withheld block gains payment weight only from dishonest members of its end committees.

Each of them weighs at most the larger of its effective balances at the start and at the end. -/
theorem Execution.slotPaymentWeight_le_of_withheld_endCommittees {x y : ForkedBeaconState preset}
    -- The execution of the honest stores.
    (e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs) J)
    -- A run of slots and blocks, the slot and the root of the block.
    (run : Run config checks x y) {slot : Slot} {root : Root}
    -- The ring of RANDAO mixes holds more than the seed lookahead plus two epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- A vote at slot 0 counts as same-slot for any block, so the slot is later.
    (nonzero : slot ≠ 0)
    -- The run starts in the epoch of `slot`.
    (startEpoch : getCurrentEpoch x.state = computeEpochAtSlot preset slot)
    -- The run ends at most one epoch after the epoch of `slot`.
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ (computeEpochAtSlot preset slot).toNat + 1)
    -- Each state of the run that reads a block root at the slot reads the root of the block.
    (atSlot : ∀ other, run.Records slot other → other = root)
    -- No up-to-date honest store of the slot holds the block at the attestation deadline.
    (withheld : ∀ v ∈ J, ∀ index, assignment.committee v slot = some index → ∀ k,
      IsAttestationDeadline fork config genesisTimeMs slot (e.world k).time →
      UpToDate config checks sources (e.world k).time ((e.world k).view v) ((e.world k).state v) →
      ((e.world k).state v).blocks[root]? = none)
    -- An assumption on signatures: each honest vote for the block at its slot was sent.
    (signedVotes : HonestVotesSent e run slot root)
    -- The run does not cross into PQ, whose upgrade changes the registry and the committee count.
    (within : PqUncrossed x.fork y.fork) :
    -- Some voters, each not honest.
    ∃ voters : Finset ValidatorIndex,
      (∀ i ∈ voters, i ∉ J ∧
        -- Each sits in a committee of the slot, read on the end state.
        ∃ index committee,
          index < getCommitteeCountPerSlot config y.state (computeEpochAtSlot preset slot) ∧
          getBeaconCommittee config y.state slot index = .ok committee ∧ i ∈ committee) ∧
      -- The weight grows by at most their stake, each at its larger end effective balance.
      y.slotPaymentWeight slot ≤ x.slotPaymentWeight slot +
        Models.stake (fun i => max (effectiveAt x i.toNat) (effectiveAt y i.toNat)) voters := by
  have near : (getCurrentEpoch y.state).toNat ≤ (getCurrentEpoch x.state).toNat + 1 := by
    rwa [startEpoch]
  have agreement := slotCommitteeAgreement_contains (slot := slot) run
    (startEpoch ▸ Nat.le_add_right _ _)
    (startEpoch ▸ getCurrentEpoch_le_activityFixedEpoch x.state) (by omega) within
  obtain ⟨voters, balance, origin, growth⟩ :=
    e.slotPaymentWeight_le_of_withheld run apart nonzero atSlot withheld signedVotes
  -- Each voter sits in a committee of the end state and weighs at most its larger end balance.
  have pointwise : ∀ i ∈ voters, (i ∉ J ∧ SeatedAt config y slot i) ∧
      balance i ≤ max (effectiveAt x i.toNat) (effectiveAt y i.toNat) := by
    intro i member
    obtain ⟨dishonest, u, w, step, included, data, validator, vote, atData, -, -, -, found,
      weight⟩ := origin i member
    have seat := seatedAt_of_agreement (agreement.2 step included)
      (seatedAt_of_vote step vote atData)
    have initial := lt_size_of_seatedAt agreement.1 seat
    obtain ⟨pre, post, -⟩ := run.contains_split step included
    have rest := (Run.snoc .nil step).append post
    exact ⟨⟨dishonest, seat⟩,
      weight.symm ▸ effectiveBalance_le_max_of_near pre rest near initial found⟩
  have sumLe : Models.stake balance voters ≤
      Models.stake (fun i => max (effectiveAt x i.toNat) (effectiveAt y i.toNat)) voters :=
    Finset.sum_le_sum fun i member => (pointwise i member).2
  exact ⟨voters, fun i member => (pointwise i member).1, by omega⟩

/-- A withheld block misses the quorum when its start weight plus its dishonest stake is below it.

So the slot step that ends the epoch after its slot does not release its payment. -/
theorem Execution.slotPaymentNotReleased_of_withheld {x y : ForkedBeaconState preset}
    -- The execution of the honest stores.
    (e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs) J)
    -- A run of slots and blocks, the slot and the root of the block.
    (run : Run config checks x y) {slot : Slot} {root : Root}
    -- The ring of RANDAO mixes holds more than the seed lookahead plus two epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- A vote at slot 0 counts as same-slot for any block, so the slot is later.
    (nonzero : slot ≠ 0)
    -- The run starts in the epoch of `slot`.
    (startEpoch : getCurrentEpoch x.state = computeEpochAtSlot preset slot)
    -- The run ends in the epoch after that of `slot`.
    (endEpoch : (computeEpochAtSlot preset slot).toNat + 1 = (getCurrentEpoch y.state).toNat)
    -- Each state of the run that reads a block root at the slot reads the root of the block.
    (atSlot : ∀ other, run.Records slot other → other = root)
    -- No up-to-date honest store of the slot holds the block at the attestation deadline.
    (withheld : ∀ v ∈ J, ∀ index, assignment.committee v slot = some index → ∀ k,
      IsAttestationDeadline fork config genesisTimeMs slot (e.world k).time →
      UpToDate config checks sources (e.world k).time ((e.world k).view v) ((e.world k).state v) →
      ((e.world k).state v).blocks[root]? = none)
    -- An assumption on signatures: each honest vote for the block at its slot was sent.
    (signedVotes : HonestVotesSent e run slot root)
    -- The run does not cross into PQ, whose upgrade changes the registry and the committee count.
    (within : PqUncrossed x.fork y.fork)
    -- The fork of the end state is Gloas or later.
    (gloas : .glamsterdam ≤ y.fork)
    -- The preset has a payment quorum of at least one gwei.
    (positive : preset.PaymentQuorumPositive)
    -- The parent payment is fresh, as the builder debt invariant gives.
    (fresh : ParentPaymentFresh y.state gloas)
    -- A payment with a positive weight has a positive amount, as on a chain from Gloas.
    (paid : WeightedPaymentsFunded y.state gloas)
    -- The window's first half is empty in the genesis epoch, as on a chain from Gloas.
    (genesis : GenesisFirstHalfEmpty y.state gloas)
    -- The slot step takes the end state to `next`.
    {next : BeaconState preset y.fork} (computed : advanceSlot config checks y.state = .ok next)
    -- That step ends an epoch.
    (ends : next.slot % preset.SLOTS_PER_EPOCH = 0)
    -- A set of validators.
    (dishonest : Finset ValidatorIndex)
    -- It holds each member of a committee of the slot at `y` outside the honest set.
    (covers : ∀ i,
      (∃ index committee,
        index < getCommitteeCountPerSlot config y.state (computeEpochAtSlot preset slot) ∧
        getBeaconCommittee config y.state slot index = .ok committee ∧ i ∈ committee) →
      i ∉ J → i ∈ dishonest)
    -- The weight at `x` plus the stake of the set, each at its larger end balance, is below quorum.
    (belowQuorum : ∀ quorum, getBuilderPaymentQuorumThreshold y.state = .ok quorum →
      x.slotPaymentWeight slot +
        Models.stake (fun i => max (effectiveAt x i.toNat) (effectiveAt y i.toNat)) dishonest <
          quorum.toNat) :
    -- The end state reads a quorum, and the slot step releases the payments of a list.
    ∃ quorum released, getBuilderPaymentQuorumThreshold y.state = .ok quorum ∧
      PaymentRelease y.state next gloas released ∧
      -- The weight of the payment is below the quorum, and the list does not hold the slot.
      y.slotPaymentWeight slot < quorum.toNat ∧ slot ∉ released := by
  obtain ⟨voters, seated, bound⟩ := e.slotPaymentWeight_le_of_withheld_endCommittees run apart
    nonzero startEpoch (Nat.le_of_eq endEpoch.symm) atSlot withheld signedVotes within
  obtain ⟨quorum, released, read, release, pays⟩ :=
    advanceSlot_paymentRelease_iff gloas positive fresh paid genesis computed ends endEpoch
  -- The voters are dishonest committee members, so their stake is at most that of the set.
  have subset : voters ⊆ dishonest := fun i member =>
    covers i (seated i member).2 (seated i member).1
  have mono := Models.stake_mono
    (w := fun i => max (effectiveAt x i.toNat) (effectiveAt y i.toNat)) subset
  have short : y.slotPaymentWeight slot < quorum.toNat := by
    have := belowQuorum quorum read
    omega
  exact ⟨quorum, released, read, release, short, mt pays.mp (Nat.not_le_of_lt short)⟩

end EndCommittees

end EthLib.Consensus.Models.Network
