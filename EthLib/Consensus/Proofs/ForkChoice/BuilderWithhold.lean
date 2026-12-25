module

public import EthLib.Consensus.Proofs.ForkChoice.HonestVotes
public import EthLib.Consensus.Proofs.PaymentWeight
public import EthLib.Consensus.Proofs.Transition.ChainRoots
public import EthLib.Consensus.Proofs.ProposerPayment
public import EthLib.Consensus.Proofs.Transition.EffectiveKept

import EthLib.Consensus.Proofs.ForkChoice.BlockAgreement
import EthLib.Consensus.Proofs.ForkChoice.StoreEntries
import EthLib.Consensus.Proofs.HonestAggregation
import EthLib.Consensus.Proofs.Transition.PaymentFactsRun
import EthLib.Consensus.Proofs.Transition.RandaoRun
import EthLib.Consensus.Proofs.Transition.RunKept

/-!
# Proofs: builder withhold safety

A block withheld from up-to-date honest stores at its deadline gets no honest vote of its slot.

If the dishonest stake of the slot is below the quorum, the next epoch's end does not pay it.

Through then, no accepted child pays for it, unless an envelope with a valid builder signature came.

[EIP-7732] states builder withhold safety under "Fork choice".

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

/-! ## No route pays for a withheld block -/

section BothRoutes

open Serialization.Ssz (SszType)

variable {gloas : .glamsterdam ≤ fork} {root : Root}

-- A state on a chain above the block at `root`, whose own state is `post`.
private def Follows (root : Root) (post state : BeaconState preset fork) : Prop :=
  state = post ∨ (post.slot < state.slot ∧
    -- Either the block is still the latest one, with a filled header.
    ((state.latestBlockHeader.slot = post.slot ∧
        SszType.hashTreeRoot state.latestBlockHeader = .ok root ∧
        state.latestBlockHeader.stateRoot ≠ Vector.replicate 32 0 ∧
        state.latestExecutionPayloadBid = post.latestExecutionPayloadBid) ∨
      -- Or a later block is.
      post.slot < state.latestBlockHeader.slot))

-- The state after a block, whose header the first slot fills to hash to `root`.
private structure BlockPost (root : Root) (post : BeaconState preset fork) : Prop where
  -- The latest block header is at the slot of the state.
  atSlot : post.latestBlockHeader.slot = post.slot
  -- Its state root is not filled yet.
  unfilled : post.latestBlockHeader.stateRoot = Vector.replicate 32 0
  -- The root of the state is not zero, and fills the header.
  filled : ∃ stateRoot, SszType.hashTreeRoot post = .ok stateRoot ∧
    stateRoot ≠ Vector.replicate 32 0 ∧
    SszType.hashTreeRoot { post.latestBlockHeader with stateRoot } = .ok root

-- A slot stays above the block, and reads only `root` at its slot if the state before does.
private theorem Follows.slot {post state after : BeaconState preset fork}
    (block : BlockPost root post) (follows : Follows root post state)
    (computed : advanceSlotAcross config checks ⟨fork, state⟩ = .ok ⟨fork, after⟩) :
    Follows root post after ∧ ((∀ other, getBlockRootAtSlot state post.slot = .ok other →
        other = root) →
      ∀ other, getBlockRootAtSlot after post.slot = .ok other → other = root) := by
  obtain ⟨next, -, reads, stateRoot, hashed, header⟩ := advanceSlotAcross_cases computed
  dsimp only at next reads hashed header
  have bid : after.latestExecutionPayloadBid = state.latestExecutionPayloadBid := by
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
    cases processUpgrades_eq_of_fork_le upgraded (Nat.le_refl _)
    exact advanceSlot_latestBid advancedOk
  have forward : state.slot < after.slot := UInt64.lt_iff_toNat_lt.mpr (by omega)
  rcases follows with rfl | ⟨past, ⟨latest, rooted, nonzero, sameBid⟩ | later⟩
  · obtain ⟨own, ownOk, nonzero, rooted⟩ := block.filled
    cases ownOk.symm.trans hashed
    rw [ite_eq_left block.unfilled] at header
    have rootOk : SszType.hashTreeRoot after.latestBlockHeader = .ok root := by
      rw [header]; exact rooted
    refine ⟨.inr ⟨forward, .inl ⟨by rw [header]; exact block.atSlot, rootOk,
      by rw [header]; exact nonzero, bid⟩⟩, fun old other read => ?_⟩
    rcases reads read with ⟨-, before⟩ | ⟨-, now⟩
    · exact old other before
    · exact Except.ok.inj (now.symm.trans rootOk)
  all_goals
    refine ⟨.inr ⟨UInt64.lt_trans past forward, ?_⟩, fun old other read => ?_⟩
    rotate_left
    · rcases reads read with ⟨-, before⟩ | ⟨same, -⟩
      · exact old other before
      · exact absurd past (same ▸ UInt64.lt_irrefl _)
  · rw [ite_eq_right nonzero] at header
    rw [header, bid]
    exact .inl ⟨latest, rooted, nonzero, sameBid⟩
  · refine .inr ?_
    rw [header]
    split <;> exact later

-- A block above the block at `root` is the latest one after it.
private theorem Follows.block {post state after : BeaconState preset fork}
    {engine : ExecutionEngine preset fork} {next : BeaconBlock preset fork}
    -- The state is on a chain above the block at `root`.
    (block : BlockPost root post) (follows : Follows root post state)
    -- The next block takes it to `after`.
    (computed : processBlock config checks engine state next = .ok after) :
    -- That state is on the chain too.
    Follows root post after ∧
      -- When the block at `root` was the latest one, it is the parent, and its bid the latest bid.
      (state.latestBlockHeader.slot = post.slot → next.parentRoot = root ∧
        state.latestExecutionPayloadBid = post.latestExecutionPayloadBid) := by
  obtain ⟨atSlot, newer, parent⟩ := processBlock_parentRoot computed
  obtain ⟨_, -, header⟩ := latestBlockHeader_processBlock computed
  have slotEq := processBlock_slot computed
  rcases follows with rfl | ⟨past, cases⟩
  · rw [block.atSlot, atSlot] at newer
    exact absurd newer (UInt64.lt_irrefl _)
  refine ⟨.inr ⟨slotEq ▸ past, .inr ?_⟩, fun latest => ?_⟩
  · rw [header]
    exact atSlot ▸ past
  · rcases cases with ⟨-, rooted, -, bid⟩ | later
    · exact ⟨Except.ok.inj (parent.symm.trans rooted), bid⟩
    · exact absurd later (latest ▸ UInt64.lt_irrefl _)

-- A step does not pay for the block at a slot.
private def Spares (slot : Slot) {x y : ForkedBeaconState preset} : Step config checks x y → Prop
  -- A slot step within the fork releases the payments of a list without the slot.
  | .slot _ => ∀ gloas : .glamsterdam ≤ x.fork, ∀ after : BeaconState preset x.fork,
    y = ⟨x.fork, after⟩ → ∃ released, PaymentRelease x.state after gloas released ∧
      -- An epoch end lists exactly the payments that reach the quorum, another slot none.
      (∀ other, other ∈ released ↔ after.slot % preset.SLOTS_PER_EPOCH = 0 ∧
        ReachesQuorum config checks x.state gloas other) ∧ slot ∉ released
  -- A block releases at most the payment of its parent, and not that of the slot.
  | .block (fork := fork) (before := before) (after := after) _ signed _ _ =>
    ∀ gloas : .glamsterdam ≤ fork, ∃ parented released,
      processParentExecutionPayload config checks before gloas signed.message.body = .ok parented ∧
      PaymentRelease before parented gloas released ∧
      -- The rest of the block releases nothing.
      PaymentStep parented after gloas [] ∧
      released.Sublist [before.latestBlockHeader.slot] ∧ slot ∉ released

-- Through the next epoch, a run above a block whose child is on the empty parent does not pay it.
private theorem paymentRun_of_emptyChild
    -- The preset has a positive payment quorum and at least two slots in an epoch.
    (positive : preset.PaymentQuorumPositive) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- A run leads from the state `post` of the block at `root`.
    {post : BeaconState preset fork} {last : ForkedBeaconState preset}
    (run : Run config checks ⟨fork, post⟩ last) (block : BlockPost root post)
    -- The facts on the payments hold at `post`.
    (facts : PaymentFacts post gloas)
    -- A block of the run on the block at `root` does not build on its payload.
    (empty : ∀ {u w : BeaconState preset fork} engine signed due ok,
      run.Contains (.block (before := u) (after := w) engine signed due ok) →
        signed.message.parentRoot = root →
          (signed.message.body.signedExecutionPayloadBid gloas).message.parentBlockHash ≠
            (post.latestExecutionPayloadBid gloas).blockHash) :
    -- Take the last state of the run, with registries of at most `2^40` entries.
    ∀ {state : BeaconState preset fork}, last = ⟨fork, state⟩ →
      state.validators.data.size ≤ 2 ^ 40 → (state.builders gloas).data.size ≤ 2 ^ 40 →
      -- The run ends at most one epoch after the block.
      (getCurrentEpoch state).toNat ≤ (getCurrentEpoch post).toNat + 1 →
      -- No step of the run pays for the block.
      (∀ x y, ∀ step : Step config checks x y, run.Contains step → Spares post.slot step) ∧
        PaymentFacts state gloas ∧ Follows root post state ∧
        -- Each state of the run that reads a block root at the slot of the block reads `root`.
        ∀ forked ∈ run.states, ∀ other,
          getBlockRootAtSlot forked.state post.slot = .ok other → other = root := by
  induction run with
  | nil =>
    intro state same _ _ _
    cases same
    refine ⟨fun _ _ _ member => (nomatch member), facts, .inl rfl,
      fun forked member other read => ?_⟩
    rw [Run.states, List.mem_singleton] at member
    subst member
    exact absurd (getBlockRootAtSlot_read read).1 (UInt64.lt_irrefl _)
  | @snoc middle last pre step ih =>
    intro state same validatorsFit buildersFit recent
    subst same
    have chainStep := step.chainStep
    have grows := chainStep.registryGrows
    have builders := chainStep.buildersGrowAcross
    have forward := chainStep.slot_le
    obtain rfl : middle.fork = fork := Fork.ctorIdx_injective (Nat.le_antisymm chainStep.fork_le
      (fork_le_of_chainSteps pre.chainSteps))
    obtain ⟨_, before⟩ := middle
    dsimp only at *
    have older : (getCurrentEpoch before).toNat ≤ (getCurrentEpoch state).toNat := by
      rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat]
      exact Nat.div_le_div_right forward
    obtain ⟨unpaid, held, follows, reads⟩ :=
      ih (fun engine signed due ok member => empty engine signed due ok (.earlier member _)) rfl
        (Nat.le_trans grows validatorsFit) (Nat.le_trans (builders gloas gloas) buildersFit)
        (Nat.le_trans older recent)
    have readsBefore := reads _ pre.last_mem
    cases step with
    | slot computed =>
      obtain ⟨above, readsAfter⟩ := follows.slot block computed
      obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
      cases processUpgrades_eq_of_fork_le upgraded (Nat.le_refl _)
      refine ⟨fun x y other member => ?_, held.advanceSlot positive advancedOk, above,
        fun forked member => ?_⟩
      · cases member with
        | earlier member _ => exact unpaid x y other member
        | last =>
          intro _ _ same
          cases same
          obtain ⟨released, release, -, inside, atEnd⟩ := advanceSlot_release positive
            held.covered.parentFresh held.funded held.genesis advancedOk
          by_cases ends : state.slot % preset.SLOTS_PER_EPOCH = 0
          swap
          · rw [inside ends] at release
            exact ⟨[], release, fun _ => ⟨nofun, fun ⟨now, _⟩ => absurd now ends⟩, nofun⟩
          refine ⟨released, release,
            fun other => (atEnd ends other).trans (and_iff_right ends).symm, fun now => ?_⟩
          -- An epoch end that pays the slot is the second one after it, past the end of the run.
          obtain ⟨_, _, _, position, -, -, -, located, early, -⟩ := (atEnd ends _).mp now
          have mapped := slotPaymentPosition_map_toNat positive.slotsPerEpoch_bounds before
            post.slot
          have crossed := nextSlot_epoch_of_boundary (advanceSlot_slot advancedOk) ends
          rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, crossed] at recent
          have := Nat.zero_le (before.slot.toNat / preset.SLOTS_PER_EPOCH.toNat)
          dsimp only at recent
          rw [located, Option.map_some] at mapped
          split at mapped
          · exact absurd early (Nat.not_lt.mpr (Option.some.inj mapped ▸ Nat.le_add_right _ _))
          · split at mapped
            · omega
            · cases mapped
      · rcases List.mem_append.mp member with old | new
        · exact reads forked old
        · rw [List.mem_singleton.mp new]
          exact readsAfter readsBefore
    | block engine signed due ok =>
      have contained := Run.Contains.last pre (Step.block engine signed due ok)
      have notFull := empty engine signed due ok contained
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      have processed := blockRun.processedOk
      obtain ⟨above, child⟩ := follows.block block processed
      refine ⟨fun x y other member => ?_,
        held.processBlock positive twoSlots validatorsFit buildersFit processed, above,
        fun forked member => ?_⟩
      · cases member with
        | earlier member _ => exact unpaid x y other member
        | last =>
          intro _
          obtain ⟨parented, released, parentOk, release, rest, -, sub⟩ :=
            processBlock_paymentRelease positive twoSlots held.covered held.bidAt validatorsFit
              buildersFit processed
          refine ⟨parented, released, parentOk, release, rest, sub, fun now => ?_⟩
          -- A block right after the one at `root` does not build on its payload.
          obtain ⟨parent, bid⟩ := child (List.mem_singleton.mp (sub.subset now)).symm
          rcases processParentExecutionPayload_ok parentOk with ⟨-, -, same⟩ | ⟨full, -⟩
          · have queue := release.queue
            rw [same] at queue
            rw [List.map_eq_nil_iff.mp (List.append_right_eq_self.mp queue.symm)] at now
            cases now
          · exact absurd (by rw [full, bid]) (notFull parent)
      · rcases List.mem_append.mp member with old | new
        · exact reads forked old
        · rw [List.mem_singleton.mp new]
          intro other read
          rw [getBlockRootAtSlot_congr (processBlock_slot processed)
            (processBlock_blockRoots processed)] at read
          exact readsBefore other read

/-- Through the next epoch, no step of a run pays the bid of a late block with a withheld payload.

Withheld means that one honest store got no envelope for it with a valid builder signature.

That store must hold each block of the run whose parent is the late block.

The dishonest stake of the slot must be below the quorum. -/
theorem Execution.paymentNotReleased_of_withheld
    -- The execution of the honest stores.
    (e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs) J)
    {anchor : Store preset}
    -- The anchor state and block give the anchor store.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Each honest store starts there.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- One honest validator follows the chain, up to event `k`.
    {follower : ValidatorIndex} (honest : follower ∈ J) {k : ℕ}
    {block : BeaconBlock preset fork} {post : BeaconState preset fork}
    -- Its store holds the late block.
    (found : ((e.world k).state follower).blocks[root]? = some ⟨fork, block⟩)
    -- It holds the state after that block.
    (stored : ((e.world k).state follower).blockStates[root]? = some ⟨fork, post⟩)
    -- The late block is not the anchor block, and comes after it.
    (afterAnchor : anchorBlock.slot < block.slot)
    -- Assume its state root is not zero, so the chain records `root` for it.
    --
    -- A zero state root would be a preimage of zero.
    (stateRoot : block.stateRoot ≠ Vector.replicate 32 0)
    -- A run of slots and blocks starts at its state.
    {last next : BeaconState preset fork}
    (run : Run config checks ⟨fork, post⟩ ⟨fork, last⟩)
    -- The run ends in the epoch after that of the block.
    (endEpoch : (computeEpochAtSlot preset block.slot).toNat + 1 = (getCurrentEpoch last).toNat)
    -- The store of the follower holds each block of the run whose parent is the late block.
    (accepted : ∀ {u w : BeaconState preset fork} engine signed due ok,
      run.Contains (.block (before := u) (after := w) engine signed due ok) →
        signed.message.parentRoot = root →
          ∃ r : Root, ((e.world k).state follower).blocks[r]? = some ⟨fork, signed.message⟩)
    -- No envelope that the follower received for the block has a valid signature of its builder.
    (unsigned : ∀ i < k, ∀ envelope, .envelope gloas envelope ∈ (e.world i).view follower →
      envelope.message.beaconBlockRoot = root →
        verifyExecutionPayloadEnvelopeSignature config checks post gloas envelope ≠ .ok true)
    -- No up-to-date honest store of the slot holds the block at the attestation deadline.
    (withheld : ∀ v ∈ J, ∀ index, assignment.committee v block.slot = some index → ∀ n,
      IsAttestationDeadline fork config genesisTimeMs block.slot (e.world n).time →
      UpToDate config checks sources (e.world n).time ((e.world n).view v) ((e.world n).state v) →
      ((e.world n).state v).blocks[root]? = none)
    -- An assumption on signatures: each honest vote for the block at its slot was sent.
    (signedVotes : HonestVotesSent e run block.slot root)
    -- The preset has a payment quorum of at least one gwei.
    (positive : preset.PaymentQuorumPositive)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The ring of RANDAO mixes holds more than the seed lookahead plus two epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- Assume the facts on the payments hold after the late block, as on a chain from Gloas.
    (facts : PaymentFacts post gloas)
    -- The registry of validators holds at most `2^40` entries at the end of the run.
    (validatorsFit : last.validators.data.size ≤ 2 ^ 40)
    -- So does the registry of builders.
    (buildersFit : (last.builders gloas).data.size ≤ 2 ^ 40)
    -- The slot step takes `last` to `next`.
    (computed : advanceSlot config checks last = .ok next)
    -- That step ends an epoch.
    (ends : next.slot % preset.SLOTS_PER_EPOCH = 0)
    -- A set of validators.
    (dishonest : Finset ValidatorIndex)
    -- It holds each member of a committee of the slot at `last` outside the honest set.
    (covers : ∀ i,
      (∃ index committee,
        index < getCommitteeCountPerSlot config last (computeEpochAtSlot preset block.slot) ∧
        getBeaconCommittee config last block.slot index = .ok committee ∧ i ∈ committee) →
      i ∉ J → i ∈ dishonest)
    -- The stake of the set, each member at its larger end balance, is below the quorum.
    (belowQuorum : ∀ quorum, getBuilderPaymentQuorumThreshold last = .ok quorum →
      Models.stake (fun i => max (effectiveAt ⟨fork, post⟩ i.toNat)
        (effectiveAt ⟨fork, last⟩ i.toNat)) dishonest < quorum.toNat) :
    -- Each slot step of the run releases the payments of a list.
    (∀ (u w : BeaconState preset fork) ok,
      run.Contains (.slot (before := ⟨fork, u⟩) (after := ⟨fork, w⟩) ok) →
        ∃ released, PaymentRelease u w gloas released ∧
          -- An epoch end lists exactly the payments that reach the quorum, another slot none.
          (∀ slot, slot ∈ released ↔ w.slot % preset.SLOTS_PER_EPOCH = 0 ∧
            ReachesQuorum config checks u gloas slot) ∧
          -- The list does not hold the late block.
          block.slot ∉ released) ∧
      -- Each block of the run releases the payments of a list, by the payload of its parent.
      (∀ (u w : BeaconState preset fork) engine signed due ok,
        run.Contains (.block (before := u) (after := w) engine signed due ok) →
          ∃ parented released,
            processParentExecutionPayload config checks u gloas signed.message.body =
              .ok parented ∧
            PaymentRelease u parented gloas released ∧
            -- The rest of the block releases nothing.
            PaymentStep parented w gloas [] ∧
            -- The list holds at most the slot of the parent, and not that of the late block.
            released.Sublist [u.latestBlockHeader.slot] ∧ block.slot ∉ released) ∧
      -- The last slot step releases the payments of a list, those that reach the quorum.
      (∃ released, PaymentRelease last next gloas released ∧
        (∀ slot, slot ∈ released ↔ ReachesQuorum config checks last gloas slot) ∧
        -- The list does not hold the slot of the late block.
        block.slot ∉ released) ∧
      -- If another block has followed by then, the payment is closed after that step.
      (next.latestBlockHeader.slot ≠ block.slot → ¬ PaymentOpen next gloas block.slot) := by
  have reach := e.reachable_of_start (start follower honest ▸ Store.ReachableAt.anchor anchored) k
  have other : block ≠ anchorBlock := fun same => UInt64.lt_irrefl _ (same ▸ afterAnchor)
  obtain ⟨postSlot, rooted, bodyRoot, bodyOk, header⟩ := reach.blockState_header found stored other
  have bidEq := reach.blockState_latestBid found stored other gloas
  -- The first slot fills the header of the late block, which then has the root of the block.
  have after : BlockPost root post := by
    refine ⟨by rw [header, postSlot], by rw [header], _, rooted, stateRoot, ?_⟩
    rw [header]
    exact (BeaconBlock.hashTreeRoot_header bodyOk).trans (reach.root found)
  have epochEq : getCurrentEpoch post = computeEpochAtSlot preset block.slot := by
    rw [← postSlot]
    rfl
  -- The store never verified the payload, since no envelope for it had a valid signature.
  have unverified : ((e.world k).state follower).isPayloadVerified root ≠ true := by
    intro verified
    rcases e.exists_envelope_of_verified gloas verified with
      initial | ⟨i, before, envelope, _, received, names, -, handled⟩
    · obtain ⟨_, -, -, -, fields⟩ := getForkchoiceStore_fields anchored
      rw [start follower honest] at initial
      simp [Store.isPayloadVerified, fields.2.1] at initial
    · obtain ⟨state, held, -, checked, -⟩ := Store.onExecutionPayloadEnvelope_ok handled
      rw [names] at held
      obtain rfl := e.blockStates_eq anchored (start follower honest) (start follower honest)
        (fun _ _ _ early late => Option.some.inj
          ((e.blocks_of_le (Nat.le_of_lt before) early).symm.trans late)) held stored
      exact unsigned i before envelope received names
        (verifyExecutionPayloadEnvelope_ok_iff.mp checked).1
  -- So the store accepts only a child that does not build on the payload.
  have empty : ∀ {u w : BeaconState preset fork} engine signed due ok,
      run.Contains (.block (before := u) (after := w) engine signed due ok) →
        signed.message.parentRoot = root →
          (signed.message.body.signedExecutionPayloadBid gloas).message.parentBlockHash ≠
            (post.latestExecutionPayloadBid gloas).blockHash := by
    intro u w engine signed due ok contained child full
    obtain ⟨r, held⟩ := accepted engine signed due ok contained child
    rcases reach.anchor_or_parentVerified gloas r _ held with same | ⟨parent, parentFound, checked⟩
    · -- The anchor block is older than the run, so it is not a block of the run.
      have same := eq_of_heq (Forked.mk.inj same).2
      obtain ⟨pre, -, -⟩ := run.contains_split _ contained
      obtain ⟨blockRun, -⟩ := applySignedBlock_steps ok
      have atSlot := (processBlock_parentRoot blockRun.processedOk).1
      have forward := slot_le_of_chainSteps pre.chainSteps
      rw [← atSlot, same, postSlot] at forward
      exact absurd (UInt64.lt_iff_toNat_lt.mp afterAnchor) (Nat.not_lt.mpr forward)
    · simp only [ForkedBeaconBlock.parentRoot_mk] at parentFound checked
      rw [child] at parentFound checked
      cases found.symm.trans parentFound
      exact unverified (checked ((Store.parentPayloadStatus_eq_full_iff gloas).mpr
        (by rw [full, bidEq])))
  obtain ⟨unpaid, held, -, reads⟩ :=
    paymentRun_of_emptyChild positive twoSlots run after facts empty rfl validatorsFit buildersFit
      (by rw [epochEq, endEpoch])
  rw [postSlot] at unpaid reads
  -- The payment of the late block has no weight yet at its own state, as the parent payment.
  have startZero : (⟨fork, post⟩ : ForkedBeaconState preset).slotPaymentWeight block.slot = 0 := by
    simp only [ForkedBeaconState.slotPaymentWeight, gloas, ↓reduceDIte]
    split
    · next position located =>
      have parent : parentPaymentPosition post = some position := by
        rw [parentPaymentPosition, header]
        exact located
      rw [(facts.covered.parentFresh position parent).1]
      rfl
    · rfl
  -- At the end of the next epoch, the weight of the payment is below the quorum.
  obtain ⟨quorum, _, quorumOk, -, short, -⟩ := e.slotPaymentNotReleased_of_withheld run apart
    (fun zero => UInt64.not_lt_zero (zero ▸ afterAnchor)) epochEq endEpoch
    (fun other ⟨forked, member, read⟩ => reads forked member other read) withheld signedVotes
    (.refl fork) gloas positive held.covered.parentFresh held.funded held.genesis computed ends
    dishonest covers
    fun quorum read => by rw [startZero, Nat.zero_add]; exact belowQuorum quorum read
  obtain ⟨more, release, -, -, pays⟩ := advanceSlot_release positive held.covered.parentFresh
    held.funded held.genesis computed
  -- Reaching the quorum reads the same quorum and the same weight.
  have misses : ¬ ReachesQuorum config checks last gloas block.slot := by
    rintro ⟨_, _, _, _, cachedOk, pendingOk, sameOk, located, -, enough⟩
    rw [getBuilderPaymentQuorumThreshold_processSlot_epochBeforePayments cachedOk pendingOk,
      quorumOk, Except.ok.injEq] at sameOk
    simp only [ForkedBeaconState.slotPaymentWeight, gloas, ↓reduceDIte, located] at short
    exact Nat.not_le_of_lt short (UInt64.le_iff_toNat_le.mp (sameOk ▸ enough))
  refine ⟨fun _ w _ contained => unpaid _ _ _ contained gloas w rfl,
    fun _ _ _ _ _ _ contained => unpaid _ _ _ contained gloas,
    ⟨more, release, pays ends, fun now => misses ((pays ends _).mp now)⟩, fun moved => ?_⟩
  · rintro (⟨position, located, -⟩ | ⟨latest, -⟩)
    · have mapped := slotPaymentPosition_map_toNat positive.slotsPerEpoch_bounds next block.slot
      have crossed := nextSlot_epoch_of_boundary (advanceSlot_slot computed) ends
      rw [getCurrentEpoch_toNat, computeEpochAtSlot, UInt64.toNat_div] at endEpoch
      rw [located, crossed, ← endEpoch, ite_eq_right (by omega), ite_eq_right (by omega)] at mapped
      cases mapped
    · exact moved latest.symm

end BothRoutes

end EthLib.Consensus.Models.Network
