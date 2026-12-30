module

public import EthLib.Consensus.Proofs.ForkChoice.AnchoredVote
public import EthLib.Consensus.Proofs.ForkChoice.ProposalRun
public import EthLib.Consensus.Proofs.VotePacking
public import EthLib.Consensus.Proofs.HonestAttestationList
public import EthLib.Consensus.Proofs.OnChainAggregateAcrossStores
public import EthLib.Consensus.Proofs.Transition.DelayedFinality
import EthLib.Consensus.Proofs.HonestAggregation
import EthLib.Consensus.Proofs.Transition.EpochAttesters
import EthLib.Consensus.Proofs.Transition.EpochReads
import EthLib.Consensus.Proofs.Transition.FfgSlackChain
import EthLib.Consensus.Proofs.Transition.Committees

/-!
# Inclusion of honest votes from an anchored epoch

A vote reaches a committee aggregator, and a later proposer includes its aggregate.

[Gasper, §8.3][gasper] discusses the delay from a vote to its inclusion.

[EIP-7045][delay] extends inclusion through the next epoch.

A vote included in the next epoch misses the justification step at the end of its own epoch.

The step at the end of the next epoch and the proposer payment can still count it.

So it can complete the later quorum of a finalization under [Gasper, §8.5][finality].

[gasper]: https://arxiv.org/pdf/2003.03052v3
[delay]: https://eips.ethereum.org/EIPS/eip-7045#extended-max-inclusion-slot
[finality]: https://arxiv.org/pdf/2003.03052v3#page=28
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
  {first last : BeaconState preset fork}
  {run : Run config checks { fork, state := first } { fork, state := last }}

/-- The received attestations of one committee with one attester at a state, as single votes. -/
noncomputable def receivedSingles (electra : .pectra ≤ fork) (first : BeaconState preset fork)
    (view : Set (Message preset fork)) (committee : CommitteeIndex)
    (pool : List (Attestation preset fork)) : List SingleAttestation :=
  (receivedAttestations view pool).filterMap fun a =>
    if getCommitteeIndices (a.committeeBits electra) = [committee] then
      match getAttestingIndices first a with
      | .ok [v] =>
        some { committeeIndex := committee, attesterIndex := v,
               data := a.data, signature := a.signature }
      | _ => none
    else none

/-- The aggregator selects the vote and constructs the aggregate from received messages. -/
def AggregatesVote (first : BeaconState preset fork) (view : Set (Message preset fork))
    (committee : CommitteeIndex) (att network : Attestation preset fork) : Prop :=
  ∃ pool, att ∈ pool ∧
    if electra : .pectra ≤ fork then
      -- From Electra the input names the voter and committee outside the signed data.
      getCommitteeIndices (att.committeeBits electra) = [committee] ∧
      constructAggregateOfSingleAttestations first att.data committee
        (receivedSingles electra first view committee pool) = .ok network
    else
      -- Before Electra each attestation carries its committee's bits.
      constructAggregate first (Nat.lt_of_not_le electra) att.data
        (receivedAttestations view pool) = .ok network

/-- A delivered single vote contributes its signer to the committee aggregate. -/
theorem AggregatesVote.includes {v : ValidatorIndex} {committee : CommitteeIndex}
    {att network : Attestation preset fork} {view : Set (Message preset fork)}
    -- The aggregator selects the vote and constructs the aggregate.
    (built : AggregatesVote first view committee att network)
    -- The vote reaches the aggregator.
    (received : .attestation att ∈ view)
    -- At the start of the run the vote names the voter alone.
    (single : getAttestingIndices first att = .ok [v]) :
    -- The aggregate retains the data.
    network.data = att.data ∧
      -- Its attesters include this voter.
      ∃ indices, getAttestingIndices first network = .ok indices ∧ v ∈ indices := by
  obtain ⟨pool, selected, construction⟩ := built
  have arrived := mem_receivedAttestations.mpr ⟨selected, received⟩
  split at construction
  · rename_i electra
    obtain ⟨committeeEq, built⟩ := construction
    obtain ⟨-, _, -, -, -, same, -⟩ := constructAggregateOfSingleAttestations_spec built
    obtain ⟨indices, read, members⟩ :=
      mem_getAttestingIndices_constructAggregateOfSingleAttestations electra built
    refine ⟨same, indices, read, (members v).mpr ?_⟩
    refine ⟨{ committeeIndex := committee, attesterIndex := v,
              data := att.data, signature := att.signature },
      List.mem_filterMap.mpr ⟨att, arrived, ?_⟩, rfl, rfl, rfl⟩
    simp [committeeEq, single]
  · obtain ⟨_, -, -, -, -, same, -⟩ := constructAggregate_spec construction
    obtain ⟨indices, read, members⟩ := mem_getAttestingIndices_constructAggregate construction
    exact ⟨same, indices, read, (members v).mpr
      ⟨att, arrived, rfl, [v], single, List.mem_singleton_self _⟩⟩

/-- An honest aggregator sends the vote's aggregate, and an honest proposer packs it in a block.

Both use the committees of `state` for the vote, and the run records the proposal slot. -/
def PacksVote
    (e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs) J)
    (state : BeaconState preset fork)
    (run : Run config checks { fork, state := first } { fork, state := last })
    (Δ deadline : ℕ) (committee : CommitteeIndex) (att : Attestation preset fork) : Prop :=
  -- An honest aggregator selects the vote and sends the result after the delivery delay.
  ∃ aggregator ∈ J, ∃ k network, deadline + Δ ≤ (e.world k).time ∧
    AggregatesVote state ((e.world k).view aggregator) committee att network ∧
    e.events k = .send aggregator (.attestation network) ∧
    -- The proposer has time to receive the aggregate before proposing.
    ∃ proposer ∈ J, ∃ later time j signed, (e.world k).time + Δ ≤ (e.world j).time ∧
      ProposalAt e proposer later time j signed ∧ ProposedSlot e run later proposer ∧
      -- The proposer's result for a group holding the aggregate is in the block body.
      ∃ group a, network ∈ group ∧
        JoinsVotes state ((e.world j).view proposer) group network.data ∧
        proposalAttestation ((e.world j).view proposer) group = some a ∧
        a ∈ signed.message.body.attestations.data

/-- An honest deadline vote whose aggregate a proposer packs in the run or its continuation. -/
def CoveredVoteThrough
    (e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs) J)
    (run : Run config checks { fork, state := first } { fork, state := last })
    {final : BeaconState preset fork}
    (tail : Run config checks { fork, state := last } { fork, state := final })
    (Δ : ℕ) (v : ValidatorIndex) (att : Attestation preset fork) : Prop :=
  -- The honest voter sends its vote at the deadline of its duty slot.
  v ∈ J ∧ ∃ slot committee deadline n indexed,
    VoteAt e v slot committee deadline n att indexed ∧
    IsAttestationDeadline fork config genesisTimeMs slot deadline ∧
    -- The duty slot lies in the voting epoch, even if the proposal comes later.
    computeEpochAtSlot preset slot = getCurrentEpoch last ∧
    -- A proposer packs its aggregate in the run or its continuation.
    PacksVote e first (run.append tail) Δ deadline committee att

/-- The proposer packs the honest deadline vote's aggregate before the run ends. -/
def CoveredVote
    (e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs) J)
    (run : Run config checks { fork, state := first } { fork, state := last })
    (Δ : ℕ) (v : ValidatorIndex) (att : Attestation preset fork) : Prop :=
  CoveredVoteThrough e run .nil Δ v att

/-- A run in one anchored epoch visits the state of the boundary block. -/
structure AnchoredRun
    (e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs) J)
    (run : Run config checks { fork, state := first } { fork, state := last })
    (root : Root) : Prop where
  /-- The run stays in the epoch. -/
  same : getCurrentEpoch first = getCurrentEpoch last
  /-- The boundary block belongs to this chain, with the state held by the honest store. -/
  boundary : ∃ state, AnchoredEpoch e (getCurrentEpoch last) root state ∧
    ∃ (pre : Run config checks { fork, state := first } { fork, state })
      (tail : Run config checks { fork, state } { fork, state := last }), run = pre.append tail

variable {root : Root} {Δ : ℕ}

/-- The vote names its slot, the anchored target, the first state's source and its signer. -/
theorem AnchoredRun.link_of_vote
    -- The run visits the boundary state of the anchored epoch.
    (anchored : AnchoredRun e run root)
    -- The buffer of mixes leaves room for the seed lookahead.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The voter is honest.
    {v : ValidatorIndex} (honest : v ∈ J)
    -- The voter sends this vote at the deadline for a slot of this epoch.
    {slot : Slot} {committee : CommitteeIndex} {deadline n : ℕ}
    {att : Attestation preset fork} {indexed : IndexedAttestation preset fork}
    (vote : VoteAt e v slot committee deadline n att indexed)
    -- The slot lies in this epoch.
    (inside : computeEpochAtSlot preset slot = getCurrentEpoch last)
    -- The send time is its deadline.
    (due : IsAttestationDeadline fork config genesisTimeMs slot deadline) :
    -- The vote names that slot and the anchored target.
    att.data.slot = slot ∧ att.data.target = { epoch := getCurrentEpoch last, root } ∧
      -- It names the justified checkpoint at the start of the run.
      att.data.source = first.currentJustifiedCheckpoint ∧
      -- The original vote has this signer alone.
      getAttestingIndices first att = .ok [v] := by
  obtain ⟨state, anchor, toBoundary, _, -⟩ := anchored.boundary
  obtain ⟨slotEq, target, source, single⟩ := anchor.link_of_vote honest vote inside due
  have boundaryEpoch : getCurrentEpoch state = getCurrentEpoch first :=
    (computeEpochAtSlot_computeStartSlotAtEpoch
      (UInt64.lt_iff_toNat_lt.mpr preset.slotsPerEpoch_toNat_pos) anchor.boundary).trans
        anchored.same.symm
  rw [(toBoundary.justification_of_same_epoch boundaryEpoch).1] at source
  refine ⟨slotEq, target, source, ?_⟩
  rw [← toBoundary.getAttestingIndices_eq_of_same_epoch apart boundaryEpoch
    (a := att) (by rw [slotEq, inside, anchored.same]), single]

/-- Follow the same vote from the committee state to a block of the run after that state. -/
private theorem PacksVote.included {state : BeaconState preset fork}
    {v : ValidatorIndex} {slot : Slot} {committee : CommitteeIndex} {deadline n : ℕ}
    {att : Attestation preset fork} {indexed : IndexedAttestation preset fork}
    -- The committee state is on the chain that leads to the run.
    (toFirst : Run config checks { fork, state } { fork, state := first })
    -- The buffer of mixes leaves room for the seed lookahead.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- Both messages travel within the delay.
    (sync : e.Synchronous Δ)
    -- Only the honest proposer can send its block first.
    (unforged : UnforgedProposals e)
    -- The voter is honest.
    (honest : v ∈ J)
    -- The voter sends this vote.
    (vote : VoteAt e v slot committee deadline n att indexed)
    -- The send time is the deadline.
    (due : IsAttestationDeadline fork config genesisTimeMs slot deadline)
    -- The committees come from a state in the voting epoch.
    (inside : computeEpochAtSlot preset att.data.slot = getCurrentEpoch state)
    -- That state reads the voter alone in the original message.
    (single : getAttestingIndices state att = .ok [v])
    -- The proposed block holds the result for the vote's group.
    (packed : PacksVote e state run Δ deadline committee att) :
    -- The run includes the vote for its target.
    run.IncludesTargetVote att.data.target v ∧
      -- A later proposal slot lies between the epochs of the endpoints.
      ∃ later, slot < later ∧ getCurrentEpoch first ≤ computeEpochAtSlot preset later ∧
        computeEpochAtSlot preset later ≤ getCurrentEpoch last := by
  obtain ⟨aggregator, honestAggregator, k, network, arrival, built, sent, proposer, honestProposer,
    later, time, j, signed, delivered, proposal, chain, group, a, selected, joins, result,
    listed⟩ := packed
  -- The voter reaches the aggregator, and the aggregate reaches the proposer.
  have received := vote.mem_view sync honest honestAggregator arrival
  obtain ⟨same, signers, computed, member⟩ := built.includes received single
  have seen := e.mem_view_of_send sync sent honestAggregator honestProposer
    (by rw [Nat.max_zero]; exact delivered)
  obtain ⟨data, indices, read, includes⟩ :=
    joins.includes selected seen result computed member
  have dataEq := data.trans same
  -- Recover the signed block from the slot recorded by the run.
  obtain ⟨before, after, engine, dueUpgrade, ok, applied⟩ :=
    proposal.applied_of_header_slot honestProposer unforged chain
  obtain ⟨pre, post, -⟩ := run.contains_split _ applied
  have tail := (Run.nil.snoc (Step.block engine signed dueUpgrade ok)).append post
  obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
  -- Validation bounds the age of the vote at this block, even if the run continues.
  obtain ⟨_, _, _, -, -, -, -, recent, epoch, -⟩ :=
    processBlock_attestation_checked apart blockRun.processedOk listed
  have inEpoch : computeEpochAtSlot preset a.data.slot = getCurrentEpoch state := by
    rw [dataEq, inside]
  rw [epoch, inEpoch] at recent
  have bound : (getCurrentEpoch before).toNat ≤ (getCurrentEpoch state).toNat + 1 := by
    rcases recent with previous | current
    · rw [previous, getPreviousEpoch_toNat]
      omega
    · rw [current]
      exact Nat.le_succ _
  -- Read the joined aggregate just before this step, along the chain from the committee state.
  have sameIndices := (toFirst.append pre).getAttestingIndices_eq_of_recent apart inEpoch bound
  refine ⟨⟨fork, before, _, engine, signed, dueUpgrade, ok, applied, a, listed,
    by rw [dataEq], indices, sameIndices.trans read, includes⟩, later, ?_, ?_⟩
  · -- The two deliveries put the proposal strictly after the voting deadline.
    by_contra late
    have earlier := UInt64.not_lt.mp late
    obtain ⟨start, offset, startOk, _, deadlineEq⟩ := due
    obtain ⟨laterStart, laterOk, timeEq⟩ := proposal.atStart
    obtain ⟨other, otherOk, _, le⟩ := exists_timeAtSlotMs_of_le earlier startOk
    rw [laterOk, Except.ok.injEq] at otherOk
    subst other
    have := UInt64.le_iff_toNat_le.mp le
    have := proposal.atTime
    have := sync.1
    omega
  · rw [← proposal.inSlot, (processBlock_parentRoot blockRun.processedOk).1]
    exact ⟨currentEpoch_le_of_chainSteps pre.chainSteps,
      currentEpoch_le_of_chainSteps tail.chainSteps⟩

/-- The combined run includes a covered vote, with its anchored source and target. -/
theorem AnchoredRun.included_append {v : ValidatorIndex} {att : Attestation preset fork}
    {final : BeaconState preset fork}
    {tail : Run config checks { fork, state := last } { fork, state := final }}
    -- The run and the network agree on the boundary block.
    (anchored : AnchoredRun e run root)
    -- The buffer of mixes leaves room for the seed lookahead.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- Both messages travel within the delay.
    (sync : e.Synchronous Δ)
    -- Only the honest proposer can send its block first.
    (unforged : UnforgedProposals e)
    -- A proposer packs the aggregate of the vote in the run or its continuation.
    (covered : CoveredVoteThrough e run tail Δ v att) :
    -- The combined run includes the vote for the boundary of the voting epoch.
    (run.append tail).IncludesTargetVote { epoch := getCurrentEpoch last, root } v ∧
      -- The source is the justified checkpoint at the start of that epoch's run.
      att.data.source = first.currentJustifiedCheckpoint ∧
      -- The proposal follows the vote and lies within the combined run's epochs.
      ∃ later, att.data.slot < later ∧ getCurrentEpoch last ≤ computeEpochAtSlot preset later ∧
        computeEpochAtSlot preset later ≤ getCurrentEpoch final := by
  obtain ⟨honest, slot, committee, deadline, n, indexed, vote, due, inside, packed⟩ := covered
  obtain ⟨slotEq, target, source, single⟩ := anchored.link_of_vote apart honest vote inside due
  have epoch : computeEpochAtSlot preset att.data.slot = getCurrentEpoch first := by
    rw [slotEq, inside, anchored.same]
  obtain ⟨included, later, lt, low, high⟩ :=
    packed.included Run.nil apart sync unforged honest vote due epoch single
  rw [anchored.same] at low
  exact ⟨target ▸ included, source, later, slotEq ▸ lt, low, high⟩

/-- A covered vote reaches a later block of its own epoch, with the link of the run. -/
theorem AnchoredRun.included {v : ValidatorIndex} {att : Attestation preset fork}
    -- The run and the network agree on the boundary block.
    (anchored : AnchoredRun e run root)
    -- The buffer of mixes leaves room for the seed lookahead.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- Both messages travel within the delay.
    (sync : e.Synchronous Δ)
    -- Only the honest proposer can send its block first.
    (unforged : UnforgedProposals e)
    -- The vote has a committee aggregator and a proposer that includes the aggregate.
    (covered : CoveredVote e run Δ v att) :
    -- The run includes the voter's target vote.
    run.IncludesTargetVote { epoch := getCurrentEpoch last, root } v ∧
      -- The vote has the source held at the start of the run.
      att.data.source = first.currentJustifiedCheckpoint ∧
      -- Its slot precedes a slot of this epoch, so it cannot be the last one.
      ∃ later, att.data.slot < later ∧ computeEpochAtSlot preset later = getCurrentEpoch last := by
  obtain ⟨included, source, later, lt, low, high⟩ :=
    anchored.included_append (tail := .nil) apart sync unforged covered
  exact ⟨included, source, later, lt, UInt64.le_antisymm high low⟩

/-- A run after an anchored boundary includes each tracked voter's packed vote for the slot. -/
theorem AnchoredEpoch.included_of_packed_votes {slot : Slot} {state : BeaconState preset fork}
    -- The network agrees on the boundary of the voting epoch.
    (anchored : AnchoredEpoch e (computeEpochAtSlot preset slot) root state)
    -- The boundary state leads to the first state of this run on the same fork.
    (toFirst : Run config checks { fork, state } { fork, state := first })
    -- The payment run, on the same fork.
    (run : Run config checks { fork, state := first } { fork, state := last })
    -- The buffer of mixes leaves room for the seed lookahead.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- Both messages travel within the delay.
    (sync : e.Synchronous Δ)
    -- Only the honest proposer can send its block first.
    (unforged : UnforgedProposals e)
    -- The tracked voters are honest.
    {voters : Finset ValidatorIndex} (honest : ∀ v ∈ voters, v ∈ J)
    -- Each sends its vote at the deadline and a proposer packs its group.
    (covered : ∀ v ∈ voters, ∃ committee deadline n att indexed,
      VoteAt e v slot committee deadline n att indexed ∧
      IsAttestationDeadline fork config genesisTimeMs slot deadline ∧
      PacksVote e state run Δ deadline committee att) :
    -- A block of the run includes each target vote, possibly in the next epoch.
    ∀ v ∈ voters, run.IncludesTargetVote { epoch := computeEpochAtSlot preset slot, root } v := by
  intro v member
  obtain ⟨committee, deadline, n, att, indexed, vote, due, packed⟩ := covered v member
  obtain ⟨slotEq, target, -, single⟩ := anchored.link_of_vote (honest v member) vote rfl due
  have epoch : computeEpochAtSlot preset att.data.slot = getCurrentEpoch state := by
    rw [slotEq]
    exact (computeEpochAtSlot_computeStartSlotAtEpoch
      (UInt64.lt_iff_toNat_lt.mpr preset.slotsPerEpoch_toNat_pos) anchored.boundary).symm
  exact target ▸ (packed.included toFirst apart sync unforged (honest v member) vote due
    epoch single).1

/-- One delay covers the vote of each voter outside this epoch's missed set. -/
structure VoteCoverage
    (e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs) J)
    (run : Run config checks { fork, state := first } { fork, state := last })
    (root : Root) (voters missed : Finset ValidatorIndex) : Prop where
  /-- The network and chain share the boundary state. -/
  anchored : AnchoredRun e run root
  /-- Only the honest proposer can send its block first. -/
  unforged : UnforgedProposals e
  /-- The same delay applies to all the covered votes. -/
  covered : ∃ Δ, e.Synchronous Δ ∧ ∀ v ∈ voters \ missed, ∃ att, CoveredVote e run Δ v att

variable {voters missed : Finset ValidatorIndex}

/-- Every voter outside the missed set has its target vote included in the run. -/
theorem VoteCoverage.included
    -- The epoch covers every voter outside its missed set.
    (coverage : VoteCoverage e run root voters missed)
    -- The buffer of mixes leaves room for the seed lookahead.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) :
    -- The run includes a vote for the anchored target from each of them.
    ∀ v ∈ voters \ missed, run.IncludesTargetVote { epoch := getCurrentEpoch last, root } v := by
  obtain ⟨Δ, sync, covered⟩ := coverage.covered
  intro v member
  obtain ⟨att, vote⟩ := covered v member
  exact (coverage.anchored.included apart sync coverage.unforged vote).1

/-- After a covered quorum, honest votes in the next anchored epoch use its target as source. -/
theorem VoteCoverage.next_source
    -- The first epoch covers every voter outside its missed set.
    (coverage : VoteCoverage e run root voters missed)
    -- The buffer of mixes leaves room for the seed lookahead.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The first epoch is at or after Altair.
    (altair : .altair ≤ fork)
    -- It ends at its last slot.
    (lastSlot : (last.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    -- It is past the first two epochs.
    (late : GENESIS_EPOCH + 1 < getCurrentEpoch last)
    -- The last state reads the anchored root.
    (rootOk : getBlockRoot last (getCurrentEpoch last) = .ok root)
    -- The covered voters are unslashed at that state.
    (unslashed : ∀ v ∈ voters \ missed, (last.validators.data[v.toNat]?).map (·.slashed) =
      some false)
    -- They hold two thirds of the active stake, with effective balances.
    (quorum : 2 * stake (fun index => balanceAt last index.toNat)
        (getActiveValidatorIndices last (getCurrentEpoch last)).toFinset ≤
      3 * stake (fun index => balanceAt last index.toNat) (voters \ missed))
    {nextFork : Fork} {nextFirst nextLast : BeaconState preset nextFork}
    -- The slot step that ends the first epoch starts the next run.
    (advanced : advanceSlotAcross config checks { fork, state := last } =
      .ok { fork := nextFork, state := nextFirst })
    {nextRun : Run config checks { fork := nextFork, state := nextFirst }
      { fork := nextFork, state := nextLast }}
    {sources' : BlockSources preset nextFork} {anchorState' : BeaconState preset nextFork}
    {anchorBlock' : BeaconBlock preset nextFork} {assignment' : Assignment preset}
    {J' : Set ValidatorIndex} {e' : Execution (honestForkChoice config checks sources'
      anchorState' anchorBlock' assignment' genesisTimeMs) J'} {nextRoot : Root}
    -- The next boundary state lies on that continuation.
    (anchored : AnchoredRun e' nextRun nextRoot)
    -- An honest validator votes in that epoch.
    {v : ValidatorIndex} (honest : v ∈ J')
    {slot : Slot} {committee : CommitteeIndex} {deadline n : ℕ}
    {att : Attestation preset nextFork} {indexed : IndexedAttestation preset nextFork}
    -- The vote comes from the next execution.
    (vote : VoteAt e' v slot committee deadline n att indexed)
    -- Its slot belongs to the next run's epoch.
    (inside : computeEpochAtSlot preset slot = getCurrentEpoch nextLast)
    -- The voter sends it at the deadline.
    (due : IsAttestationDeadline nextFork config genesisTimeMs slot deadline) :
    -- The vote links the justified checkpoint of the first epoch to the next boundary.
    att.data.source = { epoch := getCurrentEpoch last, root } ∧
      att.data.target = { epoch := getCurrentEpoch nextLast, root := nextRoot } := by
  have justified := run.currentJustified_of_included apart altair coverage.anchored.same lastSlot
    late rootOk (coverage.included apart) unslashed quorum advanced
  obtain ⟨-, target, source, -⟩ := anchored.link_of_vote apart honest vote inside due
  exact ⟨source.trans justified, target⟩

open scoped Classical in
/-- Covered quorums make the first checkpoint final unless both later epochs reach quorum. -/
theorem VoteCoverage.finalized_of_delayed_votes
    -- The first epoch covers every voter outside its missed set.
    (coverage : VoteCoverage e run root voters missed)
    -- The history holds two epochs of roots.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The buffer of mixes leaves room for the seed lookahead.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The first epoch is at or after Altair.
    (altair : .altair ≤ fork)
    -- It ends at its last slot.
    (lastSlot : (last.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    -- It is past the first two epochs.
    (late : GENESIS_EPOCH + 1 < getCurrentEpoch last)
    -- The last state reads the anchored root.
    (rootOk : getBlockRoot last (getCurrentEpoch last) = .ok root)
    -- The covered voters are unslashed at that state.
    (unslashed : ∀ v ∈ voters \ missed, (last.validators.data[v.toNat]?).map (·.slashed) =
      some false)
    -- They hold at least two thirds of the active stake, with effective balances.
    (quorum : 2 * stake (fun index => balanceAt last index.toNat)
        (getActiveValidatorIndices last (getCurrentEpoch last)).toFinset ≤
      3 * stake (fun index => balanceAt last index.toNat) (voters \ missed))
    {nextFork : Fork} {nextFirst nextLast : BeaconState preset nextFork}
    -- The slot step that ends the first epoch starts the next run.
    (advanced : advanceSlotAcross config checks { fork, state := last } =
      .ok { fork := nextFork, state := nextFirst })
    {nextRun : Run config checks { fork := nextFork, state := nextFirst }
      { fork := nextFork, state := nextLast }}
    {sources' : BlockSources preset nextFork} {anchorState' : BeaconState preset nextFork}
    {anchorBlock' : BeaconBlock preset nextFork} {assignment' : Assignment preset}
    {J' : Set ValidatorIndex} {e' : Execution (honestForkChoice config checks sources'
      anchorState' anchorBlock' assignment' genesisTimeMs) J'} {nextRoot : Root}
    -- The second run visits the boundary state of its anchored epoch.
    (anchored : AnchoredRun e' nextRun nextRoot)
    -- The second run ends at the last slot of its epoch.
    (nextSlot : (nextLast.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    -- Its last state reads the second anchored root.
    (nextRootOk : getBlockRoot nextLast (getCurrentEpoch nextLast) = .ok nextRoot)
    {thirdFirst third : BeaconState preset nextFork}
    -- The step into the third epoch keeps the fork of the second epoch.
    (nextStep : advanceSlotAcross config checks { fork := nextFork, state := nextLast } =
      .ok { fork := nextFork, state := thirdFirst })
    -- The third run starts at the result of that step.
    (tail : Run config checks { fork := nextFork, state := thirdFirst }
      { fork := nextFork, state := third })
    -- It stays in the third epoch.
    (thirdSame : getCurrentEpoch thirdFirst = getCurrentEpoch third)
    -- It ends at that epoch's last slot.
    (thirdSlot : (third.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    -- The second execution delivers both messages within the delay.
    (sync : e'.Synchronous Δ)
    -- Only the honest proposer can send its block first.
    (unforged : UnforgedProposals e')
    {nextVoters : Finset ValidatorIndex}
    -- Each voter votes at its deadline in the second epoch, and its aggregate lands in either run.
    (covered : ∀ v ∈ nextVoters, ∃ att,
      CoveredVoteThrough e' nextRun ((Run.nil.snoc (.slot nextStep)).append tail) Δ v att)
    -- These voters are unslashed at the end of the third epoch.
    (clean : ∀ v ∈ nextVoters, (third.validators.data[v.toNat]?).map (·.slashed) = some false)
    -- Their effective balances cover at least two thirds of the active stake then.
    (enough : 2 * stake (fun index => balanceAt third index.toNat)
        (getActiveValidatorIndices third (getCurrentEpoch third)).toFinset ≤
      3 * stake (fun index => balanceAt third index.toNat) nextVoters)
    {after : ForkedBeaconState preset}
    -- The step at the end of the third epoch succeeds.
    (thirdStep : advanceSlotAcross config checks { fork := nextFork, state := third } = .ok after) :
    -- Only two current quorums at the later epoch ends select the second checkpoint.
    after.state.finalizedCheckpoint =
      if CurrentTargetQuorum nextLast ∧ CurrentTargetQuorum third then
        { epoch := getCurrentEpoch nextLast, root := nextRoot }
      else { epoch := getCurrentEpoch last, root } := by
  refine run.finalized_of_delayed_included window apart altair coverage.anchored.same lastSlot late
    rootOk (coverage.included apart) unslashed quorum advanced nextRun anchored.same nextSlot
    nextRootOk nextStep tail thirdSame thirdSlot ?_ clean enough thirdStep
  -- Keep the epoch step between the two runs in which the second votes can arrive.
  rw [Run.snoc_append_eq]
  intro v member
  obtain ⟨att, vote⟩ := covered v member
  exact (anchored.included_append apart sync unforged vote).1

end EthLib.Consensus.Models.Network

namespace EthLib.Consensus

open Base Models.Network Networking.Gossip Networking.Gossip.ValidationResult

variable {preset : Preset} {fork : Fork} {config : Config}

/-! ## A minimum list of aggregates accepted at different stores -/

/-- The state of a cover can read the signers of each input aggregate from Electra. -/
theorem Models.Network.CoversPool.getAttestingIndices_ok
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    {state : BeaconState preset fork} {view : Set (Message preset fork)}
    {pool : List (Attestation preset fork)} {body : Attestations preset fork}
    -- The list covers the delivered aggregates.
    (covers : CoversPool state view pool body)
    -- The aggregate belongs to the pool.
    {a : Attestation preset fork} (member : a ∈ pool) :
    -- Its committee and its bits give a list of signers.
    ∃ indices, getAttestingIndices state a = .ok indices := by
  obtain ⟨_, _, _, received, joins, _⟩ := covers a member
  -- Each delivered input names one committee and has one bit per seat.
  unfold JoinsVotes at joins
  simp only [dite_eq_left electra] at joins
  obtain ⟨index, committee, named, found, sized⟩ := joins.2.1 a received
  obtain ⟨here, read⟩ := committeeAttesters_ok sized
  refine ⟨sortedSet here, ?_⟩
  simp only [getAttestingIndices_of_electra electra, named, committeesAttesters, found,
    bind, Except.bind, read, pure, Except.pure, List.append_nil]

/-- Conditions on one vote at the start of a block's attestation list. -/
structure Store.VoteInclusionConditions (config : Config) (store : Store preset fork)
    (anchorState first : BeaconState preset fork) (parentRoot : Root) (data : AttestationData) :
    Prop where
  /-- From Gloas, for a vote with a nonzero index, the anchor keeps the transition invariant. -/
  anchor : .glamsterdam ≤ fork → data.index ≠ 0 → Invariant anchorState
  /-- From Gloas, for a vote with a nonzero index, the anchor state has a nonzero root. -/
  anchorRoot : .glamsterdam ≤ fork → data.index ≠ 0 →
    Serialization.Ssz.SszType.hashTreeRoot anchorState ≠ .ok (Vector.replicate 32 0)
  /-- From Gloas, a vote with a nonzero index is after the slot of the anchor state. -/
  afterAnchor : .glamsterdam ≤ fork → data.index ≠ 0 → anchorState.slot < data.slot
  /-- The proposer holds the voted block. -/
  votedHeld : data.beaconBlockRoot ∈ store.blocks
  /-- The chain of the including block's parent has the vote's target checkpoint. -/
  parentTarget : store.getCheckpointBlock parentRoot data.target.epoch = .ok data.target.root
  /-- The vote state is before the seed's mix of the target epoch is written again. -/
  voteInRing : ∀ state,
    store.blockStateAtEpoch config .bls data.beaconBlockRoot data.target.epoch = .ok state →
    (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      data.target.epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat
  /-- The state after slashings is before the seed's mix of the target epoch is written again. -/
  blockInRing : (getCurrentEpoch first).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
    data.target.epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat
  /-- The target is in the current or previous epoch. -/
  recent : data.target.epoch = getPreviousEpoch first ∨ data.target.epoch = getCurrentEpoch first
  /-- The minimum inclusion delay has passed. -/
  early : data.slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat ≤ first.slot.toNat
  /-- The vote predates the block. -/
  past : data.slot.toNat < first.slot.toNat
  /-- The source is the justified checkpoint for the target epoch. -/
  source : data.source =
    if data.target.epoch = getCurrentEpoch first then first.currentJustifiedCheckpoint
    else first.previousJustifiedCheckpoint

/-- From Electra a minimum gossip cover passes and flags matching voters, or stores collide. -/
theorem Store.ForwardReachableWith.foldlM_processAttestation_of_coversPool
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- Each signed aggregate names its own gossip store.
    {signedAggregates : List (SignedAggregateAndProof preset fork)}
    {gossipStore : SignedAggregateAndProof preset fork → Store preset fork}
    {view : Set (Models.Network.Message preset fork)}
    {anchorState parent advanced input proposersDone first : BeaconState preset fork}
    {anchorBlock inclusion : BeaconBlock preset fork} {store : Store preset fork}
    {engine : ExecutionEngine preset fork} {budget scoreBound : Nat}
    -- The anchor block is at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The handlers build the proposer's store from the anchor with BLS checks.
    (reached : Store.ForwardReachableWith config .bls anchorState anchorBlock store)
    -- Each gossip store has the same anchor and checks, and accepts its aggregate.
    (accepted : ∀ signed ∈ signedAggregates,
      Store.ForwardReachableWith config .bls anchorState anchorBlock (gossipStore signed) ∧
      ∃ (seen : Seen) (statuses : PayloadStatuses) (currentTimeMs : UInt64),
        validateAggregateAndProof config .bls seen (gossipStore signed) statuses signed
          currentTimeMs = .ok .accept)
    -- The proposer's store holds the state of the parent of the including block.
    (parentHeld : store.blockStates[inclusion.parentRoot]? = some parent)
    -- The slots up to the including block take the parent state to `advanced`.
    (slotsOk : processSlots config .bls parent inclusion.slot = .ok advanced)
    -- The including block starts its operations at `input`.
    (started : OperationsInput config .bls engine advanced inclusion input)
    -- Its proposer slashings run first.
    (proposers : inclusion.body.proposerSlashings.data.toList.foldlM
      (processProposerSlashing config .bls) input = .ok proposersDone)
    -- Its attester slashings then give the state before the first attestation.
    (slashings : inclusion.body.attesterSlashings.data.toList.foldlM
      (processAttesterSlashing config .bls) proposersDone = .ok first)
    -- The block's list covers the inputs, which hold one aggregate per committee and data.
    (covers : CoversPool first view (signedAggregates.map (·.message.aggregate))
      inclusion.body.attestations)
    -- It has exactly one entry per distinct data value.
    (minimum : inclusion.body.attestations.data.size =
      ((signedAggregates.map (·.message.aggregate)).map (·.data)).dedup.length)
    -- The preset allows fewer than `2^24` committees in an epoch, as mainnet and minimal do.
    (small : (max 1 preset.MAX_COMMITTEES_PER_SLOT).toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 24)
    -- The preset shuffles with at least one round, as mainnet and minimal do.
    (shuffles : preset.SHUFFLE_ROUND_COUNT ≠ 0)
    -- The preset fixes activity at least as far ahead as the seed, as mainnet and minimal do.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The vote conditions hold for the data of every input at the state after slashings.
    (votes : ∀ data ∈ (signedAggregates.map (·.message.aggregate)).map (·.data),
      store.VoteInclusionConditions config anchorState first inclusion.parentRoot data)
    -- The buffer of block roots reaches the previous epoch.
    (roots : preset.RootsReachPreviousEpoch)
    -- From Gloas it covers two epochs.
    (window : .glamsterdam ≤ fork →
      2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The block slot plus the length of that buffer fits.
    (slotRoom : first.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    -- The increment of effective balance is positive.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- Its product with the reward factor fits.
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- The state after slashings is within the budget and the score bound.
    (holds : WithinBudget budget scoreBound first)
    -- Its participation lists match the registry.
    (participation : ParticipationMatches first)
    -- From Gloas each payment has room for the validators that may weigh it.
    (paid : PaymentRoom first)
    -- The proposer is in the registry.
    (proposer : ∃ index, getBeaconProposerIndex first = .ok index ∧
      index.toNat < first.validators.data.size)
    -- The budget leaves one proposer share per entry and room for each validator's rewards.
    (room : budget + inclusion.body.attestations.data.size * (first.validators.data.size *
      (64 * preset.baseRewardCeiling) / 448) +
        first.validators.data.size * (64 * preset.baseRewardCeiling) < 2 ^ 64) :
    -- All attestation steps succeed with the parent slot read before the header update.
    (∃ after, inclusion.body.attestations.data.toList.foldlM
      (processAttestation config .bls · advanced.latestBlockHeader.slot ·) first = .ok after ∧
      -- Take any input aggregate whose target root matches the state after slashings.
      ∀ a ∈ signedAggregates.map (·.message.aggregate),
        getBlockRoot first a.data.target.epoch = .ok a.data.target.root →
        -- Every one of its attesters has the target flag of that epoch after the list.
        ∀ indices, getAttestingIndices first a = .ok indices →
          ∀ index ∈ indices, TargetFlagAt (recentParticipation after
            (Nat.le_trans (by decide) electra) (a.data.target.epoch == getCurrentEpoch first))
            index.toNat) ∨
    -- Or a gossip store and the proposer's store hold different blocks at one root.
    ∃ signed ∈ signedAggregates, ∃ root collision,
      Store.findBlockCollision (gossipStore signed) store [root] = some collision := by
  by_cases collides : ∃ signed ∈ signedAggregates, ∃ root collision,
      Store.findBlockCollision (gossipStore signed) store [root] = some collision
  · exact .inr collides
  refine .inl ?_
  have positive : 0 < first.validators.data.size := by
    obtain ⟨_, _, inside⟩ := proposer
    omega
  have twoSlots := roots.twoSlots
  have reach := roots.reach
  have fitsRoots := preset.SLOTS_PER_HISTORICAL_ROOT.toNat_lt
  let entries := inclusion.body.attestations.data.toList
  -- Mark the voters of each joined entry at the state after slashings.
  obtain ⟨after, folded, flagged⟩ := foldlM_processAttestation_of_accepted_from
    (config := config) (state := first) (parentSlot := advanced.latestBlockHeader.slot)
    (items := entries) (attestations := entries) (Nat.le_trans (by decide) electra)
    increment scaled positive (by omega) (by omega)
    (fun entry index =>
      getBlockRoot first entry.data.target.epoch = .ok entry.data.target.root ∧
        ∃ indices, getAttestingIndices first entry = .ok indices ∧ index ∈ indices)
    (fun entry => entry.data.target.epoch == getCurrentEpoch first)
    (List.forall₂_same.mpr fun entry member funds block shaped funded matched payments enough
        earlier prefixOk => by
      obtain ⟨listed, distinct, joined⟩ :=
        covers.join_of_mem electra minimum (Array.mem_toList_iff.mp member)
      have vote := votes _ listed
      -- Filter the signed inputs before projecting out the aggregates so each keeps its store.
      let group := signedAggregates.filter fun signed =>
        decide (signed.message.aggregate.data = entry.data)
      have same : ∀ signed ∈ group, signed.message.aggregate.data = entry.data :=
        fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
      have project : voteGroup (signedAggregates.map (·.message.aggregate)) entry.data =
          group.map (·.message.aggregate) := List.filter_map
      rw [project] at joined distinct
      -- The prefix changes only balances, participation and pending payments.
      have unchanged : getAttestingIndices block entry = getAttestingIndices first entry := by
        obtain ⟨_, _, _, _, rfl⟩ := shaped
        apply getAttestingIndices_eq_of_eq <;> rfl
      obtain ⟨balances, previous, current, pending, rfl⟩ := shaped
      have step := reached.processAttestation_onChainAggregate_of_gossip electra same
        (gossipStore := gossipStore) (fun signed h => accepted signed (List.mem_filter.mp h).1)
        small shuffles distinct joined anchorSlot vote.anchor vote.anchorRoot
        vote.afterAnchor vote.votedHeld vote.parentTarget parentHeld slotsOk
        started proposers slashings prefixOk lookahead vote.voteInRing vote.blockInRing
        roots window slotRoom increment scaled funded matched enough vote.recent
        vote.early vote.past vote.source payments proposer
      obtain ⟨middle, processed, flags⟩ := step.resolve_right fun ⟨signed, h, found⟩ =>
        collides ⟨signed, (List.mem_filter.mp h).1, found⟩
      exact ⟨middle, processed, fun index ⟨root, indices, read, inside⟩ =>
        flags indices (unchanged.trans read) root index inside⟩)
    first 0 (DiffersByAttestationWrites.refl first) [] rfl
    (by rwa [Nat.zero_mul, Nat.add_zero]) participation
    paid (by simpa only [Nat.zero_add, entries, Array.length_toList] using room)
  refine ⟨after, folded, ?_⟩
  intro a member rooted indices read index inside
  -- Coverage transfers the final flag of the joined entry to each input voter.
  obtain ⟨entry, listed, same, _, _, _, voters, computed, members⟩ := covers a member
  have included := (members index).mpr
    ⟨a, List.mem_filter.mpr ⟨member, decide_eq_true rfl⟩, indices, read, inside⟩
  have kept := flagged entry (Array.mem_toList_iff.mpr listed) index
  rw [same] at kept
  exact kept ⟨rooted, voters, computed, included⟩

end EthLib.Consensus
