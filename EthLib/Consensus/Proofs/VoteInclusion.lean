module

public import EthLib.Consensus.Proofs.ForkChoice.AnchoredVote
public import EthLib.Consensus.Proofs.ForkChoice.ProposalRun
public import EthLib.Consensus.Proofs.VotePacking
public import EthLib.Consensus.Proofs.Transition.IncludedJustification
import EthLib.Consensus.Proofs.HonestAggregation
import EthLib.Consensus.Proofs.Transition.EpochAttesters
import EthLib.Consensus.Proofs.Transition.EpochReads

/-!
# Honest votes that reach the blocks of an anchored epoch

A vote reaches a committee aggregator, and a later proposer includes its aggregate.

[Gasper, §8.3][gasper] discusses the delay from a vote to its inclusion.

[EIP-7045][delay] extends inclusion through the next epoch.

That is too late for the justification at the end of this epoch.

[gasper]: https://arxiv.org/pdf/2003.03052v3
[delay]: https://eips.ethereum.org/EIPS/eip-7045#extended-max-inclusion-slot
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
noncomputable def receivedSingles (config : Config) (electra : .pectra ≤ fork)
    (first : BeaconState preset fork) (view : Set (Message preset fork))
    (committee : CommitteeIndex) (pool : List (Attestation preset fork)) :
    List (SingleAttestation fork) :=
  (receivedAttestations view pool).filterMap fun a =>
    if getCommitteeIndices (a.committeeBits electra) = [committee] then
      match getAttestingIndices config first a with
      | .ok [v] =>
        -- From PQ the single holds zero bytes, which the aggregation never reads.
        some { committeeIndex := committee, attesterIndex := v,
               data := a.data, signature := a.signature,
               xmssSignature := fun _ => Vector.replicate _ 0 }
      | _ => none
    else none

/-- The aggregator selects the vote and constructs the aggregate from received messages. -/
def AggregatesVote (config : Config) (first : BeaconState preset fork)
    (view : Set (Message preset fork)) (committee : CommitteeIndex)
    (att network : Attestation preset fork) : Prop :=
  ∃ pool, att ∈ pool ∧
    if electra : .pectra ≤ fork then
      -- From Electra the input names the voter and committee outside the signed data.
      getCommitteeIndices (att.committeeBits electra) = [committee] ∧
      constructAggregateOfSingleAttestations config first att.data committee
        (receivedSingles config electra first view committee pool) = .ok network
    else
      -- Before Electra each attestation carries its committee's bits.
      constructAggregate config first (Nat.lt_of_not_le electra) att.data
        (receivedAttestations view pool) = .ok network

/-- A delivered single vote contributes its signer to the committee aggregate. -/
theorem AggregatesVote.includes {v : ValidatorIndex} {committee : CommitteeIndex}
    {att network : Attestation preset fork} {view : Set (Message preset fork)}
    -- The aggregator selects the vote and constructs the aggregate.
    (built : AggregatesVote config first view committee att network)
    -- The vote reaches the aggregator.
    (received : .attestation att ∈ view)
    -- At the start of the run the vote names the voter alone.
    (single : getAttestingIndices config first att = .ok [v]) :
    -- The aggregate retains the data.
    network.data = att.data ∧
      -- Its attesters include this voter.
      ∃ indices, getAttestingIndices config first network = .ok indices ∧ v ∈ indices := by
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
              data := att.data, signature := att.signature,
              xmssSignature := fun _ => Vector.replicate _ 0 },
      List.mem_filterMap.mpr ⟨att, arrived, ?_⟩, rfl, rfl, rfl⟩
    simp [committeeEq, single]
  · obtain ⟨_, -, -, -, -, same, -⟩ := constructAggregate_spec construction
    obtain ⟨indices, read, members⟩ := mem_getAttestingIndices_constructAggregate construction
    exact ⟨same, indices, read, (members v).mpr
      ⟨att, arrived, rfl, [v], single, List.mem_singleton_self _⟩⟩

/-- An honest vote with time for both deliveries and a proposal that holds its aggregate's group.

The chain records the slot of the proposal, which may follow other blocks in the same epoch. -/
def CoveredVote
    (e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs) J)
    (run : Run config checks { fork, state := first } { fork, state := last })
    (Δ : ℕ) (v : ValidatorIndex) (att : Attestation preset fork) : Prop :=
  -- The voter sends a vote for a slot in this epoch.
  v ∈ J ∧ ∃ slot committee deadline n indexed,
    VoteAt e v slot committee deadline n att indexed ∧
    IsAttestationDeadline fork config genesisTimeMs slot deadline ∧
    computeEpochAtSlot preset slot = getCurrentEpoch last ∧
    -- An honest aggregator selects the vote and sends the result after the delivery delay.
    ∃ aggregator ∈ J, ∃ k network, deadline + Δ ≤ (e.world k).time ∧
      AggregatesVote config first ((e.world k).view aggregator) committee att network ∧
      e.events k = .send aggregator (.attestation network) ∧
      -- The proposer has time to receive the aggregate before proposing.
      ∃ proposer ∈ J, ∃ later time j signed, (e.world k).time + Δ ≤ (e.world j).time ∧
        ProposalAt e proposer later time j signed ∧ ProposedSlot e run later proposer ∧
        -- The proposer's result for a group holding the aggregate is in the block body.
        ∃ group a, network ∈ group ∧
          JoinsVotes config first ((e.world j).view proposer) group network.data ∧
          proposalAttestation ((e.world j).view proposer) group = some a ∧
          a ∈ signed.message.body.attestations.data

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
      getAttestingIndices config first att = .ok [v] := by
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
  obtain ⟨honest, slot, committee, deadline, n, indexed, vote, due, inside,
    aggregator, honestAggregator, k, network, arrival, built, sent, proposer, honestProposer,
    later, time, j, signed, delivered, proposal, chain, group, a, selected, joins, result,
    listed⟩ := covered
  obtain ⟨slotEq, target, source, single⟩ := anchored.link_of_vote apart honest vote inside due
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
  have beforeEpoch : getCurrentEpoch before = getCurrentEpoch first :=
    UInt64.le_antisymm (UInt64.le_trans (currentEpoch_le_of_chainSteps tail.chainSteps)
      (UInt64.le_of_eq anchored.same.symm)) (currentEpoch_le_of_chainSteps pre.chainSteps)
  -- The pre-block state reads the same attesters as the first state of the epoch.
  have inEpoch : computeEpochAtSlot preset a.data.slot = getCurrentEpoch first := by
    rw [dataEq, slotEq, inside, anchored.same]
  have sameIndices := pre.getAttestingIndices_eq_of_same_epoch apart beforeEpoch inEpoch
  refine ⟨⟨fork, before, after, engine, signed, dueUpgrade, ok, applied, a, listed,
    by rw [dataEq, target], indices, sameIndices.trans read, includes⟩, source, later, ?_, ?_⟩
  · -- The two deliveries put the proposal strictly after the voting deadline.
    rw [slotEq]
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
  · obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    rw [← proposal.inSlot, (processBlock_parentRoot blockRun.processedOk).1]
    exact beforeEpoch.trans anchored.same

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

end EthLib.Consensus.Models.Network
