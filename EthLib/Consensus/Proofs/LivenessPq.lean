module

public import EthLib.Consensus.Proofs.LivenessWindow
import EthLib.Consensus.Proofs.Participation
import EthLib.Consensus.Proofs.PlausibleLivenessSteps

/-!
# Proofs: from PQ an honest continuation of one epoch gathers the votes of its early slots

From PQ a block carries a vote only `MIN_ATTESTATION_INCLUSION_DELAY_PQ` slots after its slot.

Here the blocks carry votes of the current epoch only.

So the votes of the last slots of an epoch never count for its justification.

The other slots gather their votes, as they do before PQ for all slots but the last.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Serialization.Ssz Serialization.Ssz.SszType Cryptography.Xmss
  Cryptography.Vrf

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## Votes of the current epoch only -/

/-- The selector that takes no slot of the previous epoch. -/
def noLateSlot : Slot → Prop := fun _ => False

/-- Without previous-epoch slots, a slot of the window is in the current epoch. -/
theorem IncludableSlot.current {gap : Nat} {fork : Fork} {state : BeaconState preset fork}
    {slot : Slot} (includable : IncludableSlot noLateSlot gap state slot) :
    computeEpochAtSlot preset slot = getCurrentEpoch state :=
  includable.1.resolve_right fun ⟨_, late⟩ => late

/-- Without previous-epoch slots, an honest recent vote is an honest vote of the current epoch. -/
theorem HonestRecentVote.toHonest {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64}
    {fork : Fork} {state : BeaconState preset fork} {vote : ValidatorIndex × AttestationData}
    (recentVote : HonestRecentVote config honest payloadVote noLateSlot state vote) :
    HonestVote config honest payloadVote state vote := by
  -- The target epoch is the current one, since no previous-epoch slot is taken.
  have target : vote.2.target.epoch = getCurrentEpoch state :=
    recentVote.recent.resolve_right fun ⟨_, late⟩ => late
  refine ⟨recentVote.honest, recentVote.slot.trans target, recentVote.head, ?_, target, ?_, ?_⟩
  · -- The source of a vote for the current epoch is the current justified checkpoint.
    have source := recentVote.source
    rw [ite_eq_left target] at source
    exact source
  · rw [← target]
    exact recentVote.targetRoot
  · rw [← target]
    exact recentVote.committee

/-- Without previous-epoch slots, a step of honest recent votes is a step of honest votes. -/
theorem Step.HonestRecent.toHonest {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64}
    {key : ValidatorIndex → Signatures.SecretKey} {vrfSeed : ValidatorIndex → Bytes32}
    {before after : ForkedBeaconState preset} {step : Step config checks before after}
    (recentStep : step.HonestRecent config honest payloadVote noLateSlot key vrfSeed) :
    step.Honest config honest payloadVote key vrfSeed := by
  cases step with
  | slot _ => trivial
  | block _ _ _ _ =>
    obtain ⟨proposer, block, votes⟩ := recentStep
    exact ⟨proposer, block, fun vote listed => (votes vote listed).toHonest⟩

/-- Without previous-epoch slots, a block that gathers its window gathers the gap.

The delay is the least inclusion delay of the fork. -/
theorem GathersIncludedVotes.toGathersVotesWith {honest : Finset ValidatorIndex} {gap : Nat}
    {fork : Fork} {state after : BeaconState preset fork}
    (gathers : GathersIncludedVotes config honest noLateSlot gap state after) :
    GathersVotesWith config honest (minAttestationInclusionDelay preset fork).toNat gap state
      after := by
  intro altair slot epoch before delayed within index members below committee member listed
    honestMember
  have flag := gathers altair slot ⟨.inl epoch, before, delayed, within⟩ index members
    (by rw [epoch]; exact below) committee member listed honestMember
  rw [epoch, beq_self_eq_true] at flag
  exact flag

/-! ## The PQ conditions of a proposal -/

/-- The PQ conditions on a state for its honest proposer, beside the conditions of its proposal.

They name the leanXMSS keys and the STARK provers, which the conditions of a proposal do not.

The window takes the slots that a selector `late` takes in the previous epoch. -/
structure PqProposalConditions (config : Config) (checks : SignatureChecks)
    (honest : Finset ValidatorIndex) (key : ValidatorIndex → Signatures.SecretKey)
    (vrfSeed : ValidatorIndex → Bytes32) (late : Slot → Prop)
    (gap : Nat) {fork : Fork} (state : BeaconState preset fork) (proposer : ValidatorIndex) :
    Prop where
  /-- The state is at PQ or later. -/
  pq : .pq ≤ fork
  /-- The proposer's VRF commitment is the root of its VRF seed. -/
  committed : ∀ validator, getValidator state proposer = .ok validator →
    validator.vrfRoot = computeVrfRoot (vrfSeed proposer)
  /-- The slot fits in the VRF tree. -/
  inTree : state.slot.toNat < 2 ^ VRF_TREE_DEPTH.toNat
  /-- There are provers and leanXMSS keys for the honest block.

  - Each honest voter of the window owns its leanXMSS key at its leaf.
  - The proposer owns its leanXMSS key at the leaf of the block.
  - The aggregator is complete and the merger keeps proofs valid.
  - The aggregator's proofs of each slot of the window build.
  - The merge of the proofs of a list of slots of the window, in slot order, fits in a proof.

  These are assumptions. -/
  provers : ∃ (prover aggregator merger : XMSSProver)
    (xmssKey : ValidatorIndex → Since .pq fork Bytes32)
    (xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64) (blockLeaf : UInt64),
    (∀ slot : Slot, IncludableSlot late gap state slot →
      ∀ (committeeIndex : CommitteeIndex) (committee : Array ValidatorIndex),
        committeeIndex < getCommitteeCountPerSlot config state (computeEpochAtSlot preset slot) →
        getBeaconCommittee config state slot committeeIndex = .ok committee →
        ∀ index ∈ committee, index ∈ honest → ∃ validator,
          getValidator state index = .ok validator ∧ ∀ root,
            checks.xmss.verify validator.xmssPubkey root
              (prover.sign (xmssKey index pq)
                (xmssLeaf index (computeEpochAtSlot preset slot) pq) root) = true) ∧
    (∃ validator, getValidator state proposer = .ok validator ∧
      ∀ root, checks.xmss.verify validator.xmssPubkey root
        (prover.sign (xmssKey proposer pq) blockLeaf root) = true) ∧
    aggregator.ProveCompleteOn checks.xmss ∧ merger.MergeSoundOn checks.xmss ∧
    (∀ data attestation, IncludableSlot late gap state data.slot →
      honestSlotAggregate (Nat.le_trans (by decide) pq) config state honest key prover xmssKey
        xmssLeaf data = .ok attestation →
      ∃ slotProofs, honestSlotProofs pq config state honest key prover xmssKey xmssLeaf
        aggregator data = .ok slotProofs) ∧
    (∀ (datas : List AttestationData) (proofs : List (List (AttestationProof preset))),
      (∀ data ∈ datas, IncludableSlot late gap state data.slot) →
      datas.Pairwise (fun one two => one.slot < two.slot) →
      datas.length ≤ preset.MAX_ATTESTATIONS_PQ.toNat →
      List.Forall₂ (fun data slotProofs => honestSlotProofs pq config state honest key prover
        xmssKey xmssLeaf aggregator data = .ok slotProofs) datas proofs →
      ∃ proof, getBlockProof merger proofs.flatten.toArray = .ok proof)

/-- From PQ, an honest proposer gathers the votes of the current epoch that its block may carry.

It reads the conditions of a proposal and the PQ conditions, for a window in the current epoch.

The facts that the window would need in the previous epoch then follow from the conditions. -/
theorem exists_honestBlock_gathersCurrentVotes {fork : Fork}
    [LawfulSszType (BeaconBlockBody preset fork)]
    [LawfulSszProjection (BeaconState preset fork)] [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
    (valid : config.CommitteeCountsValid preset) {budget scoreBound gap : Nat}
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (periodFits :
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    (roots : preset.RootsReachPreviousEpoch)
    (gloasRoots : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    (incrementLe : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ preset.largestEffectiveBalance)
    (committeesPositive : 0 < preset.MAX_COMMITTEES_PER_SLOT_PQ)
    {state : BeaconState preset fork} {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64}
    {key : ValidatorIndex → Signatures.SecretKey} {vrfSeed : ValidatorIndex → Bytes32}
    {proposer : ValidatorIndex}
    (proposed : getBeaconProposerIndex state = .ok proposer) (honestProposer : proposer ∈ honest)
    (fresh : state.latestBlockHeader.slot < state.slot)
    (notDue : upgradeDue config ⟨fork, state⟩ = false)
    (conditions : ProposalConditions config checks honest payloadVote key vrfSeed budget
      scoreBound gap state proposer)
    (pqConditions : PqProposalConditions config checks honest key vrfSeed noLateSlot gap state
      proposer) :
    ProposesIncluded config checks honest payloadVote key vrfSeed noLateSlot gap state := by
  obtain ⟨prover, aggregator, merger, xmssKey, xmssLeaf, blockLeaf, keyPairs, blockKeyPair, proves,
    merges, aggregated, merged⟩ := pqConditions.provers
  -- A slot of the window is in the current epoch.
  --
  -- So when it is also in the previous epoch, the two epochs are the same.
  have previous : ∀ slot, IncludableSlot noLateSlot gap state slot →
      computeEpochAtSlot preset slot = getPreviousEpoch state →
        getPreviousEpoch state = getCurrentEpoch state :=
    fun slot includable before => before.symm.trans includable.current
  exact exists_honestBlock_gathersIncludedVotes valid pqConditions.pq apart periodFits roots
    gloasRoots increment scaled incrementLe committeesPositive proposed honestProposer fresh notDue
    conditions pqConditions.committed pqConditions.inTree keyPairs blockKeyPair proves merges
    aggregated merged
    (fun slot includable _ => conditions.payloadVotes (Nat.le_trans (by decide) pqConditions.pq)
      slot includable.current includable.2.1 includable.2.2.2)
    (fun ⟨slot, includable, before⟩ => by
      rw [previous slot includable before]
      exact conditions.shuffleRoom)
    (fun slot index committee includable before below read =>
      conditions.committeeSizes slot index committee includable.current
        (by rw [← previous slot includable before]; exact below) read)

/-! ## The continuation through one epoch at PQ -/

/-- The conditions on a state of the continuation at PQ.

The blocks carry votes of the current epoch only. -/
structure PqContinuationConditions (config : Config) (checks : SignatureChecks)
    (honest : Finset ValidatorIndex) (payloadVote : Slot → UInt64)
    (key : ValidatorIndex → Signatures.SecretKey) (vrfSeed : ValidatorIndex → Bytes32)
    (proposals : Set Slot) (gap : Nat) (w : ForkedBeaconState preset) : Prop where
  /-- The state is at PQ or later. -/
  pq : .pq ≤ w.fork
  /-- Assume that the registry has at most `2^40` keys.

  Then no index carries the flag of a builder index. -/
  room : w.state.validators.data.size ≤ 2 ^ 40
  /-- The slot step from the state succeeds. -/
  slot : ∃ next, advanceSlotAcross config checks w = .ok next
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

  There the state meets the conditions of its honest proposal, for some budget.

  It also meets the PQ conditions, for a window in the current epoch. -/
  propose : w.state.slot ∈ proposals → w.state.latestBlockHeader.slot < w.state.slot →
    ∃ (budget scoreBound : Nat) (proposer : ValidatorIndex),
      getBeaconProposerIndex w.state = .ok proposer ∧ proposer ∈ honest ∧
        ProposalConditions config checks honest payloadVote key vrfSeed budget scoreBound gap
          w.state proposer ∧
        PqProposalConditions config checks honest key vrfSeed noLateSlot gap w.state proposer

/-- From PQ, an honest continuation through an epoch gathers the votes of its early slots.

It leaves out the last `MIN_ATTESTATION_INCLUSION_DELAY_PQ` slots of the epoch.

The continuation starts at the first slot of the epoch, with no upgrade due.

Its first state has a slot after its latest block header.

Each slot of the epoch but the last few must have a slot of a proposal at least the delay after it.

That proposal must be in the epoch and within the gap.

Each state that an honest run from the first state reaches in the epoch meets the conditions.

Those runs apply blocks only at the slots of the proposals.

The run then reaches the last slot of the epoch, at the same fork, with those votes gathered.

Its latest block header is at that slot or before.

It keeps the current justified checkpoint and the bits of justification. -/
theorem exists_epochContinuationPq
    [∀ fork, LawfulSszProjection (BeaconState preset fork)]
    [∀ fork, LawfulSszType (BeaconBlockBody preset fork)]
    [NeZero preset.SYNC_COMMITTEE_SIZE.toNat] (valid : config.CommitteeCountsValid preset)
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (periodFits :
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    (roots : preset.RootsReachPreviousEpoch)
    (gloasRoots : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    (incrementLe : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ preset.largestEffectiveBalance)
    (committeesPositive : 0 < preset.MAX_COMMITTEES_PER_SLOT_PQ)
    {s : ForkedBeaconState preset} {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64}
    {key : ValidatorIndex → Signatures.SecretKey} {vrfSeed : ValidatorIndex → Bytes32}
    {proposals : Set Slot} {gap : Nat} (pq : .pq ≤ s.fork)
    (first : s.state.slot.toNat % preset.SLOTS_PER_EPOCH.toNat = 0)
    (fresh : s.state.latestBlockHeader.slot < s.state.slot)
    (notDue : upgradeDue config s = false)
    (covered : ∀ slot : Slot, computeEpochAtSlot preset slot = getCurrentEpoch s.state →
      slot.toNat % preset.SLOTS_PER_EPOCH.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY_PQ.toNat <
        preset.SLOTS_PER_EPOCH.toNat →
      ∃ proposal ∈ proposals, slot < proposal ∧
        slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY_PQ.toNat ≤ proposal.toNat ∧
        computeEpochAtSlot preset proposal = getCurrentEpoch s.state ∧
        proposal.toNat ≤ slot.toNat + gap)
    (continuation : ∀ (w : ForkedBeaconState preset) (run : Run config checks s w),
      run.Honest config honest payloadVote key vrfSeed → run.BlocksAt proposals →
      getCurrentEpoch w.state = getCurrentEpoch s.state →
        PqContinuationConditions config checks honest payloadVote key vrfSeed proposals gap w) :
    ∃ (z : ForkedBeaconState preset) (run : Run config checks s z),
      run.Honest config honest payloadVote key vrfSeed ∧ run.BlocksAt proposals ∧ z.fork = s.fork ∧
      getCurrentEpoch z.state = getCurrentEpoch s.state ∧
      (z.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 ∧
      z.state.latestBlockHeader.slot ≤ z.state.slot ∧
      z.state.currentJustifiedCheckpoint = s.state.currentJustifiedCheckpoint ∧
      z.state.justificationBits = s.state.justificationBits ∧
      VotesGatheredWith config honest preset.MIN_ATTESTATION_INCLUSION_DELAY_PQ.toNat z.state := by
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by
    have := roots.twoSlots
    omega
  refine exists_epochContinuationWith positive apart (Nat.le_trans (by decide) pq) first fresh
    (fun w run honestRun blocksRun same => (continuation w run honestRun blocksRun same).slot)
    covered ?_
  -- At a slot of a proposal the honest proposer builds its block, with no upgrade due.
  intro fork w run honestRun blocksRun same proposed fresh'
  have conditions := continuation ⟨fork, w⟩ run honestRun blocksRun same
  obtain ⟨budget, scoreBound, proposer, proposerOk, honestProposer, proposal, pqProposal⟩ :=
    conditions.propose proposed fresh'
  obtain ⟨after, engine, signed, due, ok, recentStep, gathers⟩ :=
    exists_honestBlock_gathersCurrentVotes valid apart periodFits roots gloasRoots increment
      scaled incrementLe committeesPositive proposerOk honestProposer fresh'
      (run.notDue_of_fresh notDue fresh') proposal pqProposal
  -- The block carries votes of the current epoch only, so it is an honest step.
  refine ⟨after, engine, signed, due, ok, recentStep.toHonest, ?_⟩
  have gathered := gathers.toGathersVotesWith
  rw [minAttestationInclusionDelay_of_pq_le conditions.pq] at gathered
  exact gathered

end EthLib.Consensus
