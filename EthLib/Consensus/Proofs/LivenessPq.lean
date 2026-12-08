module

public import EthLib.Consensus.Proofs.LivenessWindow
public import EthLib.Consensus.Proofs.Transition.FfgStake
public import EthLib.Consensus.Proofs.XmssLeaves
import EthLib.Consensus.Proofs.Participation
import EthLib.Consensus.Proofs.PlausibleLivenessSteps

/-!
# Proofs: from PQ an honest continuation of one epoch gathers the votes of its early slots

From PQ a block carries a vote at least `MIN_ATTESTATION_INCLUSION_DELAY_PQ` slots after its slot.

Here the blocks carry votes of the current epoch only.

So the votes of the last slots of an epoch never count for its justification.

The other slots gather their votes, as they do before PQ for all slots but the last.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Models Serialization.Ssz Serialization.Ssz.SszType Cryptography.Xmss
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

/-- A block that gathers its window gathers the current flags of the slots of the current epoch.

The delay is the least inclusion delay of the fork. -/
theorem GathersIncludedVotes.current {honest : Finset ValidatorIndex} {late : Slot → Prop}
    {gap : Nat} {fork : Fork} {state after : BeaconState preset fork}
    (gathers : GathersIncludedVotes config honest late gap state after) :
    GathersVotesWith config honest (minAttestationInclusionDelay preset fork).toNat gap state
      after := by
  intro altair slot epoch before delayed within index members below committee member listed
    honestMember
  have flag := gathers altair slot ⟨.inl epoch, before, delayed, within⟩ index members
    (by rw [epoch]; exact below) committee member listed honestMember
  rw [epoch, beq_self_eq_true] at flag
  exact flag

/-- A block that gathers its window gathers the previous flags of the late slots before it.

The delay is the least inclusion delay of the fork. -/
theorem GathersIncludedVotes.previous {honest : Finset ValidatorIndex} {late : Slot → Prop}
    {gap : Nat} {fork : Fork} {state after : BeaconState preset fork}
    (gathers : GathersIncludedVotes config honest late gap state after) :
    GathersLateVotes config honest late (minAttestationInclusionDelay preset fork).toNat gap state
      after := by
  intro altair slot epoch notCurrent lateSlot before delayed within index members below committee
    member listed honestMember
  have flag := gathers altair slot ⟨.inr ⟨epoch, lateSlot⟩, before, delayed, within⟩ index members
    (by rw [epoch]; exact below) committee member listed honestMember
  rw [beq_eq_false_iff_ne.mpr notCurrent] at flag
  exact flag

/-- Without previous-epoch slots, a block that gathers its window gathers the gap.

The delay is the least inclusion delay of the fork. -/
theorem GathersIncludedVotes.toGathersVotesWith {honest : Finset ValidatorIndex} {gap : Nat}
    {fork : Fork} {state after : BeaconState preset fork}
    (gathers : GathersIncludedVotes config honest noLateSlot gap state after) :
    GathersVotesWith config honest (minAttestationInclusionDelay preset fork).toNat gap state
      after :=
  gathers.current

/-! ## The PQ conditions of a proposal -/

/-- The leaf of the vote of a validator for an epoch, as its signer draws it from its counter. -/
def drawnAttestationLeaf {fork : Fork} (counter : ValidatorIndex → XMSSLeafCounter)
    (duties : ValidatorIndex → List XmssDuty) (index : ValidatorIndex) (epoch : Epoch) :
    Since .pq fork UInt64 :=
  fun _ => XmssDuty.drawnLeaf (counter index) (duties index) (.attestation epoch)

/-- The signers of the honest validators have room for their duties.

Each honest validator has a list of different duties, whose leaves come in order from a counter.

The counter plus the number of duties is at most `XMSS_KEY_LEAVES`.

The counter is an argument of the theorems, not read from the state, which holds no counter.

So a counter of zero meets it for any list of at most `2^32` different duties.

The theorems then do not model a key without room for its duties.

The premise says that the signer can still draw its leaves when two things hold.

- The counter is the one in its memory at the start of the run.
- The list holds every duty that the signer draws in the run. -/
def XmssSignersRoom (honest : Finset ValidatorIndex) (counter : ValidatorIndex → XMSSLeafCounter)
    (duties : ValidatorIndex → List XmssDuty) : Prop :=
  ∀ index ∈ honest, (duties index).Nodup ∧
    (counter index).nextLeafIndex.toNat + (duties index).length ≤ XMSS_KEY_LEAVES.toNat

/-- The PQ conditions on a state for its honest proposer, beside the conditions of its proposal.

They name the leanXMSS keys and the STARK provers, which the conditions of a proposal do not.

The leaves are those that the signers draw from their counters for their lists of duties.

The window takes the slots that a selector `late` takes in the previous epoch. -/
structure PqProposalConditions (config : Config) (checks : SignatureChecks)
    (honest : Finset ValidatorIndex) (key : ValidatorIndex → Signatures.SecretKey)
    (vrfSeed : ValidatorIndex → Bytes32) (counter : ValidatorIndex → XMSSLeafCounter)
    (duties : ValidatorIndex → List XmssDuty) (late : Slot → Prop)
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

  - Each honest voter of the window owns its leanXMSS key pair.
  - Its duties take its vote for the epoch of its slot.
  - The proposer owns its leanXMSS key pair, and its duties take the block of the slot.
  - The aggregator is complete and the merger keeps proofs valid.
  - The aggregator's proofs of each slot of the window build.
  - The merge of the proofs of a list of slots of the window, in slot order, fits in a proof.

  These are assumptions. -/
  provers : ∃ (prover aggregator merger : XMSSProver)
    (xmssKey : ValidatorIndex → Since .pq fork Bytes32),
    (∀ slot : Slot, IncludableSlot late gap state slot →
      ∀ (committeeIndex : CommitteeIndex) (committee : Array ValidatorIndex),
        committeeIndex < getCommitteeCountPerSlot config state (computeEpochAtSlot preset slot) →
        getBeaconCommittee config state slot committeeIndex = .ok committee →
        ∀ index ∈ committee, index ∈ honest →
          .attestation (computeEpochAtSlot preset slot) ∈ duties index ∧ ∃ validator,
            getValidator state index = .ok validator ∧
              checks.xmss.KeyPairOn prover (xmssKey index pq) validator.xmssPubkey) ∧
    (.proposal state.slot ∈ duties proposer ∧ ∃ validator,
      getValidator state proposer = .ok validator ∧
        checks.xmss.KeyPairOn prover (xmssKey proposer pq) validator.xmssPubkey) ∧
    aggregator.ProveCompleteOn checks.xmss ∧ merger.MergeSoundOn checks.xmss ∧
    (∀ data attestation, IncludableSlot late gap state data.slot →
      honestSlotAggregate (Nat.le_trans (by decide) pq) config state honest key prover xmssKey
        (drawnAttestationLeaf counter duties) data = .ok attestation →
      ∃ slotProofs, honestSlotProofs pq config state honest key prover xmssKey
        (drawnAttestationLeaf counter duties) aggregator data = .ok slotProofs) ∧
    (∀ (datas : List AttestationData) (proofs : List (List (AttestationProof preset))),
      (∀ data ∈ datas, IncludableSlot late gap state data.slot) →
      datas.Pairwise (fun one two => one.slot < two.slot) →
      datas.length ≤ preset.MAX_ATTESTATIONS_PQ.toNat →
      List.Forall₂ (fun data slotProofs => honestSlotProofs pq config state honest key prover
        xmssKey (drawnAttestationLeaf counter duties) aggregator data = .ok slotProofs) datas
        proofs →
      ∃ proof, getBlockProof merger proofs.flatten.toArray = .ok proof)

/-- With room in the signers, the PQ conditions give the former per-leaf assumptions.

The checks accept what the key signs at the leaf of each honest vote and of the block.

The proposer is honest. -/
theorem PqProposalConditions.exists_leafKeyPairs {honest : Finset ValidatorIndex}
    {key : ValidatorIndex → Signatures.SecretKey} {vrfSeed : ValidatorIndex → Bytes32}
    {counter : ValidatorIndex → XMSSLeafCounter} {duties : ValidatorIndex → List XmssDuty}
    {late : Slot → Prop} {gap : Nat} {fork : Fork} {state : BeaconState preset fork}
    {proposer : ValidatorIndex} (signersRoom : XmssSignersRoom honest counter duties)
    (honestProposer : proposer ∈ honest)
    (pqConditions : PqProposalConditions config checks honest key vrfSeed counter duties late gap
      state proposer) :
    ∃ (prover aggregator merger : XMSSProver)
      (xmssKey : ValidatorIndex → Since .pq fork Bytes32)
      (xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64) (blockLeaf : UInt64),
      (∀ slot : Slot, IncludableSlot late gap state slot →
        ∀ (committeeIndex : CommitteeIndex) (committee : Array ValidatorIndex),
          committeeIndex < getCommitteeCountPerSlot config state (computeEpochAtSlot preset slot) →
          getBeaconCommittee config state slot committeeIndex = .ok committee →
          ∀ index ∈ committee, index ∈ honest → ∃ validator,
            getValidator state index = .ok validator ∧ ∀ root,
              checks.xmss.verify validator.xmssPubkey root
                (prover.sign (xmssKey index pqConditions.pq)
                  (xmssLeaf index (computeEpochAtSlot preset slot) pqConditions.pq) root) =
                true) ∧
      (∃ validator, getValidator state proposer = .ok validator ∧
        ∀ root, checks.xmss.verify validator.xmssPubkey root
          (prover.sign (xmssKey proposer pqConditions.pq) blockLeaf root) = true) ∧
      aggregator.ProveCompleteOn checks.xmss ∧ merger.MergeSoundOn checks.xmss ∧
      (∀ data attestation, IncludableSlot late gap state data.slot →
        honestSlotAggregate (Nat.le_trans (by decide) pqConditions.pq) config state honest key
          prover xmssKey xmssLeaf data = .ok attestation →
        ∃ slotProofs, honestSlotProofs pqConditions.pq config state honest key prover xmssKey
          xmssLeaf aggregator data = .ok slotProofs) ∧
      (∀ (datas : List AttestationData) (proofs : List (List (AttestationProof preset))),
        (∀ data ∈ datas, IncludableSlot late gap state data.slot) →
        datas.Pairwise (fun one two => one.slot < two.slot) →
        datas.length ≤ preset.MAX_ATTESTATIONS_PQ.toNat →
        List.Forall₂ (fun data slotProofs => honestSlotProofs pqConditions.pq config state honest
          key prover xmssKey xmssLeaf aggregator data = .ok slotProofs) datas proofs →
        ∃ proof, getBlockProof merger proofs.flatten.toArray = .ok proof) := by
  obtain ⟨prover, aggregator, merger, xmssKey, voters, block, proves, merges, aggregated, merged⟩ :=
    pqConditions.provers
  refine ⟨prover, aggregator, merger, xmssKey, drawnAttestationLeaf counter duties,
    XmssDuty.drawnLeaf (counter proposer) (duties proposer) (.proposal state.slot), ?_, ?_,
    proves, merges, aggregated, merged⟩
  · -- Each honest voter's signer draws the leaf of its vote, a leaf of its key.
    intro slot includable committeeIndex committee below read index member honestMember
    obtain ⟨listed, validator, found, pair⟩ :=
      voters slot includable committeeIndex committee below read index member honestMember
    obtain ⟨nodup, fits⟩ := signersRoom index honestMember
    exact ⟨validator, found,
      (XmssDuty.drawnLeaf_fresh nodup fits listed).2.2 pair⟩
  · -- The proposer's signer draws the leaf of the block, a leaf of its key.
    obtain ⟨listed, validator, found, pair⟩ := block
    obtain ⟨nodup, fits⟩ := signersRoom proposer honestProposer
    exact ⟨validator, found,
      (XmssDuty.drawnLeaf_fresh nodup fits listed).2.2 pair⟩

/-- From PQ, an honest proposer gathers the votes of the current epoch that its block may carry.

It reads the conditions of a proposal and the PQ conditions, for a window in the current epoch.

The signers of the honest validators have room for their duties.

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
    {counter : ValidatorIndex → XMSSLeafCounter} {duties : ValidatorIndex → List XmssDuty}
    (signersRoom : XmssSignersRoom honest counter duties) {proposer : ValidatorIndex}
    (proposed : getBeaconProposerIndex state = .ok proposer) (honestProposer : proposer ∈ honest)
    (fresh : state.latestBlockHeader.slot < state.slot)
    (notDue : upgradeDue config ⟨fork, state⟩ = false)
    (conditions : ProposalConditions config checks honest payloadVote key vrfSeed budget
      scoreBound gap state proposer)
    (pqConditions : PqProposalConditions config checks honest key vrfSeed counter duties noLateSlot
      gap state proposer) :
    ProposesIncluded config checks honest payloadVote key vrfSeed noLateSlot gap state := by
  obtain ⟨prover, aggregator, merger, xmssKey, xmssLeaf, blockLeaf, keyPairs, blockKeyPair, proves,
    merges, aggregated, merged⟩ := pqConditions.exists_leafKeyPairs signersRoom honestProposer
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

The blocks carry votes of the current epoch only.

The room of the registry and the committees serve the justification test at the end of the epoch.

The leaves of the honest signatures come from a counter and a list of duties for each validator.
-/
structure PqContinuationConditions (config : Config) (checks : SignatureChecks)
    (honest : Finset ValidatorIndex) (payloadVote : Slot → UInt64)
    (key : ValidatorIndex → Signatures.SecretKey) (vrfSeed : ValidatorIndex → Bytes32)
    (counter : ValidatorIndex → XMSSLeafCounter) (duties : ValidatorIndex → List XmssDuty)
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
        PqProposalConditions config checks honest key vrfSeed counter duties noLateSlot gap w.state
          proposer

/-- From PQ, an honest continuation through an epoch gathers the votes of its early slots.

It leaves out the last `MIN_ATTESTATION_INCLUSION_DELAY_PQ` slots of the epoch.

The preset meets the bounds of the honest block, and the committee counts are valid.

The continuation starts at the first slot of the epoch, at PQ, with no upgrade due.

Its first state has a slot after its latest block header.

Each slot of the epoch but the last few must have a slot of a proposal at least the delay after it.

That proposal must be in the epoch and within the gap.

So the gap must be at least the delay, or no proposal covers a slot.

Each state that an honest run from the first state reaches in the epoch meets the conditions.

Those runs apply blocks only at the slots of the proposals.

The leaves of the conditions are drawn from one list of duties for each validator, for all states.

The signer of each honest validator has room for its duties, from its counter at the start.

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
    {counter : ValidatorIndex → XMSSLeafCounter} {duties : ValidatorIndex → List XmssDuty}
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
        PqContinuationConditions config checks honest payloadVote key vrfSeed counter duties
          proposals gap w)
    (signersRoom : XmssSignersRoom honest counter duties) :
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
      scaled incrementLe committeesPositive signersRoom proposerOk honestProposer fresh'
      (run.notDue_of_fresh notDue fresh') proposal pqProposal
  -- The block carries votes of the current epoch only, so it is an honest step.
  refine ⟨after, engine, signed, due, ok, recentStep.toHonest, ?_⟩
  have gathered := gathers.toGathersVotesWith
  rw [minAttestationInclusionDelay_of_pq_le conditions.pq] at gathered
  exact gathered

/-! ## The share of the honest stake -/

/-- The honest stake outside a set loses at most the set's count times a cap on the balances. -/
theorem stake_le_stake_sdiff_add {balance : ValidatorIndex → Nat}
    {honest excluded : Finset ValidatorIndex} {cap : Nat}
    (capped : ∀ i ∈ excluded, balance i ≤ cap) :
    stake balance honest ≤ stake balance (honest \ excluded) + excluded.card * cap := by
  classical
  unfold stake
  rw [← Finset.sum_sdiff (Finset.inter_subset_left (s₁ := honest) (s₂ := excluded)),
    Finset.sdiff_inter_self_left]
  refine Nat.add_le_add_left ?_ _
  calc ∑ i ∈ honest ∩ excluded, balance i ≤ ∑ i ∈ honest ∩ excluded, cap :=
        Finset.sum_le_sum fun i member => capped i (Finset.mem_inter.mp member).2
    _ = (honest ∩ excluded).card * cap := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ excluded.card * cap :=
        Nat.mul_le_mul_right _ (Finset.card_le_card Finset.inter_subset_right)

/-- The margin without any small set follows from the margin with room for its stake.

The balances of the active validators are at most a cap.

Three times the honest stake covers twice a total, the margin, and the bound times the cap.

Then without any set of at most the bound of active validators, it covers the first two.

The margin of the liveness theorems has this form, with the total the active stake. -/
theorem margin_without_of_honestStake {balance : ValidatorIndex → Nat}
    {honest active : Finset ValidatorIndex} {total margin cap bound : Nat}
    (capped : ∀ i ∈ active, balance i ≤ cap)
    (enough : 2 * total + margin + 3 * (bound * cap) ≤ 3 * stake balance honest) :
    ∀ excluded ⊆ active, excluded.card ≤ bound →
      2 * total + margin ≤ 3 * stake balance (honest \ excluded) := by
  intro excluded inside small
  have lost := stake_le_stake_sdiff_add (honest := honest)
    (fun i member => capped i (inside member))
  have scaled := Nat.mul_le_mul_right cap small
  omega

/-- The share of the active stake that the honest validators hold, in the worst case of the margin.

It is two thirds, plus the share of the slots whose votes the justification of an epoch misses.

The missed slots are 1 before PQ and `MIN_ATTESTATION_INCLUSION_DELAY_PQ` from PQ.

With equal balances and the margin set aside, the bound with the cap tends to it.

That is as the active validators grow, with the missed slots of at most their share plus one each.

The margin hypothesis allows an honest set that fills the missed slots.

So with equal balances it guarantees no smaller share.

Spread evenly over the slots, the honest votes of the kept slots would reach two thirds sooner.

That needs the share `2 * S / (3 * (S - missed))`, or `32 / 45` and `8 / 9` from PQ.

Those are averages under a uniform shuffle, and the theorems do not guarantee them.

With no slots the share of the missed slots is zero. -/
def honestShareThreshold (slotsPerEpoch missed : Nat) : ℚ :=
  2 / 3 + missed / slotsPerEpoch

/-- From PQ on the mainnet preset, the honest share threshold is `35 / 48`. -/
theorem honestShareThreshold_mainnet_pq :
    honestShareThreshold Preset.mainnet.SLOTS_PER_EPOCH.toNat
      Preset.mainnet.MIN_ATTESTATION_INCLUSION_DELAY_PQ.toNat = 35 / 48 := by
  simp only [honestShareThreshold, Preset.mainnet]
  rw [show (2 ^ 1 : UInt64).toNat = 2 from rfl, show (2 ^ 5 : UInt64).toNat = 32 from rfl]
  norm_num

/-- From PQ on the minimal preset, the honest share threshold is `11 / 12`. -/
theorem honestShareThreshold_minimal_pq :
    honestShareThreshold Preset.minimal.SLOTS_PER_EPOCH.toNat
      Preset.minimal.MIN_ATTESTATION_INCLUSION_DELAY_PQ.toNat = 11 / 12 := by
  simp only [honestShareThreshold, Preset.minimal, Preset.mainnet]
  rw [show (2 ^ 1 : UInt64).toNat = 2 from rfl, show (2 ^ 3 : UInt64).toNat = 8 from rfl]
  norm_num

/-- Before PQ on the mainnet preset, with one slot missed, the honest share threshold is `67 / 96`.
-/
theorem honestShareThreshold_mainnet :
    honestShareThreshold Preset.mainnet.SLOTS_PER_EPOCH.toNat 1 = 67 / 96 := by
  simp only [honestShareThreshold, Preset.mainnet]
  rw [show (2 ^ 5 : UInt64).toNat = 32 from rfl]
  norm_num

/-- With equal balances, an honest count with room over the threshold covers the missed slots.

The honest count exceeds the threshold times the active count by the missed slots and the margin.

The margin enters divided by three times the balance.

Then three times the honest stake covers twice the active stake and the margin.

It also covers, for each missed slot, its share of the active count plus one, at the balance.

That is the room that a set of at most that many validators asks for. -/
theorem enough_of_honestShare {active honest missed slotsPerEpoch balance margin : Nat}
    (positive : 0 < balance)
    (share : honestShareThreshold slotsPerEpoch missed * active + missed +
      (margin : ℚ) / (3 * balance) ≤ honest) :
    2 * (active * balance) + margin +
        3 * (missed * (active / slotsPerEpoch + 1) * balance) ≤
      3 * (honest * balance) := by
  -- The floor of the share of one slot is at most the share.
  have floor : ((active / slotsPerEpoch : ℕ) : ℚ) ≤ (active : ℚ) / slotsPerEpoch := by
    rcases Nat.eq_zero_or_pos slotsPerEpoch with zero | slotsPos
    · simp [zero]
    · rw [le_div_iff₀ (by exact_mod_cast slotsPos)]
      exact_mod_cast Nat.div_mul_le_self active slotsPerEpoch
  have balancePos : (0 : ℚ) < balance := by exact_mod_cast positive
  have scaled := mul_le_mul_of_nonneg_right share (by positivity : (0 : ℚ) ≤ 3 * balance)
  have expand : (honestShareThreshold slotsPerEpoch missed * active + missed +
      (margin : ℚ) / (3 * balance)) * (3 * balance) =
      2 * (active * balance) + 3 * (missed * ((active : ℚ) / slotsPerEpoch) * balance) +
        3 * (missed * balance) + (margin : ℚ) / (3 * balance) * (3 * balance) := by
    unfold honestShareThreshold
    ring
  have marginEq : (margin : ℚ) / (3 * balance) * (3 * balance) = margin := by
    field_simp
  rw [expand, marginEq] at scaled
  -- The missed slots hold at most their share of the active validators each, plus one.
  have missedFloor := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left floor (Nat.cast_nonneg missed)) (le_of_lt balancePos)
  rw [← Nat.cast_le (α := ℚ)]
  push_cast
  nlinarith [missedFloor, scaled]

end EthLib.Consensus
