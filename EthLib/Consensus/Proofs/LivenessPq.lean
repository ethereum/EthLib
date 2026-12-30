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

variable {signing : XmssSigning}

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
    (recentStep : step.HonestRecent config honest payloadVote noLateSlot key vrfSeed signing) :
    step.Honest config honest payloadVote key vrfSeed signing := by
  cases step with
  | slot _ => trivial
  | block _ _ _ _ =>
    obtain ⟨proposer, block, votes, xmss⟩ := recentStep
    exact ⟨proposer, block, fun vote listed => (votes vote listed).toHonest, xmss⟩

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

/-- The PQ conditions on a state for its honest proposer, beside the conditions of its proposal.

They state what the STARK prover of the signing does, which the conditions of a proposal do not.

The leanXMSS keys and leaves are those of the signing of the validators.

The window takes the slots that a selector `late` takes in the previous epoch. -/
structure PqProposalConditions (config : Config) (checks : SignatureChecks)
    (honest : Finset ValidatorIndex) (key : ValidatorIndex → Signatures.SecretKey)
    (vrfSeed : ValidatorIndex → Bytes32) (signing : XmssSigning) (late : Slot → Prop)
    (gap : Nat) {fork : Fork} (state : BeaconState preset fork) (proposer : ValidatorIndex) :
    Prop where
  /-- The state is at PQ or later. -/
  pq : .pq ≤ fork
  /-- The proposer's VRF commitment is the root of its VRF seed. -/
  committed : ∀ validator, getValidator state proposer = .ok validator →
    validator.vrfRoot = computeVrfRoot (vrfSeed proposer)
  /-- The slot fits in the VRF tree. -/
  inTree : state.slot.toNat < 2 ^ VRF_TREE_DEPTH.toNat
  /-- The prover of the signing serves the honest block, and the honest signers own their keys.

  - Each honest voter of the window owns its leanXMSS key pair.
  - Its duties take its vote for the epoch of its slot.
  - The proposer owns its leanXMSS key pair, and its duties take the block of the slot.
  - The prover proves the signatures, and keeps proofs valid when it merges them.
  - Its proofs of each slot of the window build.
  - The merge of the proofs of a list of slots of the window, in slot order, fits in a proof.

  These are assumptions. -/
  provers :
    (∀ slot : Slot, IncludableSlot late gap state slot →
      ∀ (committeeIndex : CommitteeIndex) (committee : Array ValidatorIndex),
        committeeIndex < getCommitteeCountPerSlot config state (computeEpochAtSlot preset slot) →
        getBeaconCommittee config state slot committeeIndex = .ok committee →
        ∀ index ∈ committee, index ∈ honest →
          .attestation (computeEpochAtSlot preset slot) ∈ signing.duties index ∧ ∃ validator,
            getValidator state index = .ok validator ∧
              checks.xmss.KeyPairOn signing.prover (signing.key index) validator.xmssPubkey) ∧
    (.proposal state.slot ∈ signing.duties proposer ∧ ∃ validator,
      getValidator state proposer = .ok validator ∧
        checks.xmss.KeyPairOn signing.prover (signing.key proposer) validator.xmssPubkey) ∧
    signing.prover.ProveCompleteOn checks.xmss ∧ signing.prover.MergeSoundOn checks.xmss ∧
    (∀ data attestation, IncludableSlot late gap state data.slot →
      honestSlotAggregate (Nat.le_trans (by decide) pq) config state honest key signing.prover
        signing.sinceKey (drawnAttestationLeaf signing) data = .ok attestation →
      ∃ slotProofs, honestSlotProofs pq config state honest key signing.prover signing.sinceKey
        (drawnAttestationLeaf signing) signing.prover data = .ok slotProofs) ∧
    (∀ (datas : List AttestationData) (proofs : List (List (AttestationProof preset))),
      (∀ data ∈ datas, IncludableSlot late gap state data.slot) →
      datas.Pairwise (fun one two => one.slot < two.slot) →
      datas.length ≤ preset.MAX_ATTESTATIONS_PQ.toNat →
      List.Forall₂ (fun data slotProofs => honestSlotProofs pq config state honest key
        signing.prover signing.sinceKey (drawnAttestationLeaf signing) signing.prover data =
          .ok slotProofs) datas proofs →
      ∃ proof, getBlockProof signing.prover proofs.flatten.toArray = .ok proof)

/-- With room in the signers, the checks accept what an honest voter signs at its vote's leaf.

The voter sits in a committee of a slot of the window, and the vote is for the epoch of that slot.

They accept the signature of every root. -/
theorem PqProposalConditions.voters_verify {honest : Finset ValidatorIndex}
    {key : ValidatorIndex → Signatures.SecretKey} {vrfSeed : ValidatorIndex → Bytes32}
    {late : Slot → Prop} {gap : Nat} {fork : Fork} {state : BeaconState preset fork}
    {proposer : ValidatorIndex} (signersRoom : signing.Room honest)
    (pqConditions : PqProposalConditions config checks honest key vrfSeed signing late gap
      state proposer) :
    ∀ slot : Slot, IncludableSlot late gap state slot →
      ∀ (committeeIndex : CommitteeIndex) (committee : Array ValidatorIndex),
        committeeIndex < getCommitteeCountPerSlot config state (computeEpochAtSlot preset slot) →
        getBeaconCommittee config state slot committeeIndex = .ok committee →
        ∀ index ∈ committee, index ∈ honest → ∃ validator,
          getValidator state index = .ok validator ∧ ∀ root,
            checks.xmss.verify validator.xmssPubkey root
              (signing.prover.sign (signing.sinceKey index pqConditions.pq)
                (drawnAttestationLeaf signing index (computeEpochAtSlot preset slot)
                  pqConditions.pq) root) = true := by
  obtain ⟨voters, -⟩ := pqConditions.provers
  intro slot includable committeeIndex committee below read index member honestMember
  obtain ⟨listed, validator, found, pair⟩ :=
    voters slot includable committeeIndex committee below read index member honestMember
  exact ⟨validator, found, signersRoom.verify honestMember listed pair⟩

/-- With room in the signers, the checks accept what the proposer signs at the leaf of its block.

The proposer is honest, and it signs for the slot of the state.

They accept the signature of every root. -/
theorem PqProposalConditions.proposer_verify {honest : Finset ValidatorIndex}
    {key : ValidatorIndex → Signatures.SecretKey} {vrfSeed : ValidatorIndex → Bytes32}
    {late : Slot → Prop} {gap : Nat} {fork : Fork} {state : BeaconState preset fork}
    {proposer : ValidatorIndex} (signersRoom : signing.Room honest)
    (honestProposer : proposer ∈ honest)
    (pqConditions : PqProposalConditions config checks honest key vrfSeed signing late gap
      state proposer) :
    ∃ validator, getValidator state proposer = .ok validator ∧
      ∀ root, checks.xmss.verify validator.xmssPubkey root
        (signing.prover.sign (signing.key proposer)
          (signing.leaf proposer (.proposal state.slot)) root) = true := by
  obtain ⟨-, ⟨listed, validator, found, pair⟩, -⟩ := pqConditions.provers
  exact ⟨validator, found, signersRoom.verify honestProposer listed pair⟩

/-- From PQ, an honest proposer gathers the votes of the current epoch that its block may carry.

It reads the conditions of a proposal and the PQ conditions, for a window in the current epoch.

The signers of the honest validators have room for their duties.

The facts that the window would need in the previous epoch then follow from the conditions. -/
theorem exists_honestBlock_gathersCurrentVotes {fork : Fork}
    [LawfulSszType (BeaconBlockBody preset fork)]
    [LawfulSszProjection (BeaconState preset fork)]
    -- The committee counts are valid.
    (valid : config.CommitteeCountsValid preset) {budget scoreBound gap : Nat}
    -- The preset meets the bounds of the honest block.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (roots : preset.RootsReachPreviousEpoch)
    (gloasRoots : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- A switch to compounding credentials needs the activation balance within the largest one.
    (compounding : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    -- The largest count of PQ committees of a slot is positive.
    (committeesPositive : 0 < preset.MAX_COMMITTEES_PER_SLOT_PQ)
    {state : BeaconState preset fork} {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64}
    {key : ValidatorIndex → Signatures.SecretKey} {vrfSeed : ValidatorIndex → Bytes32}
    -- The signers of the honest validators have room for their duties.
    (signersRoom : signing.Room honest) {proposer : ValidatorIndex}
    -- The proposer of the slot is honest.
    (proposed : getBeaconProposerIndex state = .ok proposer) (honestProposer : proposer ∈ honest)
    -- The slot is after the latest block header, and no upgrade is due.
    (fresh : state.latestBlockHeader.slot < state.slot)
    (notDue : upgradeDue config ⟨fork, state⟩ = false)
    -- The state meets the conditions of the proposal.
    (conditions : ProposalConditions config checks honest payloadVote key vrfSeed budget
      scoreBound gap state proposer)
    -- It meets the PQ conditions, for a window in the current epoch.
    (pqConditions : PqProposalConditions config checks honest key vrfSeed signing noLateSlot
      gap state proposer) :
    -- An honest block passes and gathers the window.
    ProposesIncluded config checks honest payloadVote key vrfSeed signing noLateSlot gap state := by
  obtain ⟨voters, ⟨proposalListed, -⟩, proves, merges, aggregated, merged⟩ :=
    pqConditions.provers
  -- A slot of the window is in the current epoch.
  --
  -- So when it is also in the previous epoch, the two epochs are the same.
  have previous : ∀ slot, IncludableSlot noLateSlot gap state slot →
      computeEpochAtSlot preset slot = getPreviousEpoch state →
        getPreviousEpoch state = getCurrentEpoch state :=
    fun slot includable before => before.symm.trans includable.current
  exact exists_honestBlock_gathersIncludedVotes valid pqConditions.pq apart roots gloasRoots
    increment scaled compounding committeesPositive proposed honestProposer fresh notDue
    conditions pqConditions.committed pqConditions.inTree (pqConditions.voters_verify signersRoom)
    (pqConditions.proposer_verify signersRoom honestProposer) proposalListed
    (fun slot includable committeeIndex committee below read index member honestMember =>
      (voters slot includable committeeIndex committee below read index member honestMember).1)
    proves merges aggregated merged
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

The honest validators sign with leanXMSS at the leaves that their signers draw for their duties.
-/
structure PqContinuationConditions (config : Config) (checks : SignatureChecks)
    (honest : Finset ValidatorIndex) (payloadVote : Slot → UInt64)
    (key : ValidatorIndex → Signatures.SecretKey) (vrfSeed : ValidatorIndex → Bytes32)
    (signing : XmssSigning)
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
        PqProposalConditions config checks honest key vrfSeed signing noLateSlot gap w.state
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

The validators sign with one key, counter and list of duties each, for all states.

The signer of each honest validator has room for its duties, from its counter at the start.

From PQ each honest block of the run is signed at the leaf that its proposer's signer draws.

The run then reaches the last slot of the epoch, at the same fork, with those votes gathered.

Its latest block header is at that slot or before.

It keeps the current justified checkpoint and the bits of justification. -/
theorem exists_epochContinuationPq
    [∀ fork, LawfulSszProjection (BeaconState preset fork)]
    [∀ fork, LawfulSszType (BeaconBlockBody preset fork)]
    -- The committee counts are valid.
    (valid : config.CommitteeCountsValid preset)
    -- The preset meets the bounds of the honest block.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (roots : preset.RootsReachPreviousEpoch)
    (gloasRoots : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- A switch to compounding credentials needs the activation balance within the largest one.
    (compounding : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    -- The largest count of PQ committees of a slot is positive.
    (committeesPositive : 0 < preset.MAX_COMMITTEES_PER_SLOT_PQ)
    {s : ForkedBeaconState preset} {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64}
    {key : ValidatorIndex → Signatures.SecretKey} {vrfSeed : ValidatorIndex → Bytes32}
    -- The run starts at PQ, at the first slot of an epoch, after its latest block header.
    {proposals : Set Slot} {gap : Nat} (pq : .pq ≤ s.fork)
    (first : s.state.slot.toNat % preset.SLOTS_PER_EPOCH.toNat = 0)
    (fresh : s.state.latestBlockHeader.slot < s.state.slot)
    -- No upgrade is due.
    (notDue : upgradeDue config s = false)
    -- Each early slot of the epoch has a proposal at least the delay after it, within the gap.
    (covered : ∀ slot : Slot, computeEpochAtSlot preset slot = getCurrentEpoch s.state →
      slot.toNat % preset.SLOTS_PER_EPOCH.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY_PQ.toNat <
        preset.SLOTS_PER_EPOCH.toNat →
      ∃ proposal ∈ proposals, slot < proposal ∧
        slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY_PQ.toNat ≤ proposal.toNat ∧
        computeEpochAtSlot preset proposal = getCurrentEpoch s.state ∧
        proposal.toNat ≤ slot.toNat + gap)
    -- Each state that an honest run reaches in the epoch meets the conditions.
    (continuation : ∀ (w : ForkedBeaconState preset) (run : Run config checks s w),
      run.Honest config honest payloadVote key vrfSeed signing → run.BlocksAt proposals →
      getCurrentEpoch w.state = getCurrentEpoch s.state →
        PqContinuationConditions config checks honest payloadVote key vrfSeed signing
          proposals gap w)
    -- The signers of the honest validators have room for their duties.
    (signersRoom : signing.Room honest) :
    -- An honest run reaches the last slot of the epoch, at the same fork.
    ∃ (z : ForkedBeaconState preset) (run : Run config checks s z),
      run.Honest config honest payloadVote key vrfSeed signing ∧ run.BlocksAt proposals ∧
      z.fork = s.fork ∧
      getCurrentEpoch z.state = getCurrentEpoch s.state ∧
      (z.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 ∧
      -- Its header is at most its slot, it keeps the justification, and it gathers the early votes.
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
    exists_honestBlock_gathersCurrentVotes valid apart roots gloasRoots increment
      scaled compounding committeesPositive signersRoom proposerOk honestProposer fresh'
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
