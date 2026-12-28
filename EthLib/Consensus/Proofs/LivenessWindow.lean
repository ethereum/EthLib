module

public import EthLib.Consensus.Proofs.LivenessBlock

/-!
# Proofs: from PQ an honest proposer gathers the votes that its block may carry

From PQ a vote is included `MIN_ATTESTATION_INCLUSION_DELAY_PQ` slots after its slot or later.

[EIP-8530] sets that delay, and it is 2 slots on the mainnet and minimal presets.

So the votes of the last slots of an epoch reach a block only in the next epoch.

A block then carries votes of the previous epoch, at the slots that a selector `late` takes.

[EIP-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#attestation-inclusion-delay
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Serialization.Ssz Serialization.Ssz.SszType Cryptography.Xmss
  Cryptography.Vrf

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

variable {signing : XmssSigning}

/-! ## The window -/

/-- A slot whose votes a block at the slot of a state may carry, from Deneb.

At the genesis epoch the previous epoch is the current one, so every such slot counts as current. -/
def IncludableSlot (late : Slot → Prop) (gap : Nat) {fork : Fork}
    (state : BeaconState preset fork) (slot : Slot) : Prop :=
  -- The epoch is the current one, or the previous one where `late` takes the slot.
  (computeEpochAtSlot preset slot = getCurrentEpoch state ∨
      (computeEpochAtSlot preset slot = getPreviousEpoch state ∧ late slot)) ∧
    -- Before Deneb the attestation step also needs the state within an epoch after the slot.
    --
    -- So before Deneb, with a gap above one epoch, this window is wider than the step allows.
    --
    -- The slot is before the state by at least the least inclusion delay and at most the gap.
    slot < state.slot ∧
    slot.toNat + (minAttestationInclusionDelay preset fork).toNat ≤ state.slot.toNat ∧
    state.slot.toNat ≤ slot.toNat + gap

/-- A window holds a slot only when the gap is at least the least inclusion delay.

From PQ, on the mainnet and minimal presets, a gap below 2 slots leaves the window empty. -/
theorem IncludableSlot.minAttestationInclusionDelay_le_gap {late : Slot → Prop} {gap : Nat}
    {fork : Fork} {state : BeaconState preset fork} {slot : Slot}
    (includable : IncludableSlot late gap state slot) :
    (minAttestationInclusionDelay preset fork).toNat ≤ gap := by
  have delayed := includable.2.2.1
  have within := includable.2.2.2
  omega

/-! ## Honest votes of the current or the previous epoch -/

/-- The vote of an honest validator, as a block carries it, for the current or the previous epoch.

It reads the chain as an honest vote of the current epoch does, at the state that carries it.

A vote for the previous epoch is at a slot that `late` takes.

The source of such a vote is the previous justified checkpoint. -/
structure HonestRecentVote (config : Config) (honest : Finset ValidatorIndex)
    (payloadVote : Slot → UInt64) (late : Slot → Prop) {fork : Fork}
    (state : BeaconState preset fork) (vote : ValidatorIndex × AttestationData) : Prop where
  /-- The validator is honest. -/
  honest : vote.1 ∈ honest
  /-- The target epoch is the epoch of the slot of the vote. -/
  slot : computeEpochAtSlot preset vote.2.slot = vote.2.target.epoch
  /-- The target epoch is the current one, or the previous one at a slot that `late` takes. -/
  recent : vote.2.target.epoch = getCurrentEpoch state ∨
    (vote.2.target.epoch = getPreviousEpoch state ∧ late vote.2.slot)
  /-- The head is the root of the latest block at the slot of the vote or before. -/
  head : getBlockRootAtSlot state vote.2.slot = .ok vote.2.beaconBlockRoot
  /-- The source is the justified checkpoint of the target epoch, as the state records it. -/
  source : vote.2.source =
    if vote.2.target.epoch = getCurrentEpoch state then state.currentJustifiedCheckpoint
    else state.previousJustifiedCheckpoint
  /-- The target root is the root of the latest block at the first slot of the target epoch. -/
  targetRoot : getBlockRoot state vote.2.target.epoch = .ok vote.2.target.root
  /-- The validator sits in a committee of the slot, read at the target epoch.

  Before Electra the index names the committee, from Electra it is zero.

  From Gloas the index is the payload vote of the slot. -/
  committee : ∃ (index : CommitteeIndex) (members : Array ValidatorIndex),
    index < getCommitteeCountPerSlot config state vote.2.target.epoch ∧
      getBeaconCommittee config state vote.2.slot index = .ok members ∧ vote.1 ∈ members ∧
      vote.2.index = if .glamsterdam ≤ fork then payloadVote vote.2.slot
        else if .pectra ≤ fork then 0 else index

/-- A step of an honest continuation whose blocks carry votes of the current epoch or `late` slots.

It is a slot, or the block of an honest proposer whose votes are honest recent votes.

From PQ the proposer signs it with leanXMSS, at the leaf that its signer draws for it. -/
def Step.HonestRecent (config : Config) (honest : Finset ValidatorIndex)
    (payloadVote : Slot → UInt64) (late : Slot → Prop)
    (key : ValidatorIndex → Signatures.SecretKey) (vrfSeed : ValidatorIndex → Bytes32)
    (signing : XmssSigning) {before after : ForkedBeaconState preset} :
    Step config checks before after → Prop
  | .slot _ => True
  | .block _ signed _ _ => signed.message.proposerIndex ∈ honest ∧
      HonestBlock config before.state (key signed.message.proposerIndex)
        (vrfSeed signed.message.proposerIndex) signed.message ∧
      (∀ vote ∈ blockVotes config before.state signed.message,
        HonestRecentVote config honest payloadVote late before.state vote) ∧
      HonestXmssBlock config honest key signing before.state signed

/-- An honest vote of the current epoch is an honest recent vote, for any selector. -/
theorem HonestVote.toRecent {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64}
    {late : Slot → Prop} {fork : Fork} {state : BeaconState preset fork}
    {vote : ValidatorIndex × AttestationData}
    (honestVote : HonestVote config honest payloadVote state vote) :
    HonestRecentVote config honest payloadVote late state vote where
  honest := honestVote.honest
  slot := honestVote.slot.trans honestVote.target.symm
  recent := .inl honestVote.target
  head := honestVote.head
  source := by
    rw [ite_eq_left honestVote.target]
    exact honestVote.source
  targetRoot := by
    rw [honestVote.target]
    exact honestVote.targetRoot
  committee := by
    rw [honestVote.target]
    exact honestVote.committee

/-- A step of an honest continuation is a step whose votes are honest recent votes. -/
theorem Step.Honest.toRecent {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64}
    {late : Slot → Prop} {key : ValidatorIndex → Signatures.SecretKey}
    {vrfSeed : ValidatorIndex → Bytes32} {before after : ForkedBeaconState preset}
    {step : Step config checks before after}
    (honestStep : step.Honest config honest payloadVote key vrfSeed signing) :
    step.HonestRecent config honest payloadVote late key vrfSeed signing := by
  cases step with
  | slot _ => trivial
  | block _ _ _ _ =>
    obtain ⟨proposer, block, votes, xmss⟩ := honestStep
    exact ⟨proposer, block, fun vote listed => (votes vote listed).toRecent, xmss⟩

/-! ## The votes that a block gathers -/

/-- From Altair, the state after a block holds the timely target flag of each honest window voter.

The committees and the flag are those of the target epoch, the epoch of the slot.

Before Altair it says nothing. -/
def GathersIncludedVotes (config : Config) (honest : Finset ValidatorIndex) (late : Slot → Prop)
    (gap : Nat) {fork : Fork} (state after : BeaconState preset fork) : Prop :=
  ∀ (altair : .altair ≤ fork) (slot : Slot), IncludableSlot late gap state slot →
    ∀ (index : CommitteeIndex) (members : Array ValidatorIndex),
      index < getCommitteeCountPerSlot config state (computeEpochAtSlot preset slot) →
      getBeaconCommittee config state slot index = .ok members →
      ∀ member ∈ members, member ∈ honest →
        TargetFlagAt (recentParticipation after altair
          (computeEpochAtSlot preset slot == getCurrentEpoch state)) member.toNat

/-- An honest block passes at a state and gathers its window. -/
def ProposesIncluded (config : Config) (checks : SignatureChecks) (honest : Finset ValidatorIndex)
    (payloadVote : Slot → UInt64) (key : ValidatorIndex → Signatures.SecretKey)
    (vrfSeed : ValidatorIndex → Bytes32) (signing : XmssSigning) (late : Slot → Prop) (gap : Nat)
    {fork : Fork} (state : BeaconState preset fork) : Prop :=
  ∃ (after : BeaconState preset fork) (engine : ExecutionEngine preset fork)
    (signed : SignedBeaconBlock preset fork) (due : upgradeDue config ⟨fork, state⟩ = false)
    (ok : applySignedBlock config checks engine state signed true = .ok after),
    (Step.block engine signed due ok).HonestRecent config honest payloadVote late key vrfSeed
        signing ∧
      GathersIncludedVotes config honest late gap state after

/-! ## The slots of the window -/

/-- The slots of the window form a list in increasing order, of at most the gap as length. -/
private theorem exists_includable {fork : Fork} (state : BeaconState preset fork)
    (late : Slot → Prop) (gap : Nat) :
    ∃ window : List Slot, (∀ slot, slot ∈ window ↔ IncludableSlot late gap state slot) ∧
      window.length ≤ gap ∧ window.Pairwise (· < ·) := by
  classical
  have small : state.slot.toNat < 2 ^ 64 := UInt64.toNat_lt _
  have size : UInt64.size = 2 ^ 64 := rfl
  refine ⟨((List.range' (state.slot.toNat - gap)
      (state.slot.toNat - (state.slot.toNat - gap))).map Nat.toUInt64).filter
    (fun slot => decide (IncludableSlot late gap state slot)), fun slot => ?_, ?_, ?_⟩
  · simp only [List.mem_filter, List.mem_map, List.mem_range'_1, decide_eq_true_eq]
    constructor
    · exact fun ⟨_, includable⟩ => includable
    · intro includable
      refine ⟨⟨slot.toNat, ?_, by simp⟩, includable⟩
      have before := UInt64.lt_iff_toNat_lt.mp includable.2.1
      have within := includable.2.2.2
      omega
  · refine (List.length_filter_le _ _).trans ?_
    simp only [List.length_map, List.length_range']
    omega
  · refine List.Pairwise.filter _ (List.pairwise_map.mpr ?_)
    refine (List.pairwise_lt_range' (s := state.slot.toNat - gap)
      (n := state.slot.toNat - (state.slot.toNat - gap))).imp_of_mem ?_
    intro a b memberA memberB lt
    rw [List.mem_range'_1] at memberA memberB
    rw [UInt64.lt_iff_toNat_lt, Nat.toUInt64_eq, Nat.toUInt64_eq,
      UInt64.toNat_ofNat_of_lt' (by omega), UInt64.toNat_ofNat_of_lt' (by omega)]
    exact lt

/-! ## The PQ honest block -/

variable {fork : Base.Fork}

/-- From PQ, an honest proposer gathers the votes that its block may carry.

It reads the conditions of a proposal, and the PQ conditions of the honest block.

It also takes assumptions on the leanXMSS keys and on the STARK prover.

The window reaches the previous epoch at the slots that `late` takes.

So the facts that the conditions state for the current epoch are also asked for the previous one. -/
theorem exists_honestBlock_gathersIncludedVotes [LawfulSszType (BeaconBlockBody preset fork)]
    [LawfulSszProjection (BeaconState preset fork)] [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
    (valid : config.CommitteeCountsValid preset)
    {budget scoreBound gap : Nat} (pq : .pq ≤ fork)
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (periodFits :
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    (roots : preset.RootsReachPreviousEpoch)
    (gloasRoots : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    (incrementLe : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ preset.largestEffectiveBalance)
    (committeesPositive : 0 < preset.MAX_COMMITTEES_PER_SLOT_PQ)
    {checks : SignatureChecks}
    {state : BeaconState preset fork} {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64}
    {key : ValidatorIndex → Signatures.SecretKey} {vrfSeed : ValidatorIndex → Bytes32}
    {proposer : ValidatorIndex} {late : Slot → Prop}
    (proposed : getBeaconProposerIndex state = .ok proposer) (honestProposer : proposer ∈ honest)
    (fresh : state.latestBlockHeader.slot < state.slot)
    (notDue : upgradeDue config ⟨fork, state⟩ = false)
    (conditions : ProposalConditions config checks honest payloadVote key vrfSeed budget
      scoreBound gap state proposer)
    -- The PQ conditions of the honest block: the proposer's VRF commitment and the VRF tree size.
    (committed : ∀ validator, getValidator state proposer = .ok validator →
      validator.vrfRoot = computeVrfRoot (vrfSeed proposer))
    (inTree : state.slot.toNat < 2 ^ VRF_TREE_DEPTH.toNat)
    -- An assumption: each honest voter of the window owns its leanXMSS key at its vote's leaf.
    --
    -- The leaf is the one that its signer draws for its vote.
    (keyPairs : ∀ slot : Slot, IncludableSlot late gap state slot →
      ∀ (committeeIndex : CommitteeIndex) (committee : Array ValidatorIndex),
        committeeIndex < getCommitteeCountPerSlot config state (computeEpochAtSlot preset slot) →
        getBeaconCommittee config state slot committeeIndex = .ok committee →
        ∀ index ∈ committee, index ∈ honest → ∃ validator,
          getValidator state index = .ok validator ∧ ∀ root,
            checks.xmss.verify validator.xmssPubkey root
              (signing.prover.sign (signing.sinceKey index pq)
                (drawnAttestationLeaf signing index (computeEpochAtSlot preset slot) pq)
                root) = true)
    -- An assumption: the proposer owns its leanXMSS key at the leaf of the block.
    (blockKeyPair : ∃ validator, getValidator state proposer = .ok validator ∧
      ∀ root, checks.xmss.verify validator.xmssPubkey root
        (signing.prover.sign (signing.key proposer)
          (signing.leaf proposer (.proposal state.slot)) root) = true)
    -- The duties of the proposer take the block of the slot.
    (proposalListed : .proposal state.slot ∈ signing.duties proposer)
    -- The duties of each honest voter of the window take its vote, for the epoch of its slot.
    (votesListed : ∀ slot : Slot, IncludableSlot late gap state slot →
      ∀ (committeeIndex : CommitteeIndex) (committee : Array ValidatorIndex),
        committeeIndex < getCommitteeCountPerSlot config state (computeEpochAtSlot preset slot) →
        getBeaconCommittee config state slot committeeIndex = .ok committee →
        ∀ index ∈ committee, index ∈ honest →
          .attestation (computeEpochAtSlot preset slot) ∈ signing.duties index)
    -- Assumptions on the prover: it proves the signatures and keeps proofs valid in a merge.
    (proves : signing.prover.ProveCompleteOn checks.xmss)
    (merges : signing.prover.MergeSoundOn checks.xmss)
    -- An assumption: the proofs of each selected slot build.
    (aggregated : ∀ data attestation, IncludableSlot late gap state data.slot →
      honestSlotAggregate (Nat.le_trans (by decide) pq) config state honest key signing.prover
        signing.sinceKey (drawnAttestationLeaf signing) data = .ok attestation →
      ∃ slotProofs, honestSlotProofs pq config state honest key signing.prover signing.sinceKey
        (drawnAttestationLeaf signing) signing.prover data = .ok slotProofs)
    -- The merge of the proofs of a selected list, ordered by slot, fits in a proof.
    --
    -- At the empty list it holds, since a block without attestations keeps the empty proof.
    --
    -- The acceptance of the checks gives no bound on the bytes, so this is an assumption.
    (merged : ∀ (datas : List AttestationData) (proofs : List (List (AttestationProof preset))),
      (∀ data ∈ datas, IncludableSlot late gap state data.slot) →
      datas.Pairwise (fun one two => one.slot < two.slot) →
      datas.length ≤ preset.MAX_ATTESTATIONS_PQ.toNat →
      List.Forall₂ (fun data slotProofs => honestSlotProofs pq config state honest key
        signing.prover signing.sinceKey (drawnAttestationLeaf signing) signing.prover data =
          .ok slotProofs) datas proofs →
      ∃ proof, getBlockProof signing.prover proofs.flatten.toArray = .ok proof)
    -- The facts that the conditions state for the current epoch, for the previous-epoch slots.
    --
    -- These are assumptions, as the conditions are for the current epoch.
    (previousPayloadVotes : ∀ slot : Slot, IncludableSlot late gap state slot →
      computeEpochAtSlot preset slot = getPreviousEpoch state →
        payloadVote slot < 2 ∧ ∀ data : AttestationData, data.slot = slot →
          getBlockRootAtSlot state slot = .ok data.beaconBlockRoot →
          isAttestationSameSlot state data = .ok true → payloadVote slot = 0)
    (previousShuffleRoom : (∃ slot, IncludableSlot late gap state slot ∧
        computeEpochAtSlot preset slot = getPreviousEpoch state) →
      (getActiveValidatorIndices state (getPreviousEpoch state)).length *
        ((getCommitteeCountPerSlot config state (getPreviousEpoch state)).toNat *
          preset.SLOTS_PER_EPOCH.toNat) < 2 ^ 64)
    (previousCommitteeSizes : ∀ (slot : Slot) (index : CommitteeIndex) committee,
      IncludableSlot late gap state slot →
      computeEpochAtSlot preset slot = getPreviousEpoch state →
      index < getCommitteeCountPerSlot config state (getPreviousEpoch state) →
      getBeaconCommittee config state slot index = .ok committee →
        committee.size ≤ preset.MAX_VALIDATORS_PER_COMMITTEE.toNat) :
    ProposesIncluded config checks honest payloadVote key vrfSeed signing late gap state := by
  classical
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  have notBefore : ¬fork < .pq := Nat.not_lt_of_ge pq
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by
    have := roots.twoSlots
    omega
  have reach := roots.reach
  have slotRoom := conditions.slotRoom
  have attestationsEq : (parameters preset fork).MAX_ATTESTATIONS = preset.MAX_ATTESTATIONS_PQ := by
    simp only [parameters, ge_iff_le, pq, ↓reduceIte]
  have most : maxCommitteesPerSlot preset fork = preset.MAX_COMMITTEES_PER_SLOT_PQ := by
    simp only [maxCommitteesPerSlot, pq, ↓reduceIte]
  have epochNat (slot : Slot) :
      (computeEpochAtSlot preset slot).toNat = slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
    rw [computeEpochAtSlot, UInt64.toNat_div]
  obtain ⟨window, windowMem, windowLength, windowOrdered⟩ := exists_includable state late gap
  -- A slot of the window is in the epoch of the state or the one before, so within two epochs.
  have near : ∀ slot, IncludableSlot late gap state slot →
      (computeEpochAtSlot preset slot).toNat * preset.SLOTS_PER_EPOCH.toNat ≤ slot.toNat ∧
        state.slot.toNat < (computeEpochAtSlot preset slot).toNat *
          preset.SLOTS_PER_EPOCH.toNat + 2 * preset.SLOTS_PER_EPOCH.toNat := by
    intro slot includable
    have close : (getCurrentEpoch state).toNat ≤ (computeEpochAtSlot preset slot).toNat + 1 := by
      rcases includable.1 with same | ⟨same, -⟩ <;> rw [same]
      · omega
      · rw [getPreviousEpoch_toNat]
        omega
    rw [getCurrentEpoch_toNat, epochNat] at close
    rw [epochNat]
    have low := Nat.div_mul_le_self slot.toNat preset.SLOTS_PER_EPOCH.toNat
    have high : state.slot.toNat < state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat *
        preset.SLOTS_PER_EPOCH.toNat + preset.SLOTS_PER_EPOCH.toNat := by
      have := Nat.lt_mul_div_succ state.slot.toNat positive
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm preset.SLOTS_PER_EPOCH.toNat] at this
      exact this
    have stretched := Nat.mul_le_mul_right preset.SLOTS_PER_EPOCH.toNat close
    rw [Nat.add_mul, Nat.one_mul] at stretched
    omega
  -- The head of each slot of the window has a root.
  have headOk : ∀ slot, IncludableSlot late gap state slot →
      getBlockRootAtSlot state slot =
        .ok ((getBlockRootAtSlot state slot).toOption.getD default) := by
    intro slot includable
    have before := UInt64.lt_iff_toNat_lt.mp includable.2.1
    obtain ⟨low, high⟩ := near slot includable
    obtain ⟨root, read⟩ := getBlockRootAtSlot_exists (state := state) (slot := slot) before
      (by omega) (by omega) (by omega)
    rw [read]
    rfl
  -- The first slot of the epoch of each slot of the window has a root.
  have targetOk : ∀ slot, IncludableSlot late gap state slot →
      getBlockRoot state (computeEpochAtSlot preset slot) =
        .ok ((getBlockRoot state (computeEpochAtSlot preset slot)).toOption.getD default) := by
    intro slot includable
    have before := UInt64.lt_iff_toNat_lt.mp includable.2.1
    obtain ⟨low, high⟩ := near slot includable
    obtain ⟨root, read⟩ := getBlockRoot_exists (state := state)
      (epoch := computeEpochAtSlot preset slot) (by omega) (by omega) (by omega)
    rw [read]
    rfl
  -- The shuffle of the epoch of each slot of the window fits in 64 bits.
  have shuffleAt : ∀ slot, IncludableSlot late gap state slot →
      (getActiveValidatorIndices state (computeEpochAtSlot preset slot)).length *
        ((getCommitteeCountPerSlot config state (computeEpochAtSlot preset slot)).toNat *
          preset.SLOTS_PER_EPOCH.toNat) < 2 ^ 64 := by
    intro slot includable
    rcases includable.1 with same | ⟨same, -⟩ <;> rw [same]
    · exact conditions.shuffleRoom
    · exact previousShuffleRoom ⟨slot, includable, same⟩
  -- Each committee of the epoch of each slot of the window has at most the largest size.
  have sizesAt : ∀ slot, IncludableSlot late gap state slot →
      ∀ (index : CommitteeIndex) committee,
      index < getCommitteeCountPerSlot config state (computeEpochAtSlot preset slot) →
      getBeaconCommittee config state slot index = .ok committee →
        committee.size ≤ preset.MAX_VALIDATORS_PER_COMMITTEE.toNat := by
    intro slot includable index committee below read
    rcases includable.1 with same | ⟨same, -⟩
    · exact conditions.committeeSizes slot index committee same (same ▸ below) read
    · exact previousCommitteeSizes slot index committee includable same (same ▸ below) read
  -- The data of the vote of a slot of the window.
  --
  -- It heads the latest block at its slot or before, and targets the epoch of its slot.
  --
  -- Its source is the justified checkpoint of that epoch, and its index the payload vote.
  obtain ⟨voteData, voteDataEq⟩ : ∃ voteData : Slot → AttestationData,
      ∀ slot, voteData slot =
        { slot, index := payloadVote slot,
          beaconBlockRoot := (getBlockRootAtSlot state slot).toOption.getD default,
          source := if computeEpochAtSlot preset slot = getCurrentEpoch state then
              state.currentJustifiedCheckpoint
            else state.previousJustifiedCheckpoint,
          target := ⟨computeEpochAtSlot preset slot,
            (getBlockRoot state (computeEpochAtSlot preset slot)).toOption.getD default⟩ } :=
    ⟨_, fun _ => rfl⟩
  -- The block carries one honest aggregate per slot of the window with an honest member.
  obtain ⟨datas, datasMem, datasLength, datasOrdered⟩ : ∃ datas : List AttestationData,
      (∀ data, data ∈ datas ↔ ∃ slot, IncludableSlot late gap state slot ∧
        (∃ committeeIndex : CommitteeIndex, ∃ members, ∃ index,
          committeeIndex <
            getCommitteeCountPerSlot config state (computeEpochAtSlot preset slot) ∧
          getBeaconCommittee config state slot committeeIndex = .ok members ∧ index ∈ members ∧
          index ∈ honest) ∧ data = voteData slot) ∧ datas.length ≤ gap ∧
        datas.Pairwise (fun one two => one.slot < two.slot) := by
    refine ⟨(window.filter fun slot => decide (∃ committeeIndex : CommitteeIndex,
        ∃ members, ∃ index,
          committeeIndex <
            getCommitteeCountPerSlot config state (computeEpochAtSlot preset slot) ∧
          getBeaconCommittee config state slot committeeIndex = .ok members ∧ index ∈ members ∧
          index ∈ honest)).map voteData, fun data => ?_, ?_, ?_⟩
    · simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, windowMem]
      constructor
      · rintro ⟨slot, ⟨includable, seated⟩, rfl⟩
        exact ⟨slot, includable, seated, rfl⟩
      · rintro ⟨slot, includable, seated, rfl⟩
        exact ⟨slot, ⟨includable, seated⟩, rfl⟩
    · rw [List.length_map]
      exact (List.length_filter_le _ _).trans windowLength
    · refine List.pairwise_map.mpr ((windowOrdered.filter _).imp fun lt => ?_)
      rw [voteDataEq, voteDataEq]
      exact lt
  have datasIncludable : ∀ data ∈ datas, IncludableSlot late gap state data.slot := by
    intro data listed
    obtain ⟨slot, includable, -, rfl⟩ := (datasMem data).mp listed
    rw [voteDataEq]
    exact includable
  -- The count of committees of a slot is at most the largest number, which is positive.
  have countBelow : ∀ epoch, (getCommitteeCountPerSlot config state epoch).toNat ≤
      (maxCommitteesPerSlot preset fork).toNat :=
    fun epoch => toNat_getCommitteeCountPerSlot_le valid state epoch (most ▸ committeesPositive)
  -- The committees of each slot of the window have at most the attesters of an aggregate.
  have fitsAt : ∀ slot, IncludableSlot late gap state slot → ∀ committees, (List.range
      (getCommitteeCountPerSlot config state (computeEpochAtSlot preset slot)).toNat).mapM
        (fun position => getBeaconCommittee config state slot position.toUInt64) =
          .ok committees →
      (committees.map (·.size)).sum ≤ maxAttesters preset fork := by
    intro slot includable committees listedOk
    -- Each committee of the slot has at most the largest size, and there are few enough.
    have total := Base.sum_map_le (xs := committees) (f := Array.size)
        (high := preset.MAX_VALIDATORS_PER_COMMITTEE.toNat) fun committee committeeListed => by
      obtain ⟨position, positionListed, read⟩ := mapM_ok_mem listedOk committee committeeListed
      exact sizesAt slot includable _ committee
        (Uint64.toUInt64_lt_of_lt (List.mem_range.mp positionListed)) read
    rw [mapM_ok_length listedOk, List.length_range] at total
    simp only [maxAttesters, electra, ↓reduceIte]
    exact total.trans (Nat.mul_comm _ _ ▸ Nat.mul_le_mul_left _ (countBelow _))
  -- Each slot of the window with an honest member has an honest aggregate.
  obtain ⟨attestations, attestationsOk⟩ := mapM_exists_ok
      (f := honestSlotAggregate electra config state honest key signing.prover signing.sinceKey
          (drawnAttestationLeaf signing))
      (xs := datas)
      fun data listed => by
    obtain ⟨slot, includable, ⟨committeeIndex, members, index, below, committeeOk, seated,
      honestIndex⟩, rfl⟩ := (datasMem data).mp listed
    obtain ⟨committees, listedOk⟩ :=
      committees_exists_ok committeeOk seated positive (shuffleAt slot includable)
    exact honestSlotAggregate_exists_ok_of_pq_le valid pq committeesPositive
      (committees := committees) (by rw [voteDataEq]; exact listedOk)
      (fitsAt slot includable committees listedOk)
      ⟨members, mem_of_mapM_getBeaconCommittee listedOk (UInt64.lt_iff_toNat_lt.mp below)
        committeeOk, List.ne_nil_of_mem (mem_honestSigners.mpr ⟨seated, honestIndex⟩)⟩
  have made := List.mapM_eq_ok_iff_forall₂.mp attestationsOk
  have attestationsLength : attestations.length = datas.length := mapM_ok_length attestationsOk
  have lengthFits : datas.length ≤ (parameters preset fork).MAX_ATTESTATIONS.toNat := by
    have capacity := conditions.capacity
    rw [ite_eq_left electra, Nat.mul_one] at capacity
    exact datasLength.trans capacity
  have countedPq : datas.length ≤ preset.MAX_ATTESTATIONS_PQ.toNat := by
    rw [← attestationsEq]
    exact lengthFits
  -- The prover of the signing proves the signatures of each slot and merges the proofs.
  obtain ⟨proofs, proofsOk⟩ := mapM_exists_ok
      (f := honestSlotProofs pq config state honest key signing.prover signing.sinceKey
          (drawnAttestationLeaf signing) signing.prover)
      (xs := datas)
      fun data listed => by
    obtain ⟨attestation, -, built⟩ := exists_mem_of_forall₂ made listed
    exact aggregated data attestation (datasIncludable data listed) built
  have proven := List.mapM_eq_ok_iff_forall₂.mp proofsOk
  obtain ⟨proof, proofOk⟩ := merged datas proofs datasIncludable datasOrdered countedPq proven
  obtain ⟨engine, block, honestBlock, noParentRequests, carried, proofEq, executes, deposited,
    registryRoom, pendingRoom, -, bodySized, withdraws, afterSized⟩ :=
      conditions.complete attestations
      (by rw [attestationsLength]; exact lengthFits) (fun _ => proof)
  have proposerIs : block.proposerIndex = proposer :=
    Except.ok.inj (honestBlock.proposer.symm.trans proposed)
  have honestBlock' : HonestBlock config state (key block.proposerIndex)
      (vrfSeed block.proposerIndex) block := by
    rw [proposerIs]
    exact honestBlock
  have room := conditions.room
  have scaledLe := Nat.mul_le_mul_right
    (state.validators.data.size * (64 * preset.baseRewardCeiling) / 448) lengthFits
  obtain ⟨after, processed, flagged⟩ := processBlock_honestBlock_honestSlotAggregate
    (datas := datas) (sized := bodySized) (withdraws := withdraws)
    (noParentRequests := noParentRequests) (gloasRoots := fun _ => gloasRoots)
    (paymentRoom := conditions.paymentRoom)
    (checks := checks) (blsChecked := fun before => absurd before notBefore)
    (committed := fun _ => by rw [proposerIs]; exact committed) (inTree := fun _ => inTree)
    (earlyPq := fun data listed _ => by
      have delayed := (datasIncludable data listed).2.2.1
      rw [minAttestationInclusionDelay_of_pq_le pq] at delayed
      exact delayed)
    (aggregator := signing.prover) (merger := signing.prover) (proofs := proofs)
    (keyPairs := fun _ data listed committeeIndex committee below committeeOk index seated
      honestIndex => by
      obtain ⟨slot, includable, -, rfl⟩ := (datasMem data).mp listed
      rw [voteDataEq] at below committeeOk ⊢
      exact keyPairs slot includable committeeIndex committee below committeeOk index seated
        honestIndex)
    (proves := fun _ => proves) (merges := fun _ => merges) (aggregated := fun _ => proven)
    (merged := fun _ => by rw [proofEq]; exact proofOk)
    electra apart honestBlock'
    (by
      rw [proposerIs, Finset.insert_eq_of_mem honestProposer]
      exact conditions.registered)
    (by rw [proposerIs]; exact conditions.unslashed) fresh conditions.votesRoom periodFits
    deposited registryRoom (fun before => pendingRoom electra before) conditions.scores executes
    conditions.syncKeys roots slotRoom increment scaled incrementLe conditions.holds
    conditions.participation (by omega)
    (fun data listed => by
      obtain ⟨slot, includable, -, rfl⟩ := (datasMem data).mp listed
      rw [voteDataEq]
      exact includable.1.symm.imp_left (·.1))
    (fun data listed => by
      obtain ⟨slot, -, -, rfl⟩ := (datasMem data).mp listed
      rw [voteDataEq])
    (fun data listed => UInt64.lt_iff_toNat_lt.mp (datasIncludable data listed).2.1)
    (fun _ _ before => absurd before notBefore)
    (fun data listed => by
      -- The index of each aggregate is the payload vote of its slot.
      obtain ⟨slot, includable, -, rfl⟩ := (datasMem data).mp listed
      rw [ite_eq_left gloas, voteDataEq]
      have before := includable.2.1
      have within := includable.2.2.2
      rcases includable.1 with same | ⟨same, -⟩
      · obtain ⟨small, sameSlot⟩ := conditions.payloadVotes gloas slot same before within
        exact ⟨small, sameSlot _ rfl (headOk slot includable)⟩
      · obtain ⟨small, sameSlot⟩ := previousPayloadVotes slot includable same
        exact ⟨small, sameSlot _ rfl (headOk slot includable)⟩)
    (fun data listed => by
      obtain ⟨slot, includable, -, rfl⟩ := (datasMem data).mp listed
      rw [voteDataEq]
      exact shuffleAt slot includable)
    (fun data listed => by
      obtain ⟨slot, -, -, rfl⟩ := (datasMem data).mp listed
      rw [voteDataEq])
    (fun _ _ _ _ before => absurd before notBefore)
    (by rw [carried]; exact made)
  -- The proposer signs the block with leanXMSS, and the step of the run passes.
  obtain ⟨root, signature, -, signatureOk, applied⟩ := applySignedBlock_of_processBlock_of_pq_le
    (prover := signing.prover) (key := signing.key proposer)
    (leaf := signing.leaf proposer (.proposal state.slot)) pq honestBlock'.slot
    (by rw [proposerIs]; exact blockKeyPair) processed (afterSized gloas after processed)
  refine ⟨after, engine, _, notDue, applied,
    ⟨?_, ?_, ?_, fun _ => ⟨?_, ?_, ?_, datas, proofs, ?_, proven, ?_⟩⟩, ?_⟩
  · show block.proposerIndex ∈ honest
    rw [proposerIs]
    exact honestProposer
  · -- The block steps read no state root, so the signed block is honest too.
    obtain ⟨base, eth1, deposits, requests, noParentRequests⟩ := honestBlock'
    cases base
    exact ⟨by constructor <;> assumption, eth1, deposits, requests, noParentRequests⟩
  · -- Each vote of the block is that of an honest member of a committee of the window.
    rintro ⟨index, data⟩ ⟨attestation, listed, sameData, indices, indicesOk, attesting⟩
    have listed' : attestation ∈ attestations := by
      rw [← carried]
      exact Array.mem_toList_iff.mpr listed
    obtain ⟨vote, voteListed, built⟩ := exists_mem_of_forall₂ made.flip listed'
    obtain ⟨slot, includable, -, rfl⟩ := (datasMem vote).mp voteListed
    obtain ⟨dataEq, signers⟩ := honestSlotAggregate_signers electra built
    obtain ⟨honestIndex, committeeIndex, committee, below, committeeOk, seated⟩ :=
      signers indices indicesOk index attesting
    dsimp only at sameData
    rw [sameData, dataEq]
    rw [voteDataEq] at below committeeOk ⊢
    refine ⟨honestIndex, rfl, includable.1, headOk slot includable, rfl,
      targetOk slot includable, ⟨committeeIndex, committee, below, committeeOk, seated, ?_⟩⟩
    simp only [gloas, ↓reduceIte]
  · -- The duties of the proposer take the block.
    change .proposal state.slot ∈ signing.duties block.proposerIndex
    rw [proposerIs]
    exact proposalListed
  · -- The proposer signs the block at the leaf of that duty.
    change getBlockXmssSignature config state signing.prover { block with stateRoot := root }
      (signing.key block.proposerIndex) (signing.leaf block.proposerIndex (.proposal state.slot)) =
        .ok signature
    rw [← proposerIs] at signatureOk
    exact signatureOk
  · -- The duties of each voter of the block take its vote.
    rintro ⟨index, data⟩ ⟨attestation, listed, sameData, indices, indicesOk, attesting⟩
    have listed' : attestation ∈ attestations := by
      rw [← carried]
      exact Array.mem_toList_iff.mpr listed
    obtain ⟨vote, voteListed, built⟩ := exists_mem_of_forall₂ made.flip listed'
    obtain ⟨slot, includable, -, rfl⟩ := (datasMem vote).mp voteListed
    obtain ⟨dataEq, signers⟩ := honestSlotAggregate_signers electra built
    obtain ⟨honestIndex, committeeIndex, committee, below, committeeOk, seated⟩ :=
      signers indices indicesOk index attesting
    dsimp only at sameData
    rw [sameData, dataEq]
    rw [voteDataEq] at below committeeOk ⊢
    exact votesListed slot includable committeeIndex committee below committeeOk index seated
      honestIndex
  · -- Each attestation of the block is the honest aggregate of a slot of the window.
    change List.Forall₂ _ datas block.body.attestations.data.toList
    rw [carried]
    exact made
  · -- The proof of the block merges the proofs of those slots.
    change getBlockProof signing.prover proofs.flatten.toArray = .ok (block.body.proof _)
    rw [proofEq]
    exact proofOk
  · -- Each honest member of a committee of the window has the flag.
    intro altair slot includable committeeIndex members below committeeOk member seated
      honestMember
    have listed := (datasMem (voteData slot)).mpr
      ⟨slot, includable, ⟨committeeIndex, members, member, below, committeeOk, seated,
        honestMember⟩, rfl⟩
    have flag := flagged _ listed (by rw [voteDataEq]; exact targetOk slot includable)
      committeeIndex members (by rw [voteDataEq]; exact below)
      (by rw [voteDataEq]; exact committeeOk) member seated honestMember
    rw [voteDataEq] at flag
    exact flag

end EthLib.Consensus
