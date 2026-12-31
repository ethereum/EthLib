module

public import EthLib.Consensus.Proofs.HonestBlock
public import EthLib.Consensus.Proofs.LivenessContinuation

/-!
# Proofs: an honest proposer gathers the target votes of the slots shortly before it

An honest proposer at a slot carries the honest votes of the recent slots of its epoch.

Those are the slots of the current epoch before its own, by at most a gap.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Serialization.Ssz Serialization.Ssz.SszType Cryptography.Xmss

variable {preset : Preset} {fork : Base.Fork} {config : Config}

variable {signing : XmssSigning}

/-- The signing root of the honest vote at a slot, targeting the current epoch, for a committee. -/
def IsVoteRoot (config : Config) (payloadVote : Slot → UInt64) (state : BeaconState preset fork)
    (slot : Slot) (index : CommitteeIndex) (root : Root) : Prop :=
  -- The vote is at the slot; its index is the committee before Electra, and zero from Electra.
  --
  -- From Gloas its index is the payload vote of the slot.
  ∃ (data : AttestationData) (domain : Domain), data.slot = slot ∧
    data.index = (if .glamsterdam ≤ fork then payloadVote slot
      else if .pectra ≤ fork then 0 else index) ∧
    -- It heads the latest block at its slot or before.
    getBlockRootAtSlot state slot = .ok data.beaconBlockRoot ∧
    -- Its source is the current justified checkpoint.
    data.source = state.currentJustifiedCheckpoint ∧
    -- It targets the latest block at the first slot of the current epoch or before.
    data.target.epoch = getCurrentEpoch state ∧
    getBlockRoot state (getCurrentEpoch state) = .ok data.target.root ∧
    -- The root is under the attester domain at that epoch.
    getDomain config state DOMAIN_BEACON_ATTESTER (some data.target.epoch) = .ok domain ∧
    computeSigningRoot data domain = .ok root

/-- The conditions on a state for its honest proposer to carry the votes of the gap before it.

At Heze a proposer can specify the requests of a full parent.

Completion uses the signature checks of the run for the parent and execution steps.

From PQ they name no leanXMSS key, and they do not ask the proof of a block to verify.

So the result from PQ also asks for the leanXMSS keys and the STARK proofs.

It also asks for some facts at the selected slots of the previous epoch.

These conditions state those facts for the current epoch only. -/
structure ProposalConditions (config : Config) (checks : SignatureChecks)
    (honest : Finset ValidatorIndex)
    (payloadVote : Slot → UInt64) (key : ValidatorIndex → Signatures.SecretKey)
    (vrfSeed : ValidatorIndex → Bytes32)
    (budget scoreBound gap : Nat) (state : BeaconState preset fork) (proposer : ValidatorIndex)
    (parent : Option (ExecutionRequests preset fork) := none) : Prop where
  /-- Each honest validator is in the registry.

  Before PQ it holds the BLS public key of its secret key. -/
  registered : ∀ index ∈ honest, ∃ validator,
    getValidator state index = .ok validator ∧
      (fork < .pq → validator.pubkey = Signatures.skToPk (key index))
  /-- The proposer is not slashed. -/
  unslashed : ∀ validator, getValidator state proposer = .ok validator →
    validator.slashed = false
  /-- The state is within the budget. -/
  holds : WithinBudget budget scoreBound state
  /-- The flags of participation match the registry. -/
  participation : ParticipationMatches state
  /-- The inactivity scores match the registry. -/
  scores : InactivityScoresMatch state
  /-- Before Heze, the votes on the deposit contract leave room for one more. -/
  votesRoom : ∀ before : fork < .hegota, (state.eth1DataVotes before).data.size <
    preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat
  /-- From Altair to Heze, each key of the current sync committee is in the registry. -/
  syncKeys : ∀ altair : .altair ≤ fork ∧ fork < .pq,
    ∀ pubkey ∈ (state.currentSyncCommittee altair).value.pubkeys.toList,
      ∃ validator ∈ state.validators.data.toList, validator.pubkey = pubkey
  /-- The slot plus the length of the buffer of roots fits in 64 bits. -/
  slotRoom : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64
  /-- Without parent requests the budget leaves room for the rewards of a full block.

  With a specified parent or from PQ, completion asks for room with parent deposits added. -/
  room : fork < (if parent.isSome then .hegota else .pq) →
    budget + (parameters preset fork).MAX_ATTESTATIONS.toNat *
      (state.validators.data.size * (64 * preset.baseRewardCeiling) / 448) +
    state.validators.data.size * (64 * preset.baseRewardCeiling) < 2 ^ 64
  /-- From Gloas, the payload vote of each slot of the gap is 0 or 1.

  A vote on the block of its own slot cannot see the payload, so there it is 0.

  The theorems hold for every such choice, so they cover the vote of an honest attester.

  That vote is 1 when it sees the payload of its head block, and 0 otherwise. -/
  payloadVotes : .glamsterdam ≤ fork → ∀ slot : Slot,
    computeEpochAtSlot preset slot = getCurrentEpoch state → slot < state.slot →
    state.slot.toNat ≤ slot.toNat + gap →
      payloadVote slot < 2 ∧ ∀ data : AttestationData, data.slot = slot →
        getBlockRootAtSlot state slot = .ok data.beaconBlockRoot →
        isAttestationSameSlot state data = .ok true → payloadVote slot = 0
  /-- Without parent requests each pending payment has room for the budget.

  The votes of the block add their stake to the payment that they name.

  With a specified parent or from PQ, completion asks for room with parent deposits added. -/
  paymentRoom : ∀ gloas : .glamsterdam ≤ fork, fork < (if parent.isSome then .hegota else .pq) →
    ∀ payment ∈ (state.builderPendingPayments gloas).elements.toList,
      payment.weight.toNat + budget < 2 ^ 64
  /-- Parent requests need room for the least exit churn and one increment.

  At Heze a switch to compounding also needs the activation balance within the Electra cap. -/
  requestsRoom : match parent with
    | none => .pq ≤ fork → config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat ≤ budget ∧
        preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ budget
    | some _ => config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat ≤ budget ∧
        preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ budget ∧
        preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA
  /-- The active validators times the committees of the current epoch fit in 64 bits. -/
  shuffleRoom : (getActiveValidatorIndices state (getCurrentEpoch state)).length *
    ((getCommitteeCountPerSlot config state (getCurrentEpoch state)).toNat *
      preset.SLOTS_PER_EPOCH.toNat) < 2 ^ 64
  /-- Each committee of the current epoch has at most the largest size of a committee.

  This is an assumption.

  A bound on the active count gives it, for a preset whose committee sizes fit. -/
  committeeSizes : ∀ (slot : Slot) (index : CommitteeIndex) committee,
    computeEpochAtSlot preset slot = getCurrentEpoch state →
    index < getCommitteeCountPerSlot config state (getCurrentEpoch state) →
    getBeaconCommittee config state slot index = .ok committee →
      committee.size ≤ preset.MAX_VALIDATORS_PER_COMMITTEE.toNat
  /-- The gap times the attestations of one slot fit in a block. -/
  capacity : gap * (if .pectra ≤ fork then 1
      else (getCommitteeCountPerSlot config state (getCurrentEpoch state)).toNat) ≤
    (parameters preset fork).MAX_ATTESTATIONS.toNat
  /-- Before PQ, the honest signatures of the vote of a committee of the gap do not cancel.

  They do not aggregate to the point at infinity, so their keys do not sum to zero either.

  This is an assumption. -/
  committeeKeys : fork < .pq → ∀ (slot : Slot) (index : CommitteeIndex) committee,
    computeEpochAtSlot preset slot = getCurrentEpoch state → slot < state.slot →
    state.slot.toNat ≤ slot.toNat + gap →
    index < getCommitteeCountPerSlot config state (getCurrentEpoch state) →
    getBeaconCommittee config state slot index = .ok committee →
      honestSigners honest committee ≠ [] →
    ∀ root, IsVoteRoot config payloadVote state slot index root →
      Signatures.Apart ((honestSigners honest committee).map key) (bytesOfVector root)
  /-- From Electra until PQ, the honest signatures of the vote of a slot of the gap do not cancel.

  This is an assumption. -/
  slotKeys : fork < .pq → .pectra ≤ fork → ∀ (slot : Slot) committees,
    computeEpochAtSlot preset slot = getCurrentEpoch state → slot < state.slot →
    state.slot.toNat ≤ slot.toNat + gap →
    (List.range (getCommitteeCountPerSlot config state (getCurrentEpoch state)).toNat).mapM
      (fun position => getBeaconCommittee config state slot position.toUInt64) = .ok committees →
    committees.flatMap (honestSigners honest) ≠ [] →
    ∀ root, IsVoteRoot config payloadVote state slot 0 root →
      Signatures.Apart ((committees.flatMap (honestSigners honest)).map key) (bytesOfVector root)
  /-- Any list of attestations that fits in a block completes to an honest block of the proposer.

  Completion assumes facts about the execution layer and the deposit data.

  From PQ the block carries the given STARK proof, which need not verify.

  From Gloas it also assumes the withdrawals, and the sizes of the body and of the state after.

  A lemma gives the withdrawals from conditions on the state; some of them are assumptions.

  Before Gloas, its execution part passes on the state after its header.

  Its deposits have proofs, and the registry and the pending deposits have room for them.

  Before Electra, the budget after the rewards of a full block has room for their amounts.

  From Gloas it also meets these conditions.

  - Every count of its body fits in 256 bits, since the body is a progressive container.
  - The withdrawals pass after its parent payload and its header; only a full parent can fail them.
  - Every count of the state after it fits in 256 bits, an assumption, so that it has a root.

  At Heze a specified full parent fixes the requests of every completion.

  From PQ the proposer may carry the requests of any full parent.

  That payload must pass, with requests or not, and the budget raised by its deposits has room. -/
  complete : ∀ attestations : List (Attestation preset fork),
    attestations.length ≤ (parameters preset fork).MAX_ATTESTATIONS.toNat →
    ∀ proof : Since .pq fork (AttestationProof preset),
    ∃ (engine : ExecutionEngine preset fork) (block : BeaconBlock preset fork),
      HonestProposal config state (key proposer) (vrfSeed proposer) block parent ∧
      (∀ gloas : .glamsterdam ≤ fork, (if parent.isSome then .hegota else .pq) ≤ fork →
        (∃ parented, processParentExecutionPayload config checks state gloas block.body =
          .ok parented) ∧
        (∀ payment ∈ (state.builderPendingPayments gloas).elements.toList,
          payment.weight.toNat + (budget + blockDepositAmount block.body) < 2 ^ 64) ∧
        budget + blockDepositAmount block.body + (parameters preset fork).MAX_ATTESTATIONS.toNat *
            (state.validators.data.size * (64 * preset.baseRewardCeiling) / 448) +
          state.validators.data.size * (64 * preset.baseRewardCeiling) < 2 ^ 64) ∧
      block.body.attestations.data.toList = attestations ∧
      (∀ pq : .pq ≤ fork, block.body.proof pq = proof pq) ∧
      (fork < .glamsterdam → ∀ headed, processBlockHeader state block = .ok headed →
        ∀ bellatrix : .bellatrix ≤ fork, ∃ executed,
          processBlockExecution config checks engine headed block.body bellatrix = .ok executed) ∧
      (∀ (before : fork < .hegota) (position : Nat)
        (inside : position < (block.body.deposits before).data.size), ∃ leaf,
          hashTreeRoot (block.body.deposits before).data[position].data = .ok leaf ∧
          isValidMerkleBranch leaf (block.body.deposits before).data[position].proof.toList
            (DEPOSIT_CONTRACT_TREE_DEPTH.toNat + 1)
            ((state.eth1DepositIndex before).toNat + position)
            (state.eth1Data before).depositRoot = true) ∧
      (∀ before : fork < .hegota, state.validators.data.size +
        (block.body.deposits before).data.size ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat) ∧
      (∀ (electra : .pectra ≤ fork) (before : fork < .hegota),
        (state.pendingDeposits electra).data.size + (block.body.deposits before).data.size ≤
          preset.PENDING_DEPOSITS_LIMIT.toNat) ∧
      (fork < .pectra → ∀ before : fork < .hegota,
        budget + (parameters preset fork).MAX_ATTESTATIONS.toNat *
          (state.validators.data.size * (64 * preset.baseRewardCeiling) / 448) +
        ((block.body.deposits before).data.toList.map (·.data.amount.toNat)).sum < 2 ^ 64) ∧
      (.glamsterdam ≤ fork → Sized block.body) ∧
      (∀ (gloas : .glamsterdam ≤ fork) (parented headed : BeaconState preset fork),
        processParentExecutionPayload config checks state gloas block.body = .ok parented →
        processBlockHeader parented block = .ok headed → ∃ withdrawn,
          processWithdrawals headed (Nat.le_trans (by decide) gloas)
            (fun before => absurd gloas (Nat.not_le_of_lt before)) = .ok withdrawn) ∧
      (.glamsterdam ≤ fork → ∀ after, processBlock config checks engine state block = .ok after →
        Sized after)

/-! ## The slots of the gap -/

/-- The slots of the current epoch before the slot of a state, by at most a gap, form a list.

The list has at most the gap as length. -/
private theorem exists_window (state : BeaconState preset fork) (gap : Nat)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) :
    ∃ window : List Slot, (∀ slot, slot ∈ window ↔
      computeEpochAtSlot preset slot = getCurrentEpoch state ∧ slot < state.slot ∧
        state.slot.toNat ≤ slot.toNat + gap) ∧ window.length ≤ gap := by
  set S := state.slot.toNat with hS
  set P := preset.SLOTS_PER_EPOCH.toNat with hP
  set low := max (S / P * P) (S - gap) with hlow
  refine ⟨(List.range' low (S - low)).map Nat.toUInt64, fun slot => ?_, by simp; omega⟩
  have small : S < 2 ^ 64 := UInt64.toNat_lt _
  have epochIff : computeEpochAtSlot preset slot = getCurrentEpoch state ↔
      slot.toNat / P = S / P := by
    rw [getCurrentEpoch, computeEpochAtSlot, computeEpochAtSlot, ← UInt64.toNat_inj,
      UInt64.toNat_div, UInt64.toNat_div]
  rw [epochIff, UInt64.lt_iff_toNat_lt, List.mem_map]
  constructor
  · rintro ⟨a, member, rfl⟩
    rw [List.mem_range'_1] at member
    have aSmall : a < 2 ^ 64 := by omega
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' aSmall]
    refine ⟨Nat.le_antisymm (Nat.div_le_div_right (by omega)) ?_, by omega, by omega⟩
    exact (Nat.le_div_iff_mul_le positive).mpr (by omega)
  · rintro ⟨same, before, within⟩
    refine ⟨slot.toNat, List.mem_range'_1.mpr ⟨?_, by omega⟩, by simp⟩
    have := Nat.div_mul_le_self slot.toNat P
    rw [same] at this
    omega

/-! ## The committees of a slot -/

/-- The committees of a slot all have values, when one of them has a member. -/
theorem committees_exists_ok {state : BeaconState preset fork} {slot : Slot}
    {index : CommitteeIndex} {members : Array ValidatorIndex} {member : ValidatorIndex}
    -- The committee at `index` of the slot is `members`.
    (committeeOk : getBeaconCommittee config state slot index = .ok members)
    -- The committee has the member `member`.
    (seated : member ∈ members)
    -- An epoch has a slot at least.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The active count times the committee count of the epoch of the slot fits in 64 bits.
    (room : (getActiveValidatorIndices state (computeEpochAtSlot preset slot)).length *
      ((getCommitteeCountPerSlot config state (computeEpochAtSlot preset slot)).toNat *
        preset.SLOTS_PER_EPOCH.toNat) < 2 ^ 64) :
    -- The committee of each position below the count of committees per slot has a value.
    ∃ committees, (List.range
        (getCommitteeCountPerSlot config state (computeEpochAtSlot preset slot)).toNat).mapM
      (fun position => getBeaconCommittee config state slot position.toUInt64) =
        .ok committees := by
  obtain ⟨active, shuffled, shuffleOk⟩ :=
    attesterShuffle_ok_of_getBeaconCommittee committeeOk (Array.size_pos_of_mem seated)
  obtain ⟨seed, -, activeEq⟩ := attesterShuffle_ok shuffleOk
  -- The member is active, so the count of committees alone fits in 64 bits.
  have nonempty : 0 < (getActiveValidatorIndices state (computeEpochAtSlot preset slot)).length :=
    List.length_pos_of_mem (mem_getActiveValidatorIndices_of_getBeaconCommittee committeeOk seated)
  have countFits : (getCommitteeCountPerSlot config state (computeEpochAtSlot preset slot)).toNat *
      preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ nonempty) room
  refine mapM_exists_ok fun position listed => ?_
  have below := Uint64.toUInt64_lt_of_lt (List.mem_range.mp listed)
  rw [getBeaconCommittee_eq_of_attesterShuffle shuffleOk]
  exact beaconCommitteeOf_ok_of_lt positive countFits
    (by simpa only [activeEq, List.size_toArray] using room) below
    (inBounds_of_attesterShuffle shuffleOk)

/-! ## The signed block -/

/-- Every proposal meets the common conditions on an honest block. -/
private theorem HonestProposal.base {state : BeaconState preset fork}
    {key : Signatures.SecretKey} {vrfSeed : Bytes32} {block : BeaconBlock preset fork}
    {parent : Option (ExecutionRequests preset fork)}
    (proposal : HonestProposal config state key vrfSeed block parent) :
    HonestBlockWithRequests config state key vrfSeed block := by
  cases parent with
  | none => exact HonestBlock.toHonestBlockWithRequests proposal
  | some _ => exact proposal.1

/-- An honest proposal that passes its steps signs the same body and gathers the same votes. -/
private theorem exists_signed_of_processBlock [LawfulSszProjection (BeaconState preset fork)]
    {checks : SignatureChecks} (blsChecked : fork < .pq → checks.verify = Signatures.verify)
    {gap : Nat} {state after : BeaconState preset fork} {honest : Finset ValidatorIndex}
    {payloadVote : Slot → UInt64}
    {key : ValidatorIndex → Signatures.SecretKey} {vrfSeed : ValidatorIndex → Bytes32}
    {block : BeaconBlock preset fork} {parent : Option (ExecutionRequests preset fork)}
    {engine : ExecutionEngine preset fork} (before : fork < .pq)
    -- The proposer of the block is honest.
    (honestProposer : block.proposerIndex ∈ honest)
    -- The block is one that an honest proposer builds with its secret key.
    (honestBlock :
      HonestProposal config state (key block.proposerIndex) (vrfSeed block.proposerIndex) block
        parent)
    -- The registry holds the proposer with the public key of its secret key.
    (owned : ∃ validator, getValidator state block.proposerIndex = .ok validator ∧
      validator.pubkey = Signatures.skToPk (key block.proposerIndex))
    -- No fork upgrade is due at the state.
    (notDue : upgradeDue config ⟨fork, state⟩ = false)
    -- The steps of the block, with BLS signatures checked, take the state to `after`.
    (processed : processBlock config checks engine state block = .ok after)
    -- From Gloas, every count of `after` fits the 256-bit word mixed into its root.
    (sized : .glamsterdam ≤ fork → Sized after)
    -- Each vote that the block carries is an honest vote.
    (votes : ∀ vote ∈ blockVotes config state block,
      HonestVote config honest payloadVote state vote)
    -- The block gathers the votes of the gap.
    (gathers : GathersVotes config honest gap state after) :
    -- A signed block applies with its signature and state-root checks, to a state `after`.
    ∃ (after : BeaconState preset fork) (engine : ExecutionEngine preset fork)
      (signed : SignedBeaconBlock preset fork) (due : upgradeDue config ⟨fork, state⟩ = false)
      (ok : applySignedBlock config checks engine state signed true = .ok after),
      -- The signed step is honest for the same choice of parent.
      (Step.block engine signed due ok).Honest config honest payloadVote key vrfSeed signing
        parent ∧
        -- The step gathers the votes of the gap.
        GathersVotes config honest gap state after := by
  obtain ⟨root, signature, -, -, applied⟩ :=
    applySignedBlock_of_processBlock blsChecked before honestBlock.base.slot owned processed sized
  -- The block steps read no state root, so the signed block is honest too.
  have same : HonestBlockWithRequests config state (key block.proposerIndex)
      (vrfSeed block.proposerIndex) { block with stateRoot := root } := by
    cases honestBlock.base
    constructor <;> assumption
  have signedHonest : HonestProposal config state (key block.proposerIndex)
      (vrfSeed block.proposerIndex) { block with stateRoot := root } parent := by
    cases parent with
    | none =>
      change HonestBlock .. at honestBlock
      exact ⟨same, honestBlock.eth1, honestBlock.deposits, honestBlock.requests,
        honestBlock.noParentRequestsBeforePq⟩
    | some _ => exact ⟨same, honestBlock.2⟩
  exact ⟨after, engine, _, notDue, applied,
    ⟨honestProposer, signedHonest, votes, HonestXmssBlock.of_lt_pq before⟩, gathers⟩

/-- From Altair, an honest proposer gathers the votes of the gap before its slot. -/
theorem exists_honestBlock_gathersVotes [LawfulSszType (BeaconBlockBody preset fork)]
    -- The sync committee is not empty.
    [LawfulSszProjection (BeaconState preset fork)] [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
    (valid : config.CommitteeCountsValid preset)
    {checks : SignatureChecks}
    (blsChecked : fork < .pq → checks.verify = Signatures.verify ∧
      checks.fastAggregateVerify = Signatures.fastAggregateVerify)
    {budget scoreBound gap : Nat}
    -- The fork is Altair or later.
    (altair : .altair ≤ fork) (beforePq : fork < .pq)
    -- The ring of mixes spans more than the seed lookahead plus two epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The voting period on the deposit contract, in slots, fits in 64 bits.
    (periodFits :
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- An epoch has two slots at least, and the buffer of roots reaches the previous epoch.
    (roots : preset.RootsReachPreviousEpoch)
    -- From Gloas, the buffer of roots holds two epochs.
    (gloasRoots : .glamsterdam ≤ fork →
      2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The balance increment is nonzero.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The increment times the base reward factor fits in 64 bits.
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- The increment is at most the largest effective balance.
    (incrementLe : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ preset.largestEffectiveBalance)
    -- The least inclusion delay is at most one slot.
    (inclusion : preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat ≤ 1)
    -- The largest number of committees per slot is positive.
    (committeesPositive : 0 < preset.MAX_COMMITTEES_PER_SLOT)
    {state : BeaconState preset fork} {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64}
    {key : ValidatorIndex → Signatures.SecretKey} {vrfSeed : ValidatorIndex → Bytes32}
    {proposer : ValidatorIndex}
    -- The proposer of the slot of the state is `proposer`.
    (proposed : getBeaconProposerIndex state = .ok proposer)
    -- That proposer is honest.
    (honestProposer : proposer ∈ honest)
    -- The slot of the state is after the slot of the latest block header.
    (fresh : state.latestBlockHeader.slot < state.slot)
    -- No fork upgrade is due at the state.
    (notDue : upgradeDue config ⟨fork, state⟩ = false)
    -- At Heze the caller may fix the requests of a full parent.
    {parent : Option (ExecutionRequests preset fork)}
    -- The state meets the conditions of a proposal with that choice.
    (conditions :
      ProposalConditions config checks honest payloadVote key vrfSeed budget scoreBound gap state
        proposer parent) :
    -- A signed block applies with its signature and state-root checks, to a state `after`.
    ∃ (after : BeaconState preset fork) (engine : ExecutionEngine preset fork)
      (signed : SignedBeaconBlock preset fork) (due : upgradeDue config ⟨fork, state⟩ = false)
      (ok : applySignedBlock config checks engine state signed true = .ok after),
      -- The signed step is honest for the same choice of parent.
      (Step.block engine signed due ok).Honest config honest payloadVote key vrfSeed signing
        parent ∧
        -- The step gathers the votes of the gap.
        GathersVotes config honest gap state after := by
  classical
  have notPq : ¬Fork.pq ≤ fork := Nat.not_le_of_lt beforePq
  -- Before PQ no leanXMSS key signs, so the honest attestations read none.
  let prover : XMSSProver := .zero
  let xmssKey : ValidatorIndex → Since .pq fork Bytes32 := fun _ pq => absurd pq notPq
  let xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64 := fun _ _ pq => absurd pq notPq
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by
    have := roots.twoSlots
    omega
  have reach := roots.reach
  have epochNat : (getCurrentEpoch state).toNat =
      state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
    rw [getCurrentEpoch, computeEpochAtSlot, UInt64.toNat_div]
  obtain ⟨window, windowMem, windowLength⟩ := exists_window state gap positive
  -- A slot of the gap is in the epoch of the state and before it, so within one epoch of it.
  have withinEpoch : ∀ slot ∈ window,
      state.slot.toNat < slot.toNat + preset.SLOTS_PER_EPOCH.toNat := by
    intro slot member
    obtain ⟨sameEpoch, -, -⟩ := (windowMem slot).mp member
    have slotEpochNat := congrArg UInt64.toNat sameEpoch
    simp only [getCurrentEpoch, computeEpochAtSlot, UInt64.toNat_div] at slotEpochNat
    have low := Nat.div_mul_le_self slot.toNat preset.SLOTS_PER_EPOCH.toNat
    have high := Nat.lt_mul_div_succ state.slot.toNat positive
    rw [slotEpochNat] at low
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm] at high
    omega
  -- A read of a root that has a value gives that value.
  obtain ⟨rootOf, rootOfOk⟩ : ∃ rootOf : Except AccessorError Root → Root,
      ∀ result root, result = .ok root → rootOf result = root :=
    ⟨fun result => match result with
      | .ok root => root
      | .error _ => default, fun _ _ read => by subst read; rfl⟩
  -- The head of each slot of the gap has a root.
  have headOk : ∀ slot ∈ window,
      getBlockRootAtSlot state slot = .ok (rootOf (getBlockRootAtSlot state slot)) := by
    intro slot member
    obtain ⟨-, before, -⟩ := (windowMem slot).mp member
    have before' := UInt64.lt_iff_toNat_lt.mp before
    have within := withinEpoch slot member
    obtain ⟨root, read⟩ := getBlockRootAtSlot_exists (state := state) (slot := slot) before'
      (by have := conditions.slotRoom; omega) (by omega) (by omega)
    rw [read, rootOfOk _ _ rfl]
  -- The first slot of the current epoch has a root, once the gap holds a slot.
  have targetOk : ∀ slot ∈ window, getBlockRoot state (getCurrentEpoch state) =
      .ok (rootOf (getBlockRoot state (getCurrentEpoch state))) := by
    intro slot member
    obtain ⟨sameEpoch, before, -⟩ := (windowMem slot).mp member
    have before' := UInt64.lt_iff_toNat_lt.mp before
    have slotEpochNat := congrArg UInt64.toNat sameEpoch
    simp only [getCurrentEpoch, computeEpochAtSlot, UInt64.toNat_div] at slotEpochNat
    have low := Nat.div_mul_le_self slot.toNat preset.SLOTS_PER_EPOCH.toNat
    have high := Nat.lt_mul_div_succ state.slot.toNat positive
    have startLe := Nat.div_mul_le_self state.slot.toNat preset.SLOTS_PER_EPOCH.toNat
    rw [slotEpochNat] at low
    obtain ⟨root, read⟩ := getBlockRoot_exists (state := state) (epoch := getCurrentEpoch state)
      (by rw [epochNat]; omega) (by rw [epochNat]; have := conditions.slotRoom; omega)
      (by rw [epochNat]; rw [Nat.mul_add, Nat.mul_one] at high; rw [Nat.mul_comm]; omega)
    rw [read, rootOfOk _ _ rfl]
  -- The data of the votes of the gap, at a slot and for a committee.
  --
  -- Each vote heads the latest block at its slot or before.
  --
  -- It targets the latest block at the first slot of the epoch or before.
  --
  -- Its source is the current justified checkpoint.
  obtain ⟨voteData, voteDataEq⟩ : ∃ voteData : Slot → CommitteeIndex → AttestationData,
      ∀ slot committeeIndex, voteData slot committeeIndex =
        { slot, index := if .glamsterdam ≤ fork then payloadVote slot
            else if .pectra ≤ fork then 0 else committeeIndex,
          beaconBlockRoot := rootOf (getBlockRootAtSlot state slot),
          source := state.currentJustifiedCheckpoint,
          target :=
            ⟨getCurrentEpoch state, rootOf (getBlockRoot state (getCurrentEpoch state))⟩ } :=
    ⟨_, fun _ _ => rfl⟩
  -- The signing root of the vote of a slot of the gap is that of an honest vote.
  --
  -- From Electra the index of a vote is zero, so any committee index names it.
  have voteRoot : ∀ slot ∈ window, ∀ (committeeIndex index : CommitteeIndex) domain root,
      (¬.pectra ≤ fork → committeeIndex = index) →
      getDomain config state DOMAIN_BEACON_ATTESTER
        (some (voteData slot committeeIndex).target.epoch) = .ok domain →
      computeSigningRoot (voteData slot committeeIndex) domain = .ok root →
      IsVoteRoot config payloadVote state slot index root := by
    intro slot member committeeIndex index domain root named domained rooted
    refine ⟨voteData slot committeeIndex, domain, ?_, ?_, ?_, ?_, ?_, ?_, domained, rooted⟩
    all_goals rw [voteDataEq]
    · by_cases electra : .pectra ≤ fork
      · simp only [electra, ↓reduceIte]
      · simp only [electra, ↓reduceIte, named electra]
    · exact headOk slot member
    · exact targetOk slot member
  -- The vote of a slot has a signing root.
  have rootOfVote : ∀ (slot : Slot) (committeeIndex : CommitteeIndex), ∃ domain root,
      getDomain config state DOMAIN_BEACON_ATTESTER
        (some (voteData slot committeeIndex).target.epoch) = .ok domain ∧
      computeSigningRoot (voteData slot committeeIndex) domain = .ok root := by
    intro slot committeeIndex
    obtain ⟨domain, domained⟩ := getDomain_total config state DOMAIN_BEACON_ATTESTER
      (some (voteData slot committeeIndex).target.epoch)
    obtain ⟨root, rooted⟩ := computeSigningRoot_total (voteData slot committeeIndex)
      (AlwaysSized.sized _) domain
    exact ⟨domain, root, domained, rooted⟩
  -- An honest member of a committee of a slot of the gap casts an honest vote with that data.
  have honestVote : ∀ slot ∈ window, ∀ (committeeIndex : CommitteeIndex) members index,
      committeeIndex < getCommitteeCountPerSlot config state (getCurrentEpoch state) →
      getBeaconCommittee config state slot committeeIndex = .ok members → index ∈ members →
      index ∈ honest → ∀ position, (¬.pectra ≤ fork → position = committeeIndex) →
        HonestVote config honest payloadVote state (index, voteData slot position) := by
    intro slot member committeeIndex members index below committeeOk seated honestIndex position
      named
    obtain ⟨sameEpoch, -, -⟩ := (windowMem slot).mp member
    refine ⟨honestIndex, ?_, ?_, ?_, ?_, ?_, ⟨committeeIndex, members, below, ?_, seated, ?_⟩⟩
    · rw [voteDataEq]
      exact sameEpoch
    · rw [voteDataEq]
      exact headOk slot member
    · rw [voteDataEq]
    · rw [voteDataEq]
    · rw [voteDataEq]
      exact targetOk slot member
    · rw [voteDataEq]
      exact committeeOk
    · rw [voteDataEq]
      by_cases electra : .pectra ≤ fork
      · simp only [electra, ↓reduceIte]
      · simp only [electra, ↓reduceIte, named electra]
  have proposerEq : ∀ block : BeaconBlock preset fork,
      HonestProposal config state (key proposer) (vrfSeed proposer) block parent →
        block.proposerIndex = proposer :=
    fun block honestBlock => Except.ok.inj (honestBlock.base.proposer.symm.trans proposed)
  have registered : ∀ index ∈ insert proposer honest, ∃ validator,
      getValidator state index = .ok validator ∧
        validator.pubkey = Signatures.skToPk (key index) := by
    rw [Finset.insert_eq_of_mem honestProposer]
    intro index member
    obtain ⟨validator, found, owned⟩ := conditions.registered index member
    exact ⟨validator, found, owned beforePq⟩
  by_cases electra : .pectra ≤ fork
  · -- From Electra the block carries one honest aggregate per slot with an honest member.
    obtain ⟨datas, datasMem, datasLength⟩ : ∃ datas : List AttestationData,
        (∀ data, data ∈ datas ↔ ∃ slot ∈ window, (∃ committeeIndex : CommitteeIndex,
          ∃ members, ∃ index,
            committeeIndex < getCommitteeCountPerSlot config state (getCurrentEpoch state) ∧
            getBeaconCommittee config state slot committeeIndex = .ok members ∧ index ∈ members ∧
            index ∈ honest) ∧ data = voteData slot 0) ∧ datas.length ≤ gap := by
      refine ⟨(window.filter fun slot => decide (∃ committeeIndex : CommitteeIndex,
          ∃ members, ∃ index,
            committeeIndex < getCommitteeCountPerSlot config state (getCurrentEpoch state) ∧
            getBeaconCommittee config state slot committeeIndex = .ok members ∧ index ∈ members ∧
            index ∈ honest)).map (voteData · 0), fun data => ?_, ?_⟩
      · simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro ⟨slot, ⟨member, seated⟩, rfl⟩
          exact ⟨slot, member, seated, rfl⟩
        · rintro ⟨slot, member, seated, rfl⟩
          exact ⟨slot, ⟨member, seated⟩, rfl⟩
      · rw [List.length_map]
        exact (List.length_filter_le _ _).trans windowLength
    -- The committees of a slot of the gap with an honest member have values.
    have committeesOk : ∀ slot ∈ window, ∀ (committeeIndex : CommitteeIndex) members index,
        getBeaconCommittee config state slot committeeIndex = .ok members → index ∈ members →
        ∃ committees, (List.range
            (getCommitteeCountPerSlot config state (getCurrentEpoch state)).toNat).mapM
          (fun position => getBeaconCommittee config state slot position.toUInt64) =
            .ok committees := by
      intro slot member committeeIndex members index committeeOk seated
      have sameEpoch := ((windowMem slot).mp member).1
      have room := conditions.shuffleRoom
      rw [← sameEpoch] at room ⊢
      exact committees_exists_ok committeeOk seated positive room
    -- Before PQ the largest number of committees is that of the preset, which is positive.
    have most : maxCommitteesPerSlot preset fork = preset.MAX_COMMITTEES_PER_SLOT := by
      simp only [maxCommitteesPerSlot, notPq, ↓reduceIte]
    -- The count of committees of a slot is at most the largest number, which is positive.
    have countBelow : (getCommitteeCountPerSlot config state (getCurrentEpoch state)).toNat ≤
        (maxCommitteesPerSlot preset fork).toNat :=
      toNat_getCommitteeCountPerSlot_le valid state _ (most ▸ committeesPositive)
    -- The committees of a slot of the gap have at most the attesters of an aggregate.
    have boundedSlot : ∀ slot ∈ window, ∀ committees, (List.range
        (getCommitteeCountPerSlot config state (getCurrentEpoch state)).toNat).mapM
          (fun position => getBeaconCommittee config state slot position.toUInt64) =
            .ok committees →
        (committees.map (·.size)).sum ≤ maxAttesters preset fork := by
      intro slot member committees listedOk
      have sameEpoch := ((windowMem slot).mp member).1
      -- Each committee of the slot has at most the largest size, and there are few enough.
      have total := Base.sum_map_le (xs := committees) (f := Array.size)
          (high := preset.MAX_VALIDATORS_PER_COMMITTEE.toNat) fun committee committeeListed => by
        obtain ⟨position, positionListed, read⟩ := mapM_ok_mem listedOk committee committeeListed
        exact conditions.committeeSizes slot _ committee sameEpoch
          (Uint64.toUInt64_lt_of_lt (List.mem_range.mp positionListed)) read
      rw [mapM_ok_length listedOk, List.length_range] at total
      simp only [maxAttesters, electra, ↓reduceIte]
      exact total.trans (Nat.mul_comm _ _ ▸ Nat.mul_le_mul_left _ countBelow)
    -- Each slot of the gap with an honest member has an honest aggregate.
    obtain ⟨attestations, attestationsOk⟩ := mapM_exists_ok
        (f := honestSlotAggregate electra config state honest key prover xmssKey xmssLeaf)
        (xs := datas)
        fun data listed => by
      obtain ⟨slot, member, ⟨committeeIndex, members, index, below, committeeOk, seated,
        honestIndex⟩, rfl⟩ := (datasMem data).mp listed
      have sameEpoch := ((windowMem slot).mp member).1
      obtain ⟨committees, listedOk⟩ :=
        committeesOk slot member committeeIndex members index committeeOk seated
      obtain ⟨-, before, within⟩ := (windowMem slot).mp member
      have someSigner : committees.flatMap (honestSigners honest) ≠ [] :=
        List.ne_nil_of_mem (List.mem_flatMap.mpr ⟨members,
          mem_of_mapM_getBeaconCommittee listedOk (UInt64.lt_iff_toNat_lt.mp below)
            committeeOk, mem_honestSigners.mpr ⟨seated, honestIndex⟩⟩)
      refine honestSlotAggregate_exists_ok valid electra
        beforePq (most ▸ committeesPositive)
        (committees := committees)
        (by rw [voteDataEq]; dsimp only; rw [sameEpoch]; exact listedOk) ?_
        ⟨members, mem_of_mapM_getBeaconCommittee listedOk (UInt64.lt_iff_toNat_lt.mp below)
          committeeOk, List.ne_nil_of_mem (mem_honestSigners.mpr ⟨seated, honestIndex⟩)⟩
        (fun committee committeeListed signer domain root domained rooted => ?_)
        (fun domain root domained rooted =>
          conditions.slotKeys beforePq electra slot committees sameEpoch before within listedOk
            someSigner root (voteRoot slot member 0 0 domain root (fun _ => rfl) domained rooted))
      swap
      · -- Each committee of the slot is read at a position below the count.
        obtain ⟨position, positionListed, read⟩ := mapM_ok_mem listedOk committee committeeListed
        exact conditions.committeeKeys beforePq slot position.toUInt64 committee sameEpoch
          before within (Uint64.toUInt64_lt_of_lt (List.mem_range.mp positionListed)) read signer
          root
          (voteRoot slot member 0 _ domain root (fun later => absurd electra later) domained
            rooted)
      exact boundedSlot slot member committees listedOk
    have made := List.mapM_eq_ok_iff_forall₂.mp attestationsOk
    have attestationsLength : attestations.length = datas.length := mapM_ok_length attestationsOk
    have lengthFits : datas.length ≤ (parameters preset fork).MAX_ATTESTATIONS.toNat := by
      have capacity := conditions.capacity
      rw [ite_eq_left electra, Nat.mul_one] at capacity
      exact datasLength.trans capacity
    obtain ⟨engine, block, honestBlock, requested, carried, -, executes, proven,
      registryRoom, pendingRoom, -, bodySized, withdraws, afterSized⟩ :=
        conditions.complete attestations
        (by rw [attestationsLength]; exact lengthFits) (Since.absent beforePq)
    have proposerIs := proposerEq block honestBlock
    have honestBlock' : HonestProposal config state (key block.proposerIndex)
        (vrfSeed block.proposerIndex) block parent := by
      rw [proposerIs]
      exact honestBlock
    have scaledLe := Nat.mul_le_mul_right
      (state.validators.data.size * (64 * preset.baseRewardCeiling) / 448) lengthFits
    have recent : ∀ data ∈ datas, data.target.epoch = getPreviousEpoch state ∨
      data.target.epoch = getCurrentEpoch state := by
      intro data listed
      obtain ⟨slot, -, -, rfl⟩ := (datasMem data).mp listed
      rw [voteDataEq]
      exact .inr rfl
    have slotEpoch : ∀ data ∈ datas, data.target.epoch = computeEpochAtSlot preset data.slot := by
      intro data listed
      obtain ⟨slot, member, -, rfl⟩ := (datasMem data).mp listed
      rw [voteDataEq]
      exact ((windowMem slot).mp member).1.symm
    have past : ∀ data ∈ datas, data.slot.toNat < state.slot.toNat := by
      intro data listed
      obtain ⟨slot, member, -, rfl⟩ := (datasMem data).mp listed
      rw [voteDataEq]
      exact UInt64.lt_iff_toNat_lt.mp ((windowMem slot).mp member).2.1
    have early : ∀ data ∈ datas, fork < .pq →
      data.slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat ≤ state.slot.toNat := by
      intro data listed _
      obtain ⟨slot, member, -, rfl⟩ := (datasMem data).mp listed
      rw [voteDataEq]
      have := UInt64.lt_iff_toNat_lt.mp ((windowMem slot).mp member).2.1
      dsimp only
      omega
    have indexed : ∀ data ∈ datas, if .glamsterdam ≤ fork then
        -- From Gloas the index is below 2.
        data.index < 2 ∧
          -- From Gloas a vote at its own slot has index 0.
          (isAttestationSameSlot state data = .ok true → data.index = 0)
        -- Before Gloas the index is 0.
      else data.index = 0 := by
      intro data listed
      -- From Gloas the index of each aggregate is the payload vote of its slot.
      obtain ⟨slot, member, -, rfl⟩ := (datasMem data).mp listed
      obtain ⟨sameEpoch, before, within⟩ := (windowMem slot).mp member
      rw [voteDataEq]
      split
      · rename_i gloas
        obtain ⟨small, sameSlot⟩ :=
          conditions.payloadVotes gloas slot sameEpoch before within
        exact ⟨small, sameSlot _ rfl (headOk slot member)⟩
      · simp
    have shuffleRoom : ∀ data ∈ datas, (getActiveValidatorIndices state data.target.epoch).length *
      ((getCommitteeCountPerSlot config state data.target.epoch).toNat *
        preset.SLOTS_PER_EPOCH.toNat) < 2 ^ 64 := by
      intro data listed
      obtain ⟨slot, -, -, rfl⟩ := (datasMem data).mp listed
      rw [voteDataEq]
      exact conditions.shuffleRoom
    have source : ∀ data ∈ datas, data.source =
      if data.target.epoch = getCurrentEpoch state then state.currentJustifiedCheckpoint
      else state.previousJustifiedCheckpoint := by
      intro data listed
      obtain ⟨slot, -, -, rfl⟩ := (datasMem data).mp listed
      rw [voteDataEq]
      simp
    have sum : ∀ data ∈ datas, ∀ committees, (List.range
        (getCommitteeCountPerSlot config state data.target.epoch).toNat).mapM
      (fun position => getBeaconCommittee config state data.slot position.toUInt64) =
        .ok committees → fork < .pq →
        (((committees.flatMap (honestSigners honest)).map key).map (·.val)).sum ≠ 0 := by
      intro data listed committees listedOk _
      obtain ⟨slot, member, ⟨committeeIndex, members, index, below, committeeOk, seated,
        honestIndex⟩, rfl⟩ := (datasMem data).mp listed
      rw [voteDataEq] at listedOk
      obtain ⟨sameEpoch, before, within⟩ := (windowMem slot).mp member
      have someSigner : committees.flatMap (honestSigners honest) ≠ [] :=
        List.ne_nil_of_mem (List.mem_flatMap.mpr ⟨members,
          mem_of_mapM_getBeaconCommittee listedOk (UInt64.lt_iff_toNat_lt.mp below)
            committeeOk, mem_honestSigners.mpr ⟨seated, honestIndex⟩⟩)
      -- Signatures that do not cancel come from keys that do not sum to zero.
      obtain ⟨domain, root, domained, rooted⟩ := rootOfVote slot 0
      exact Signatures.sum_ne_zero_of_apart (by simpa using someSigner)
        (conditions.slotKeys beforePq electra slot committees sameEpoch before within listedOk
          someSigner root (voteRoot slot member 0 0 domain root (fun _ => rfl) domained rooted))
    -- Each completion carries these aggregates in the order in which the proposer made them.
    have built := carried.symm ▸ made
    -- Both parent choices give the flags on the committees of the proposal state.
    have accepted :
      ∃ after, processBlock config checks engine state block = .ok after ∧
        ∀ data ∈ datas, getBlockRoot state data.target.epoch = .ok data.target.root →
          ∀ committeeIndex committee,
            committeeIndex < getCommitteeCountPerSlot config state data.target.epoch →
            getBeaconCommittee config state data.slot committeeIndex = .ok committee →
              ∀ index ∈ committee, index ∈ honest → TargetFlagAt (recentParticipation after
                altair (data.target.epoch == getCurrentEpoch state)) index.toNat := by
      cases parent with
      | none =>
        exact processBlock_honestBlock_honestSlotAggregate
          (datas := datas) (sized := bodySized) (withdraws := withdraws)
          (noParentRequests := fun _ pq => absurd pq notPq) (gloasRoots := gloasRoots)
          (paymentRoom := fun gloas => conditions.paymentRoom gloas beforePq)
          (checks := checks) (blsChecked := blsChecked)
          (committed := fun pq => absurd pq notPq) (inTree := fun pq => absurd pq notPq)
          (earlyPq := fun _ _ pq => absurd pq notPq)
          (aggregator := .zero) (merger := .zero) (proofs := [])
          (keyPairs := fun pq => absurd pq notPq) (proves := fun pq => absurd pq notPq)
          (merges := fun pq => absurd pq notPq) (aggregated := fun pq => absurd pq notPq)
          (merged := fun pq => absurd pq notPq)
          electra apart honestBlock'
          (by
            rw [proposerIs]
            exact fun index member => (registered index member).imp fun _ found =>
              ⟨found.1, fun _ => found.2⟩)
          (by rw [proposerIs]; exact conditions.unslashed) fresh conditions.votesRoom periodFits
          proven registryRoom (fun before => pendingRoom electra before) conditions.scores executes
          conditions.syncKeys roots conditions.slotRoom increment scaled incrementLe
          conditions.holds conditions.participation (by have := conditions.room beforePq; omega)
          recent slotEpoch past early indexed shuffleRoom source sum built
      | some requests =>
        -- The parent step can change exits and raise the budget by the deposits it processes.
        obtain ⟨choice, heze, -⟩ := honestBlock'
        have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) heze.1
        obtain ⟨⟨parented, paid⟩, payments, room⟩ := requested gloas heze.1
        obtain ⟨churn, minimum, caps⟩ := conditions.requestsRoom
        exact processBlock_honestBlock_honestSlotAggregate_of_heze (engine := engine)
          (datas := datas) heze apart choice (blsChecked beforePq)
          (by rw [proposerIs]; exact registered) (by rw [proposerIs]; exact conditions.unslashed)
          (conditions.syncKeys ⟨altair, beforePq⟩) fresh (bodySized gloas) paid
          (fun headed => withdraws gloas parented headed paid) roots (gloasRoots gloas)
          conditions.slotRoom increment scaled caps churn minimum incrementLe
          conditions.holds conditions.participation payments (by omega) recent slotEpoch past
          (fun data listed => early data listed beforePq)
          (fun data listed => by simpa only [gloas, ↓reduceIte] using indexed data listed)
          shuffleRoom source (fun data listed cs ok => sum data listed cs ok beforePq) built
    obtain ⟨after, processed, flagged⟩ := accepted
    refine exists_signed_of_processBlock (parent := parent)
      (fun before => (blsChecked before).1) beforePq
      (by rw [proposerIs]; exact honestProposer) honestBlock'
      (registered _ (by rw [proposerIs]; exact Finset.mem_insert_self _ _)) notDue processed
      (fun gloas => afterSized gloas after processed) ?_ ?_
    · -- Each vote of the block is that of an honest member of a committee of the gap.
      rintro ⟨index, data⟩ ⟨attestation, listed, sameData, indices, indicesOk, attesting⟩
      have listed' : attestation ∈ attestations := by
        rw [← carried]
        exact Array.mem_toList_iff.mpr listed
      obtain ⟨vote, voteListed, built⟩ := exists_mem_of_forall₂ made.flip listed'
      obtain ⟨slot, member, -, rfl⟩ := (datasMem vote).mp voteListed
      obtain ⟨dataEq, signers⟩ := honestSlotAggregate_signers electra built
      obtain ⟨honestIndex, committeeIndex, committee, below, committeeOk, seated⟩ :=
        signers indices indicesOk index attesting
      dsimp only at sameData
      rw [sameData, dataEq]
      rw [voteDataEq] at below committeeOk
      dsimp only at below committeeOk
      rw [((windowMem slot).mp member).1] at below
      exact honestVote slot member committeeIndex committee index below committeeOk seated
        honestIndex 0 (fun before => absurd electra before)
    · -- Each honest member of a committee of the gap has the flag.
      intro altair' slot sameEpoch before within committeeIndex members below committeeOk member
        seated honestMember
      have windowed := (windowMem slot).mpr ⟨sameEpoch, before, within⟩
      have listed := (datasMem (voteData slot 0)).mpr
        ⟨slot, windowed, ⟨committeeIndex, members, member, below, committeeOk, seated,
          honestMember⟩, rfl⟩
      have flag := flagged _ listed (by rw [voteDataEq]; exact targetOk slot windowed)
        committeeIndex members (by rw [voteDataEq]; exact below)
        (by rw [voteDataEq]; exact committeeOk) member seated honestMember
      rw [voteDataEq] at flag
      simpa [recentParticipation] using flag
  · -- Before Electra the block carries one honest attestation per committee with an honest member.
    --
    -- Gloas comes after Electra, so the conditions of Gloas say nothing here.
    have beforeGloas : ¬.glamsterdam ≤ fork := fun gloas => electra (Nat.le_trans (by decide) gloas)
    simp only [beforeGloas, ↓reduceIte] at voteDataEq
    obtain ⟨votes, votesMem, votesLength⟩ : ∃ votes : List (AttestationData × CommitteeIndex),
        (∀ vote, vote ∈ votes ↔ ∃ slot ∈ window, ∃ committeeIndex : CommitteeIndex, ∃ members,
          committeeIndex < getCommitteeCountPerSlot config state (getCurrentEpoch state) ∧
          getBeaconCommittee config state slot committeeIndex = .ok members ∧
          honestSigners honest members ≠ [] ∧
          vote = (voteData slot committeeIndex, committeeIndex)) ∧
        votes.length ≤ gap * (getCommitteeCountPerSlot config state
          (getCurrentEpoch state)).toNat := by
      refine ⟨window.flatMap fun slot => (((List.range
          (getCommitteeCountPerSlot config state
            (getCurrentEpoch state)).toNat).map Nat.toUInt64).filter
            fun committeeIndex => decide (∃ members,
              getBeaconCommittee config state slot committeeIndex = .ok members ∧
                honestSigners honest members ≠ [])).map
          fun committeeIndex => (voteData slot committeeIndex, committeeIndex),
        fun vote => ?_, ?_⟩
      · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
          decide_eq_true_eq]
        constructor
        · rintro ⟨slot, member, committeeIndex, ⟨⟨position, below, rfl⟩, members, committeeOk,
            someSigner⟩, rfl⟩
          exact ⟨slot, member, _, members, Uint64.toUInt64_lt_of_lt below, committeeOk, someSigner,
            rfl⟩
        · rintro ⟨slot, member, committeeIndex, members, below, committeeOk, someSigner, rfl⟩
          exact ⟨slot, member, committeeIndex, ⟨⟨committeeIndex.toNat,
            UInt64.lt_iff_toNat_lt.mp below, by simp⟩, members, committeeOk, someSigner⟩, rfl⟩
      · rw [List.length_flatMap]
        refine Nat.le_trans (Base.sum_map_le (xs := window)
          (high := (getCommitteeCountPerSlot config state (getCurrentEpoch state)).toNat)
          fun slot _ => ?_) (Nat.mul_le_mul_right _ windowLength)
        rw [List.length_map]
        exact (List.length_filter_le _ _).trans (by simp)
    have lengthFits : votes.length ≤ (parameters preset fork).MAX_ATTESTATIONS.toNat := by
      have capacity := conditions.capacity
      rw [ite_eq_right electra] at capacity
      exact votesLength.trans capacity
    -- Each vote has an honest attestation.
    obtain ⟨attestations, attestationsOk⟩ := mapM_exists_ok
        (f := fun vote : AttestationData × CommitteeIndex =>
          honestAttestation config state honest key prover xmssKey xmssLeaf vote.1 vote.2)
        (xs := votes)
        fun vote listed => by
      obtain ⟨slot, member, committeeIndex, members, below, committeeOk, someSigner, rfl⟩ :=
        (votesMem vote).mp listed
      obtain ⟨sameEpoch, before, within⟩ := (windowMem slot).mp member
      refine honestAttestation_exists_ok (committee := members)
        (fun _ => by rw [voteDataEq]; simp [electra]) (by rw [voteDataEq]; exact committeeOk)
        ?_ (fun electra' => absurd electra' electra) someSigner
        (fun _ domain root domained rooted =>
          conditions.committeeKeys beforePq slot committeeIndex members sameEpoch before within
            below committeeOk someSigner root
            (voteRoot slot member committeeIndex committeeIndex domain root (fun _ => rfl)
              domained rooted))
      simp only [maxAttesters, electra, ↓reduceIte]
      exact conditions.committeeSizes slot committeeIndex members sameEpoch below committeeOk
    have made := List.mapM_eq_ok_iff_forall₂.mp attestationsOk
    have attestationsLength : attestations.length = votes.length := mapM_ok_length attestationsOk
    obtain ⟨engine, block, honestBlock, -, carried, -, executes, proven,
      registryRoom, pendingRoom, depositRoom, -⟩ := conditions.complete attestations
        (by rw [attestationsLength]; exact lengthFits) (Since.absent beforePq)
    have proposerIs := proposerEq block honestBlock
    have empty : parent = none := by
      cases parent with
      | none => rfl
      | some _ => exact absurd (Nat.le_trans (by decide) honestBlock.2.1.1) electra
    subst parent
    have honestBlock' : HonestBlock config state (key block.proposerIndex)
        (vrfSeed block.proposerIndex) block := by
      rw [proposerIs]
      exact honestBlock
    have room := conditions.room beforePq
    have scaledLe := Nat.mul_le_mul_right
      (state.validators.data.size * (64 * preset.baseRewardCeiling) / 448) lengthFits
    obtain ⟨after, processed, flagged⟩ := processBlock_honestBlock (votes := votes)
      (noParentRequests := fun _ pq => absurd pq notPq)
      (sized := fun gloas => absurd gloas beforeGloas)
      (withdraws := fun gloas => absurd gloas beforeGloas)
      (gloasRoots := fun gloas => absurd gloas beforeGloas)
      (paymentRoom := fun gloas => absurd gloas beforeGloas)
      (checks := checks) (blsChecked := blsChecked)
      (committed := fun pq => absurd pq notPq) (inTree := fun pq => absurd pq notPq)
      (earlyPq := fun _ _ pq => absurd pq notPq)
      (aggregator := .zero) (merger := .zero) (proofs := [])
      (keyPairs := fun pq => absurd pq notPq) (proves := fun pq => absurd pq notPq)
      (merges := fun pq => absurd pq notPq) (aggregated := fun pq => absurd pq notPq)
      (merged := fun pq => absurd pq notPq)
      altair apart honestBlock'
      (by
        rw [proposerIs]
        exact fun index member => (registered index member).imp fun _ found =>
          ⟨found.1, fun _ => found.2⟩)
      (by rw [proposerIs]; exact conditions.unslashed) fresh conditions.votesRoom periodFits proven
      registryRoom pendingRoom conditions.scores executes
      conditions.syncKeys roots
      conditions.slotRoom increment scaled incrementLe conditions.holds conditions.participation
      (by omega)
      (fun lt before => by have := depositRoom lt before; omega)
      (fun vote listed => by
        obtain ⟨slot, -, committeeIndex, -, -, -, -, rfl⟩ := (votesMem vote).mp listed
        rw [voteDataEq]
        exact .inr rfl)
      (fun vote listed => by
        obtain ⟨slot, member, committeeIndex, -, -, -, -, rfl⟩ := (votesMem vote).mp listed
        rw [voteDataEq]
        exact ((windowMem slot).mp member).1.symm)
      (fun vote listed => by
        obtain ⟨slot, member, committeeIndex, -, -, -, -, rfl⟩ := (votesMem vote).mp listed
        rw [voteDataEq]
        exact UInt64.lt_iff_toNat_lt.mp ((windowMem slot).mp member).2.1)
      (fun vote listed _ => by
        obtain ⟨slot, member, committeeIndex, -, -, -, -, rfl⟩ := (votesMem vote).mp listed
        rw [voteDataEq]
        have := UInt64.lt_iff_toNat_lt.mp ((windowMem slot).mp member).2.1
        dsimp only
        omega)
      (fun vote listed _ => by
        obtain ⟨slot, member, committeeIndex, -, -, -, -, rfl⟩ := (votesMem vote).mp listed
        rw [voteDataEq]
        have := withinEpoch slot member
        dsimp only
        omega)
      (fun vote listed => by
        rw [ite_eq_right beforeGloas]
        obtain ⟨slot, -, committeeIndex, -, -, -, -, rfl⟩ := (votesMem vote).mp listed
        rw [voteDataEq])
      (fun vote listed => by
        obtain ⟨slot, -, committeeIndex, -, below, -, -, rfl⟩ := (votesMem vote).mp listed
        rw [voteDataEq]
        exact below)
      (fun vote listed => by
        obtain ⟨slot, -, committeeIndex, -, -, -, -, rfl⟩ := (votesMem vote).mp listed
        rw [voteDataEq]
        simp)
      (fun vote listed committee committeeOk _ => by
        obtain ⟨slot, member, committeeIndex, members, below, membersOk, someSigner, rfl⟩ :=
          (votesMem vote).mp listed
        rw [voteDataEq] at committeeOk
        rw [membersOk, Except.ok.injEq] at committeeOk
        subst committeeOk
        obtain ⟨sameEpoch, before, within⟩ := (windowMem slot).mp member
        -- Signatures that do not cancel come from keys that do not sum to zero.
        obtain ⟨domain, root, domained, rooted⟩ := rootOfVote slot committeeIndex
        exact Signatures.sum_ne_zero_of_apart (by simpa using someSigner)
          (conditions.committeeKeys beforePq slot committeeIndex _ sameEpoch before within
            below membersOk someSigner root
            (voteRoot slot member committeeIndex committeeIndex domain root (fun _ => rfl)
              domained rooted)))
      (by rw [carried]; exact made)
    refine exists_signed_of_processBlock (parent := none)
      (fun before => (blsChecked before).1) beforePq
      (by rw [proposerIs]; exact honestProposer) honestBlock'
      (registered _ (by rw [proposerIs]; exact Finset.mem_insert_self _ _)) notDue processed
      (fun gloas => absurd gloas beforeGloas) ?_ ?_
    · -- Each vote of the block is that of an honest member of a committee of the gap.
      rintro ⟨index, data⟩ ⟨attestation, listed, sameData, indices, indicesOk, attesting⟩
      have listed' : attestation ∈ attestations := by
        rw [← carried]
        exact Array.mem_toList_iff.mpr listed
      obtain ⟨vote, voteListed, built⟩ := exists_mem_of_forall₂ made.flip listed'
      obtain ⟨slot, member, committeeIndex, members, below, -, -, rfl⟩ :=
        (votesMem vote).mp voteListed
      obtain ⟨dataEq, signers⟩ := honestAttestation_signers electra built
      obtain ⟨honestIndex, committee, committeeOk, seated⟩ :=
        signers indices indicesOk index attesting
      dsimp only at sameData
      rw [sameData, dataEq]
      rw [voteDataEq] at committeeOk
      simp only [electra, ↓reduceIte] at committeeOk
      exact honestVote slot member committeeIndex committee index below committeeOk seated
        honestIndex committeeIndex (fun _ => rfl)
    · -- Each honest member of a committee of the gap has the flag.
      intro altair' slot sameEpoch before within committeeIndex members below committeeOk member
        seated honestMember
      have windowed := (windowMem slot).mpr ⟨sameEpoch, before, within⟩
      have someSigner : honestSigners honest members ≠ [] :=
        List.ne_nil_of_mem (mem_honestSigners.mpr ⟨seated, honestMember⟩)
      have listed := (votesMem (voteData slot committeeIndex, committeeIndex)).mpr
        ⟨slot, windowed, committeeIndex, members, below, committeeOk, someSigner, rfl⟩
      have flag := flagged _ listed (by rw [voteDataEq]; exact targetOk slot windowed) members
        (by rw [voteDataEq]; exact committeeOk) member seated honestMember
      rw [voteDataEq] at flag
      simpa [recentParticipation] using flag

/-! ## The proof of an honest block -/

/-- From PQ, the proof of an honest block passes its check.

The check runs on a state that reads the statements of the block as the state before it.

The transition reads them after the slashings and the attestations of the block.

Each honest member of each committee of the slot of each attestation holds a key pair.

That is an assumption: the checks accept what its key signs, under its key in the registry.

The signers of the honest validators must have room for their duties.

The prover of the signing must prove the signatures, and keep proofs valid when it merges them. -/
theorem HonestXmssBlock.processStark_ok (pq : .pq ≤ fork) {checks : SignatureChecks}
    {honest : Finset ValidatorIndex} {key : ValidatorIndex → Signatures.SecretKey}
    {state other : BeaconState preset fork} {signed : SignedBeaconBlock preset fork}
    (honestXmss : HonestXmssBlock config honest key signing state signed)
    (signersRoom : signing.Room honest)
    (keyPairs : ∀ attestation ∈ signed.message.body.attestations.data.toList,
      ∀ committeeIndex committee, committeeIndex <
          getCommitteeCountPerSlot config state (computeEpochAtSlot preset attestation.data.slot) →
        getBeaconCommittee config state attestation.data.slot committeeIndex = .ok committee →
        ∀ index ∈ committee, index ∈ honest → ∃ validator,
          getValidator state index = .ok validator ∧
          checks.xmss.KeyPairOn signing.prover (signing.key index) validator.xmssPubkey)
    (proves : signing.prover.ProveCompleteOn checks.xmss)
    (merges : signing.prover.MergeSoundOn checks.xmss)
    (same : getBlockStatements config other signed.message.body pq =
      getBlockStatements config state signed.message.body pq) :
    processStark config checks other signed.message.body pq = .ok () := by
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  obtain ⟨-, -, votesListed, datas, proofs, built, aggregated, merged⟩ := honestXmss pq
  refine processStark_of_honestSlotAggregates electra pq proves merges
    (fun data member committeeIndex committee below committeeOk index seated honestMember => ?_)
    built aggregated same merged
  -- The attestation of the data holds it, and the member attests it, so its vote is listed.
  obtain ⟨attestation, included, made⟩ := exists_mem_of_forall₂ built member
  have sameData := (honestSlotAggregate_signers electra made).1
  obtain ⟨validator, found, pair⟩ := keyPairs attestation included committeeIndex committee
    (by rw [sameData]; exact below) (by rw [sameData]; exact committeeOk) index seated
    honestMember
  obtain ⟨indices, indicesOk, signer⟩ :=
    honestSlotAggregate_attests electra made below committeeOk seated honestMember
  have listed := votesListed (index, data)
    ⟨attestation, Array.mem_toList_iff.mp included, sameData.symm, indices, indicesOk, signer⟩
  exact ⟨validator, found, signersRoom.verify honestMember listed pair⟩

end EthLib.Consensus
