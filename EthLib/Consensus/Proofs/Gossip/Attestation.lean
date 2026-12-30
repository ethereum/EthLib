module

public import EthLib.Consensus.Gossip.Attestation
public import EthLib.Consensus.Proofs.Accessors
public import EthLib.Consensus.Proofs.Gossip.SyncCommittee
public import EthLib.Consensus.Proofs.Transition.StateTransition

/-!
# Proofs: the outcomes of the attestation and aggregate topics

Each topic checks a vote in a fixed order, so its outcome is a chain of checks.

From the chain follows which votes each topic accepts and which it ignores.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Cryptography.Bls Networking.Gossip Networking.Gossip.ValidationResult

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {seen : Seen} {store : Store preset fork} {statuses : PayloadStatuses}
  {currentTimeMs subnetId : UInt64}

/-! ## Helpers -/

/-- Earlier bits of another length never cover new bits. -/
theorem isNonStrictSuperset_of_length_ne {prior bits : List Bool}
    (other : prior.length ≠ bits.length) : isNonStrictSuperset [prior] bits = false := by
  simp [isNonStrictSuperset, other]

/-- Earlier bits cover new bits of the same length that set fewer bits.

For example `[true, true]` covers `[true, false]`. -/
theorem isNonStrictSuperset_witness : isNonStrictSuperset [[true, true]] [true, false] = true := by
  decide

/-- The block voted for passes exactly when the node knows it and holds its state. -/
theorem votedBlockOutcome_eq_accept {root : Root} :
    votedBlockOutcome store root = accept ↔ root ∈ store.blocks ∧ root ∈ store.blockStates := by
  unfold votedBlockOutcome
  by_cases known : root ∈ store.blocks <;> simp [known]

/-- The block voted for makes the vote ignored exactly when the node does not know it. -/
theorem votedBlockOutcome_eq_ignore {root : Root} {reason : String} :
    votedBlockOutcome store root = .ignore reason ↔
      root ∉ store.blocks ∧ reason = "block being voted for has not been seen" := by
  unfold votedBlockOutcome
  by_cases known : root ∈ store.blocks <;>
    simp [known, rejectUnless, ignoreUnless, ValidationResult.andThen] <;> grind

/-- Before Deneb the clock must be in the propagation range of slots from the slot of the vote. -/
theorem voteTimeOutcome_of_lt_deneb {slot : Slot} {futureReason epochReason : String}
    {within : Bool} (early : ¬ .dencun ≤ fork)
    (range : store.isWithinSlotRange config slot config.ATTESTATION_PROPAGATION_SLOT_RANGE
      currentTimeMs = .ok within) :
    voteTimeOutcome config store slot currentTimeMs futureReason epochReason =
      .ok (ignoreUnless within "attestation slot not within propagation range") := by
  simp [voteTimeOutcome, early, range, bind, Except.bind, pure, Except.pure]

/-- From Deneb the slot of the vote must not be in the future, and its epoch must be recent. -/
theorem voteTimeOutcome_of_deneb {slot : Slot} {futureReason epochReason : String}
    -- Whether the slot is in the future, and whether its epoch is recent.
    {future recent : Bool}
    -- The fork is Deneb or later.
    (deneb : .dencun ≤ fork)
    -- The check of a future slot, with the maximum gossip disparity, gives `future`.
    (clock : store.isFutureSlot config slot currentTimeMs = .ok future)
    -- The check that the clock is in the epoch of the slot or the next one gives `recent`.
    (epoch : store.isCurrentOrPreviousEpoch config (computeEpochAtSlot preset slot)
      currentTimeMs = .ok recent) :
    -- The checks of the clock raise no error, and their outcome is the chain below.
    voteTimeOutcome config store slot currentTimeMs futureReason epochReason =
      -- IGNORE when the slot is in the future.
      .ok ((ignoreUnless (!future) futureReason).andThen fun _ =>
        -- IGNORE unless the epoch of the slot is recent.
        ignoreUnless recent epochReason) := by
  cases future <;> simp [voteTimeOutcome, deneb, clock, epoch, bind, Except.bind, pure,
    Except.pure]

/-- The checks of the clock never reject. -/
theorem voteTimeOutcome_ne_reject {slot : Slot} {futureReason epochReason reason : String} :
    voteTimeOutcome config store slot currentTimeMs futureReason epochReason ≠
      .ok (.reject reason) := by
  unfold voteTimeOutcome
  split
  · cases store.isFutureSlot config slot currentTimeMs with
    | error => simp [bind, Except.bind]
    | ok future =>
      cases future <;>
        cases store.isCurrentOrPreviousEpoch config (computeEpochAtSlot preset slot)
          currentTimeMs <;>
        simp [bind, Except.bind, pure, Except.pure, ignoreUnless, ValidationResult.andThenM]
      split <;> simp
  · cases store.isWithinSlotRange config slot config.ATTESTATION_PROPAGATION_SLOT_RANGE
      currentTimeMs <;> simp [bind, Except.bind, pure, Except.pure, ignoreUnless]
    split <;> simp

/-- The last checks of a vote reject a wrong target and ignore a block off the finalized chain. -/
theorem voteAncestryOutcome_eq {root targetBlock finalizedBlock : Root} {target : Checkpoint}
    -- The ancestor of the block `root` at the start of the target epoch is `targetBlock`.
    (targetOf : store.getCheckpointBlock root target.epoch = .ok targetBlock)
    -- Its ancestor at the start of the finalized epoch is `finalizedBlock`.
    (finalizedOf : store.getCheckpointBlock root store.finalizedCheckpoint.epoch =
      .ok finalizedBlock) :
    -- The last checks raise no error, and their outcome is the chain below.
    voteAncestryOutcome store root target =
      -- REJECT unless `targetBlock` is the root of the target.
      .ok ((rejectUnless (targetBlock == target.root)
          "target block is not an ancestor of LMD vote block").andThen fun _ =>
        -- IGNORE unless `finalizedBlock` is the root of the finalized checkpoint.
        ignoreUnless (finalizedBlock == store.finalizedCheckpoint.root)
          "finalized checkpoint is not an ancestor of block") := by
  unfold voteAncestryOutcome
  simp only [targetOf, finalizedOf, bind, Except.bind, pure, Except.pure, rejectUnless_andThenM,
    rejectUnless_andThen, apply_ite (Except.ok (ε := ForkChoiceError))]

/-- The first attester of a committee of one, whose bit is set, is its member. -/
theorem firstAttester_witness {member : ValidatorIndex} :
    firstAttester #[member] #[true] = some member := by
  simp [firstAttester]

/-- A committee with fewer than twice the target of aggregators has a modulus of 1.

So every selection proof selects its signer. -/
theorem isAggregator_of_small {size : Nat} {proof : BLSSignature} (small : size < 32) :
    isAggregator size proof = true := by
  have le : size.toUInt64 / TARGET_AGGREGATORS_PER_COMMITTEE ≤ 1 := by
    rw [UInt64.le_iff_toNat_le]
    simp [TARGET_AGGREGATORS_PER_COMMITTEE]
    omega
  have one : max 1 (size.toUInt64 / TARGET_AGGREGATORS_PER_COMMITTEE) = 1 := by
    simp only [Max.max]
    split
    · exact UInt64.le_antisymm le ‹_›
    · rfl
  simp [isAggregator, one]

/-- The check of the index in the data accepts exactly when the index is allowed at the fork. -/
@[simp] theorem dataIndexOutcome_eq_accept {index : CommitteeIndex}
    {zeroReason binaryReason : String} :
    dataIndexOutcome fork index zeroReason binaryReason = accept ↔
      isValidDataIndex fork index = true := by
  simp [dataIndexOutcome]

/-- The check of the index in the data never ignores. -/
@[simp] theorem dataIndexOutcome_ne_ignore {index : CommitteeIndex}
    {zeroReason binaryReason reason : String} :
    dataIndexOutcome fork index zeroReason binaryReason ≠ .ignore reason := by
  simp [dataIndexOutcome]

/-- From Gloas the index in the data of a vote is allowed exactly when it is 0 or 1. -/
theorem isValidDataIndex_of_gloas {index : CommitteeIndex} (gloas : .glamsterdam ≤ fork) :
    isValidDataIndex fork index = true ↔ index ≤ 1 := by
  simp [isValidDataIndex, gloas]

/-- Before Gloas the index in the data of a vote is allowed exactly when it is zero. -/
theorem isValidDataIndex_of_lt_gloas {index : CommitteeIndex} (early : ¬ .glamsterdam ≤ fork) :
    isValidDataIndex fork index = true ↔ index = 0 := by
  simp [isValidDataIndex, early]

/-- Before Gloas a vote sees no payload, so its payload checks accept. -/
theorem attestationPayloadOutcome_of_lt_gloas {data : AttestationData}
    (early : ¬ .glamsterdam ≤ fork) :
    attestationPayloadOutcome store statuses data = .ok accept := by
  simp [attestationPayloadOutcome, early, pure, Except.pure]

/-- Before Gloas the last checks of a vote are those of its ancestors. -/
theorem voteOutcome_of_lt_gloas {data : AttestationData} (early : ¬ .glamsterdam ≤ fork) :
    voteOutcome store statuses data =
      voteAncestryOutcome store data.beaconBlockRoot data.target := by
  unfold voteOutcome
  rw [attestationPayloadOutcome_of_lt_gloas early]
  cases voteAncestryOutcome store data.beaconBlockRoot data.target with
  | error e => rfl
  | ok outcome => cases outcome <;> rfl

/-- A vote that gossip accepts has the target of its voted block and passes the payload checks. -/
theorem target_payload_of_voteOutcome {data : AttestationData}
    -- The last checks of the vote accept at this store.
    (outcome : voteOutcome store statuses data = .ok accept) :
    -- The checkpoint of the voted block at the target epoch is the target root.
    store.getCheckpointBlock data.beaconBlockRoot data.target.epoch = .ok data.target.root ∧
      -- The payload checks of the vote accept.
      attestationPayloadOutcome store statuses data = .ok accept := by
  unfold voteOutcome at outcome
  obtain ⟨ancestry, ancestryOk, outcome⟩ := bind_ok_iff.mp outcome
  obtain ⟨rfl, payloadOk⟩ := andThenM_eq_ok_accept.mp outcome
  unfold voteAncestryOutcome at ancestryOk
  obtain ⟨targetRoot, gossipTarget, ancestryOk⟩ := bind_ok_iff.mp ancestryOk
  obtain ⟨sameTarget, -⟩ := andThenM_eq_ok_accept.mp ancestryOk
  rw [rejectUnless_eq_accept, beq_iff_eq] at sameTarget
  subst sameTarget
  exact ⟨gossipTarget, payloadOk⟩

/-- From Gloas the payload checks of a vote on a known block accept exactly in these cases. -/
theorem attestationPayloadOutcome_eq_accept {data : AttestationData}
    -- Let `voted` be a block.
    {voted : BeaconBlock preset fork}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The store holds the block voted for, and it is `voted`.
    (known : store.block data.beaconBlockRoot = .ok voted) :
    -- The payload checks accept exactly when the two facts below hold.
    attestationPayloadOutcome store statuses data = .ok accept ↔
      -- A vote in the slot of its block says 0.
      (voted.slot = data.slot → data.index = 0) ∧
        -- A vote that says 1 meets the three facts below.
        (data.index = 1 →
          -- The payload of the block is seen and verified.
          store.isPayloadVerified gloas data.beaconBlockRoot = true ∧
          -- Its status is not the unvalidated one, so the payload is not optimistic.
          statuses.get data.beaconBlockRoot ≠ PAYLOAD_STATUS_NOT_VALIDATED ∧
          -- Its status is not the invalid one.
          statuses.get data.beaconBlockRoot ≠ PAYLOAD_STATUS_INVALIDATED) := by
  unfold attestationPayloadOutcome
  simp only [gloas, dite_true, known, bind, Except.bind, rejectUnless_andThenM,
    ignoreUnless_andThenM, pure, Except.pure]
  by_cases same : voted.slot = data.slot <;> by_cases one : data.index = 1 <;>
    by_cases zero : data.index = 0 <;>
    by_cases verifiedRoot : store.isPayloadVerified gloas data.beaconBlockRoot = true <;>
    by_cases optimistic : statuses.get data.beaconBlockRoot = PAYLOAD_STATUS_NOT_VALIDATED <;>
    by_cases invalid : statuses.get data.beaconBlockRoot = PAYLOAD_STATUS_INVALIDATED <;>
    simp_all [ignoreUnless, rejectUnless, ValidationResult.andThen]

/-- From Gloas the payload checks of a vote on a known block reject exactly in these cases. -/
theorem attestationPayloadOutcome_eq_reject {data : AttestationData}
    -- Let `voted` be a block, and `reason` a reason.
    {voted : BeaconBlock preset fork} {reason : String}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The store holds the block voted for, and it is `voted`.
    (known : store.block data.beaconBlockRoot = .ok voted) :
    -- The payload checks reject with `reason` exactly in one of the two cases below.
    attestationPayloadOutcome store statuses data = .ok (.reject reason) ↔
      -- The vote is in the slot of its block, and its index is not 0,
      (voted.slot = data.slot ∧ data.index ≠ 0 ∧
        reason = "same-slot attestation must attest with index 0") ∨
      -- or the vote is in a later slot and says that the payload is present,
      (voted.slot ≠ data.slot ∧ data.index = 1 ∧
        -- the store has verified that payload,
        store.isPayloadVerified gloas data.beaconBlockRoot = true ∧
        -- and the separate status input marks it invalid.
        statuses.get data.beaconBlockRoot = PAYLOAD_STATUS_INVALIDATED ∧
        reason = "attested payload is invalid") := by
  -- The invalid status is not the unvalidated one.
  have distinct : PAYLOAD_STATUS_INVALIDATED ≠ PAYLOAD_STATUS_NOT_VALIDATED := by
    simp [PAYLOAD_STATUS_INVALIDATED, PAYLOAD_STATUS_NOT_VALIDATED]
  unfold attestationPayloadOutcome
  simp only [gloas, dite_true, known, bind, Except.bind, rejectUnless_andThenM,
    ignoreUnless_andThenM, pure, Except.pure]
  by_cases same : voted.slot = data.slot <;> by_cases one : data.index = 1 <;>
    by_cases zero : data.index = 0 <;>
    by_cases verifiedRoot : store.isPayloadVerified gloas data.beaconBlockRoot = true <;>
    by_cases optimistic : statuses.get data.beaconBlockRoot = PAYLOAD_STATUS_NOT_VALIDATED <;>
    by_cases invalid : statuses.get data.beaconBlockRoot = PAYLOAD_STATUS_INVALIDATED <;>
    simp_all [ignoreUnless, rejectUnless, ValidationResult.andThen] <;>
    exact eq_comm

/-- From Gloas a vote whose payload checks pass, with an allowed index, passes the fork choice.

The fork choice checks the payload that the vote sees, on the same block. -/
theorem validatePayloadVote_of_attestationPayloadOutcome {attestation : Attestation preset fork}
    {voted : BeaconBlock preset fork} (gloas : .glamsterdam ≤ fork)
    (known : store.block attestation.data.beaconBlockRoot = .ok voted)
    (index : isValidDataIndex fork attestation.data.index = true)
    (accepted : attestationPayloadOutcome store statuses attestation.data = .ok accept) :
    store.validatePayloadVote gloas attestation voted = .ok () := by
  rw [isValidDataIndex_of_gloas gloas] at index
  obtain ⟨sameSlot, verified⟩ := (attestationPayloadOutcome_eq_accept gloas known).mp accepted
  unfold Store.validatePayloadVote
  have binary : ¬ (attestation.data.index ≠ 0 ∧ attestation.data.index ≠ 1) := by
    rintro ⟨zero, one⟩
    rw [UInt64.le_iff_toNat_le] at index
    have : attestation.data.index.toNat ≠ 0 := fun h => zero (UInt64.toNat_inj.mp h)
    have : attestation.data.index.toNat ≠ 1 := fun h => one (UInt64.toNat_inj.mp h)
    simp at index
    omega
  have notSame : ¬ (voted.slot = attestation.data.slot ∧ attestation.data.index ≠ 0) :=
    fun ⟨same, nonzero⟩ => nonzero (sameSlot same)
  simp only [binary, notSame, ite_false]
  by_cases one : attestation.data.index = 1
  · simp [one, (verified one).1, pure, Except.pure]
  · simp [one, pure, Except.pure]

/-! ## Single attestations, from Electra -/

/-- A single attestation whose attester has a valid one for its target epoch is ignored. -/
theorem validateSingleAttestation_of_seen {electra : .pectra ≤ fork}
    {attestation : SingleAttestation}
    (known : (attestation.data.target.epoch, attestation.attesterIndex) ∈
      seen.attestationValidatorEpochs) :
    validateSingleAttestation config checks seen store statuses electra attestation currentTimeMs
        subnetId =
      .ok (.ignore "already seen attestation for this epoch and validator") := by
  simp [validateSingleAttestation, dataIndexOutcome, known, pure, Except.pure]

/-- A valid single attestation records its key, so the same attestation is then ignored. -/
theorem validateSingleAttestation_recordAttestation {electra : .pectra ≤ fork}
    {attestation : SingleAttestation} :
    validateSingleAttestation config checks
        (seen.recordAttestation attestation.data.target.epoch attestation.attesterIndex) store
        statuses electra attestation currentTimeMs subnetId =
      .ok (.ignore "already seen attestation for this epoch and validator") :=
  validateSingleAttestation_of_seen (by simp [Seen.recordAttestation])

/-- From Gloas a single attestation whose data index is above 1 is rejected. -/
theorem validateSingleAttestation_of_gloas_index
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork}
    -- Let `attestation` be a single attestation.
    {attestation : SingleAttestation}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- No valid attestation of the attester for the target epoch was seen.
    (fresh : (attestation.data.target.epoch, attestation.attesterIndex) ∉
      seen.attestationValidatorEpochs)
    -- The index in the data is more than 1.
    (large : 1 < attestation.data.index) :
    -- The check right after that of the seen keys rejects the single attestation.
    validateSingleAttestation config checks seen store statuses electra attestation currentTimeMs
        subnetId =
      .ok (.reject "attestation data index must be 0 or 1") := by
  have notSmall : ¬ attestation.data.index ≤ 1 := UInt64.not_le.mpr large
  simp [validateSingleAttestation, dataIndexOutcome, isValidDataIndex, gloas, fresh, notSmall,
    pure, Except.pure]

section Single

variable {electra : .pectra ≤ fork} {attestation : SingleAttestation}
  {state : BeaconState preset fork} {subnet : SubnetID} {time ancestry : ValidationResult}
  {committee : Array ValidatorIndex} {attester : Validator} {valid : Bool}

/-- The outcome of a single attestation is its chain of checks, in order. -/
theorem validateSingleAttestation_eq
    -- The voted block's state, advanced to the start of the target epoch when earlier, is `state`.
    (head : store.blockStateAtEpoch config checks attestation.data.beaconBlockRoot
      attestation.data.target.epoch = .ok state)
    -- With the count of `state` at the target epoch, the committee's subnet is `subnet`.
    (subnetOf : computeSubnetForAttestation preset config
      (getCommitteeCountPerSlot state attestation.data.target.epoch) attestation.data.slot
      attestation.committeeIndex = .ok subnet)
    -- The checks of the clock on the slot of the vote give `time`.
    (clock : voteTimeOutcome config store attestation.data.slot currentTimeMs
      "attestation slot is from a future slot"
      "attestation epoch is not current or previous epoch" = .ok time)
    -- In `state` the committee at the slot and the committee index is `committee`.
    (committeeOf : getBeaconCommittee state attestation.data.slot attestation.committeeIndex =
      .ok committee)
    -- In `state` the attester index names the validator `attester`.
    (found : state.validators.data[attestation.attesterIndex.toNat]? = some attester)
    -- The check that `attester` signed the data at the target epoch gives `valid`.
    (signature : isValidSignatureAtEpoch config checks state DOMAIN_BEACON_ATTESTER
      attestation.data.target.epoch attestation.data attester.pubkey attestation.signature =
      .ok valid)
    -- The checks of the ancestors, then from Gloas of the payload, give `ancestry`.
    (ancestryOf : voteOutcome store statuses attestation.data = .ok ancestry) :
    -- The checks raise no error, and their outcome is the chain below.
    validateSingleAttestation config checks seen store statuses electra attestation currentTimeMs
        subnetId =
      -- IGNORE when a valid attestation of the attester for the target epoch was seen.
      .ok ((ignoreUnless (!seen.attestationValidatorEpochs.contains
          (attestation.data.target.epoch, attestation.attesterIndex))
          "already seen attestation for this epoch and validator").andThen fun _ =>
        -- REJECT unless the index in the data is allowed at the fork.
        (dataIndexOutcome fork attestation.data.index "attestation data index is non-zero"
          "attestation data index must be 0 or 1").andThen fun _ =>
        -- IGNORE unless the block voted for is known, and REJECT unless it passed validation.
        (votedBlockOutcome store attestation.data.beaconBlockRoot).andThen fun _ =>
        -- Then come the checks of the clock, which have their own lemmas.
        time.andThen fun _ =>
        -- REJECT unless the target epoch is the epoch of the slot.
        (rejectUnless (attestation.data.target.epoch ==
          computeEpochAtSlot preset attestation.data.slot)
          "attestation epoch does not match target epoch").andThen fun _ =>
        -- REJECT unless the committee index is below the count of `state` at the target epoch.
        (rejectUnless (decide (attestation.committeeIndex <
          getCommitteeCountPerSlot state attestation.data.target.epoch))
          "committee index out of range").andThen fun _ =>
        -- REJECT unless `subnet` is the subnet of the topic.
        (rejectUnless (subnet == subnetId) "attestation is for wrong subnet").andThen fun _ =>
        -- REJECT unless the attester is a member of the committee.
        (rejectUnless (committee.contains attestation.attesterIndex)
          "attester is not a member of the committee").andThen fun _ =>
        -- REJECT unless the signature is valid.
        (rejectUnless valid "invalid attestation signature").andThen fun _ =>
        -- Then come the checks of the ancestors and the payload, which have their own lemmas.
        ancestry) := by
  unfold validateSingleAttestation
  simp only [dataIndexOutcome, head, subnetOf, clock, committeeOf, getValidator, found,
    signature, ancestryOf, bind, Except.bind, pure, Except.pure, Except.mapError,
    ignoreUnless_andThenM, ignoreUnless_andThen, rejectUnless_andThenM, rejectUnless_andThen,
    apply_ite (Except.ok (ε := ForkChoiceError))]
  cases votedBlockOutcome store attestation.data.beaconBlockRoot <;> cases time <;>
    simp only [ValidationResult.andThenM, ValidationResult.andThen, pure, Except.pure,
      apply_ite (Except.ok (ε := ForkChoiceError))]

/-- A single attestation is valid exactly when every check passes. -/
theorem validateSingleAttestation_eq_accept
    -- The voted block's state, advanced to the start of the target epoch when earlier, is `state`.
    (head : store.blockStateAtEpoch config checks attestation.data.beaconBlockRoot
      attestation.data.target.epoch = .ok state)
    -- With the count of `state` at the target epoch, the committee's subnet is `subnet`.
    (subnetOf : computeSubnetForAttestation preset config
      (getCommitteeCountPerSlot state attestation.data.target.epoch) attestation.data.slot
      attestation.committeeIndex = .ok subnet)
    -- The checks of the clock on the slot of the vote give `time`.
    (clock : voteTimeOutcome config store attestation.data.slot currentTimeMs
      "attestation slot is from a future slot"
      "attestation epoch is not current or previous epoch" = .ok time)
    -- In `state` the committee at the slot and the committee index is `committee`.
    (committeeOf : getBeaconCommittee state attestation.data.slot attestation.committeeIndex =
      .ok committee)
    -- In `state` the attester index names the validator `attester`.
    (found : state.validators.data[attestation.attesterIndex.toNat]? = some attester)
    -- The check that `attester` signed the data at the target epoch gives `valid`.
    (signature : isValidSignatureAtEpoch config checks state DOMAIN_BEACON_ATTESTER
      attestation.data.target.epoch attestation.data attester.pubkey attestation.signature =
      .ok valid)
    -- The checks of the ancestors, then from Gloas of the payload, give `ancestry`.
    (ancestryOf : voteOutcome store statuses attestation.data = .ok ancestry) :
    -- The single attestation is accepted exactly when all the facts below hold.
    validateSingleAttestation config checks seen store statuses electra attestation currentTimeMs
        subnetId =
        .ok accept ↔
      -- No valid attestation of the attester for the target epoch was seen.
      (attestation.data.target.epoch, attestation.attesterIndex) ∉
        seen.attestationValidatorEpochs ∧
        -- The index in the data is allowed at the fork.
        isValidDataIndex fork attestation.data.index = true ∧
        -- The store holds the block voted for.
        attestation.data.beaconBlockRoot ∈ store.blocks ∧
        -- The store holds the state of that block.
        attestation.data.beaconBlockRoot ∈ store.blockStates ∧
        -- The checks of the clock accept.
        time = accept ∧
        -- The target epoch is the epoch of the slot.
        attestation.data.target.epoch = computeEpochAtSlot preset attestation.data.slot ∧
        -- The committee index is less than the count of `state` at the target epoch.
        attestation.committeeIndex <
          getCommitteeCountPerSlot state attestation.data.target.epoch ∧
        -- The subnet `subnet` is the subnet of the topic.
        subnet = subnetId ∧
        -- The attester is a member of the committee.
        attestation.attesterIndex ∈ committee ∧
        -- The signature is valid.
        valid = true ∧
        -- The checks of the ancestors and the payload accept.
        ancestry = accept := by
  rw [validateSingleAttestation_eq head subnetOf clock committeeOf found signature
    ancestryOf]
  simp only [Except.ok.injEq, andThen_eq_accept, ignoreUnless_eq_accept, rejectUnless_eq_accept,
    votedBlockOutcome_eq_accept]
  simp
  grind

/-- Once its inputs are computed, a single attestation is ignored in four cases. -/
theorem validateSingleAttestation_ignored
    -- The voted block's state, advanced to the start of the target epoch when earlier, is `state`.
    (head : store.blockStateAtEpoch config checks attestation.data.beaconBlockRoot
      attestation.data.target.epoch = .ok state)
    -- With the count of `state` at the target epoch, the committee's subnet is `subnet`.
    (subnetOf : computeSubnetForAttestation preset config
      (getCommitteeCountPerSlot state attestation.data.target.epoch) attestation.data.slot
      attestation.committeeIndex = .ok subnet)
    -- The checks of the clock on the slot of the vote give `time`.
    (clock : voteTimeOutcome config store attestation.data.slot currentTimeMs
      "attestation slot is from a future slot"
      "attestation epoch is not current or previous epoch" = .ok time)
    -- In `state` the committee at the slot and the committee index is `committee`.
    (committeeOf : getBeaconCommittee state attestation.data.slot attestation.committeeIndex =
      .ok committee)
    -- In `state` the attester index names the validator `attester`.
    (found : state.validators.data[attestation.attesterIndex.toNat]? = some attester)
    -- The check that `attester` signed the data at the target epoch gives `valid`.
    (signature : isValidSignatureAtEpoch config checks state DOMAIN_BEACON_ATTESTER
      attestation.data.target.epoch attestation.data attester.pubkey attestation.signature =
      .ok valid)
    -- The checks of the ancestors, then from Gloas of the payload, give `ancestry`.
    (ancestryOf : voteOutcome store statuses attestation.data = .ok ancestry) :
    -- The single attestation is ignored, for some reason, exactly when a case below holds.
    (∃ reason, validateSingleAttestation config checks seen store statuses electra attestation
        currentTimeMs subnetId = .ok (.ignore reason)) ↔
      -- Case 1: a valid attestation of the attester for the target epoch was seen.
      (attestation.data.target.epoch, attestation.attesterIndex) ∈
          seen.attestationValidatorEpochs ∨
        -- Otherwise, the index in the data is allowed at the fork.
        isValidDataIndex fork attestation.data.index = true ∧
          -- Case 2: the store does not hold the block voted for.
          (attestation.data.beaconBlockRoot ∉ store.blocks ∨
          -- Otherwise, the store holds the block voted for.
          attestation.data.beaconBlockRoot ∈ store.blocks ∧
          -- The store holds the state of that block.
          attestation.data.beaconBlockRoot ∈ store.blockStates ∧
          -- Case 3: the checks of the clock ignore it.
          ((∃ reason, time = .ignore reason) ∨
            -- Otherwise, the checks of the clock accept.
            time = accept ∧
            -- The target epoch is the epoch of the slot.
            attestation.data.target.epoch = computeEpochAtSlot preset attestation.data.slot ∧
            -- The committee index is less than the count of `state` at the target epoch.
            attestation.committeeIndex <
              getCommitteeCountPerSlot state attestation.data.target.epoch ∧
            -- The subnet `subnet` is the subnet of the topic.
            subnet = subnetId ∧
            -- The attester is a member of the committee.
            attestation.attesterIndex ∈ committee ∧
            -- The signature is valid.
            valid = true ∧
            -- Case 4: the checks of the ancestors or, from Gloas, of the payload ignore it.
            ∃ reason, ancestry = .ignore reason)) := by
  rw [validateSingleAttestation_eq head subnetOf clock committeeOf found signature
    ancestryOf]
  simp only [Except.ok.injEq, andThen_eq_ignore, ignoreUnless_eq_ignore, rejectUnless_ne_ignore,
    ignoreUnless_eq_accept, rejectUnless_eq_accept, votedBlockOutcome_eq_accept,
    votedBlockOutcome_eq_ignore]
  simp
  grind

/-- A single attestation is rejected when its committee index is not below the count of a state.

That state is the voted block's state at the target epoch.

The rejection holds once the clock and target checks pass. -/
theorem validateSingleAttestation_of_index_out_of_range
    -- No valid attestation of the attester for the target epoch was seen.
    (fresh : (attestation.data.target.epoch, attestation.attesterIndex) ∉
      seen.attestationValidatorEpochs)
    -- The index in the data is allowed at the fork.
    (validIndex : isValidDataIndex fork attestation.data.index = true)
    -- The store holds the block voted for.
    (known : attestation.data.beaconBlockRoot ∈ store.blocks)
    -- The store holds the state of that block.
    (hasState : attestation.data.beaconBlockRoot ∈ store.blockStates)
    -- The checks of the clock accept.
    (clock : voteTimeOutcome config store attestation.data.slot currentTimeMs
      "attestation slot is from a future slot"
      "attestation epoch is not current or previous epoch" = .ok accept)
    -- The target epoch is the epoch of the slot.
    (epoch : attestation.data.target.epoch = computeEpochAtSlot preset attestation.data.slot)
    -- The voted block's state, advanced to the start of the target epoch when earlier, is `state`.
    (voted : store.blockStateAtEpoch config checks attestation.data.beaconBlockRoot
      attestation.data.target.epoch = .ok state)
    -- The committee index is at least the count of `state` at the target epoch.
    (outOfRange : getCommitteeCountPerSlot state attestation.data.target.epoch ≤
      attestation.committeeIndex) :
    -- The single attestation is rejected for its committee index.
    validateSingleAttestation config checks seen store statuses electra attestation currentTimeMs
        subnetId =
      .ok (.reject "committee index out of range") := by
  have notLt := UInt64.not_lt.mpr outOfRange
  have sameEpoch : (attestation.data.target.epoch ==
      computeEpochAtSlot preset attestation.data.slot) = true := by simp [epoch]
  have votedBlock : votedBlockOutcome store attestation.data.beaconBlockRoot = accept :=
    votedBlockOutcome_eq_accept.mpr ⟨known, hasState⟩
  simp [validateSingleAttestation, dataIndexOutcome, votedBlock, fresh, validIndex, clock,
    sameEpoch, voted, notLt, bind, Except.bind, pure, Except.pure,
    ValidationResult.andThenM, ignoreUnless, rejectUnless]

/-- A single attestation is rejected on another subnet than the one that a state gives.

That state is the voted block's state at the target epoch.

The rejection holds once the clock and target checks pass. -/
theorem validateSingleAttestation_of_wrong_subnet
    -- No valid attestation of the attester for the target epoch was seen.
    (fresh : (attestation.data.target.epoch, attestation.attesterIndex) ∉
      seen.attestationValidatorEpochs)
    -- The index in the data is allowed at the fork.
    (validIndex : isValidDataIndex fork attestation.data.index = true)
    -- The store holds the block voted for.
    (known : attestation.data.beaconBlockRoot ∈ store.blocks)
    -- The store holds the state of that block.
    (hasState : attestation.data.beaconBlockRoot ∈ store.blockStates)
    -- The checks of the clock accept.
    (clock : voteTimeOutcome config store attestation.data.slot currentTimeMs
      "attestation slot is from a future slot"
      "attestation epoch is not current or previous epoch" = .ok accept)
    -- The target epoch is the epoch of the slot.
    (epoch : attestation.data.target.epoch = computeEpochAtSlot preset attestation.data.slot)
    -- The voted block's state, advanced to the start of the target epoch when earlier, is `state`.
    (voted : store.blockStateAtEpoch config checks attestation.data.beaconBlockRoot
      attestation.data.target.epoch = .ok state)
    -- The committee index is less than the count of `state` at the target epoch.
    (inRange : attestation.committeeIndex <
      getCommitteeCountPerSlot state attestation.data.target.epoch)
    -- With the count of `state` at the target epoch, the committee's subnet is `subnet`.
    (subnetOf : computeSubnetForAttestation preset config
      (getCommitteeCountPerSlot state attestation.data.target.epoch) attestation.data.slot
      attestation.committeeIndex = .ok subnet)
    -- The subnet `subnet` is not the subnet of the topic.
    (wrong : subnet ≠ subnetId) :
    -- The single attestation is rejected for its subnet.
    validateSingleAttestation config checks seen store statuses electra attestation currentTimeMs
        subnetId =
      .ok (.reject "attestation is for wrong subnet") := by
  have sameEpoch : (attestation.data.target.epoch ==
      computeEpochAtSlot preset attestation.data.slot) = true := by simp [epoch]
  have votedBlock : votedBlockOutcome store attestation.data.beaconBlockRoot = accept :=
    votedBlockOutcome_eq_accept.mpr ⟨known, hasState⟩
  simp [validateSingleAttestation, dataIndexOutcome, votedBlock, fresh, validIndex, clock,
    sameEpoch, voted, inRange, subnetOf, wrong, bind, Except.bind, pure, Except.pure,
    Except.mapError, ValidationResult.andThenM, ignoreUnless, rejectUnless]

/-- A single attestation is accepted only on the subnet that a state gives.

That state is the voted block's state at the target epoch.

Its committee index is then below the committee count of that state. -/
theorem subnet_of_validateSingleAttestation_accept
    -- The single attestation passes gossip validation on `subnetId`.
    (accepted : validateSingleAttestation config checks seen store statuses electra attestation
      currentTimeMs subnetId = .ok .accept) :
    -- The voted block's state, advanced to the start of the target epoch when earlier, is `state`.
    ∃ state, store.blockStateAtEpoch config checks attestation.data.beaconBlockRoot
        attestation.data.target.epoch = .ok state ∧
      -- The committee index is below the count of `state` at the target epoch.
      attestation.committeeIndex < getCommitteeCountPerSlot state attestation.data.target.epoch ∧
      -- With that count, the subnet of the committee is `subnetId`, the subnet of the topic.
      computeSubnetForAttestation preset config
        (getCommitteeCountPerSlot state attestation.data.target.epoch)
        attestation.data.slot attestation.committeeIndex = .ok subnetId := by
  unfold validateSingleAttestation at accepted
  by_cases hseen : (attestation.data.target.epoch, attestation.attesterIndex) ∈
      seen.attestationValidatorEpochs
  · simp [hseen, ignoreUnless, ValidationResult.andThenM, pure, Except.pure] at accepted
  · simp only [hseen, List.contains_eq_mem, decide_false, Bool.not_false, ignoreUnless, ↓reduceIte,
      ValidationResult.andThenM] at accepted
    cases hd : dataIndexOutcome fork attestation.data.index "attestation data index is non-zero"
        "attestation data index must be 0 or 1" with
    | ignore _ | reject _ => simp [hd, pure, Except.pure] at accepted
    | accept =>
      simp only [hd] at accepted
      cases hv : votedBlockOutcome store attestation.data.beaconBlockRoot with
      | ignore _ | reject _ => simp [hv, pure, Except.pure] at accepted
      | accept =>
        simp only [hv, bind, Except.bind] at accepted
        cases hc : voteTimeOutcome config store attestation.data.slot currentTimeMs
            "attestation slot is from a future slot"
            "attestation epoch is not current or previous epoch" with
        | error => simp [hc] at accepted
        | ok time =>
          simp only [hc] at accepted
          cases time with
          | ignore _ | reject _ => simp [pure, Except.pure] at accepted
          | accept =>
            by_cases hep : attestation.data.target.epoch =
                computeEpochAtSlot preset attestation.data.slot
            · have hb : (attestation.data.target.epoch ==
                  computeEpochAtSlot preset attestation.data.slot) = true := by simp [hep]
              simp only [hb, rejectUnless, ↓reduceIte] at accepted
              cases head : store.blockStateAtEpoch config checks attestation.data.beaconBlockRoot
                  attestation.data.target.epoch with
              | error => simp [head] at accepted
              | ok state =>
                simp only [head] at accepted
                by_cases hidx : attestation.committeeIndex <
                    getCommitteeCountPerSlot state attestation.data.target.epoch
                · simp only [hidx] at accepted
                  cases hsub : computeSubnetForAttestation preset config
                      (getCommitteeCountPerSlot state attestation.data.target.epoch)
                      attestation.data.slot attestation.committeeIndex with
                  | error => simp [hsub, Except.mapError] at accepted
                  | ok subnet =>
                    simp only [hsub, Except.mapError] at accepted
                    by_cases heq : subnet = subnetId
                    · exact ⟨state, rfl, hidx, heq ▸ hsub⟩
                    · simp [heq, pure, Except.pure] at accepted
                · simp [hidx, pure, Except.pure] at accepted
            · have hb : (attestation.data.target.epoch ==
                  computeEpochAtSlot preset attestation.data.slot) = false := by simp [hep]
              simp [hb, rejectUnless, pure, Except.pure] at accepted

end Single

/-! ## Attestations, before Electra -/

section Attestations

variable {early : fork < .pectra} {attestation : Attestation preset fork}
  {state : BeaconState preset fork} {subnet : SubnetID} {time ancestry : ValidationResult}
  {committee : Array ValidatorIndex} {attester : ValidatorIndex}
  {indexed : IndexedAttestation preset fork} {valid : Bool}

/-- The attester that a valid attestation records is the one that its checks read.

This holds once the target checkpoint state and the committee are computed. -/
theorem beaconAttestationAttester_eq
    (head : store.blockStateAtEpoch config checks attestation.data.beaconBlockRoot
      attestation.data.target.epoch = .ok state)
    (committeeOf : getBeaconCommittee state attestation.data.slot attestation.data.index =
      .ok committee) :
    beaconAttestationAttester config checks store attestation =
      .ok (firstAttester committee attestation.aggregationBits.bits) := by
  simp [beaconAttestationAttester, head, committeeOf, bind, Except.bind, pure, Except.pure,
    Except.mapError]

/-- The outcome of an attestation is its chain of checks, in order. -/
theorem validateBeaconAttestation_eq
    -- The voted block's state, advanced to the start of the target epoch when earlier, is `state`.
    (head : store.blockStateAtEpoch config checks attestation.data.beaconBlockRoot
      attestation.data.target.epoch = .ok state)
    -- With the count of `state` at the target epoch, the committee's subnet is `subnet`.
    (subnetOf : computeSubnetForAttestation preset config
      (getCommitteeCountPerSlot state attestation.data.target.epoch) attestation.data.slot
      attestation.data.index = .ok subnet)
    -- The checks of the clock on the slot of the vote give `time`.
    (clock : voteTimeOutcome config store attestation.data.slot currentTimeMs
      "attestation slot is from a future slot"
      "attestation epoch is not current or previous epoch" = .ok time)
    -- In `state` the committee at the slot and the index in the data is `committee`.
    (committeeOf : getBeaconCommittee state attestation.data.slot attestation.data.index =
      .ok committee)
    -- The member of `committee` whose bit is set first is `attester`.
    (attesterOf : firstAttester committee attestation.aggregationBits.bits = some attester)
    -- In `state` the indexed form of the attestation is `indexed`.
    (indexedOf : getIndexedAttestation state attestation = .ok indexed)
    -- In `state` the check of `indexed`, its signature included, gives `valid`.
    (signature : isValidIndexedAttestation config checks state indexed = .ok valid)
    -- The checks of the target and of the finalized checkpoint give `ancestry`.
    (ancestryOf : voteAncestryOutcome store attestation.data.beaconBlockRoot
      attestation.data.target = .ok ancestry) :
    -- The checks raise no error, and their outcome is the chain below.
    validateBeaconAttestation config checks seen store early attestation currentTimeMs subnetId =
      -- IGNORE unless the block voted for is known, and REJECT unless it passed validation.
      .ok ((votedBlockOutcome store attestation.data.beaconBlockRoot).andThen fun _ =>
        -- Then come the checks of the clock, which have their own lemmas.
        time.andThen fun _ =>
        -- REJECT unless the target epoch is the epoch of the slot.
        (rejectUnless (attestation.data.target.epoch ==
          computeEpochAtSlot preset attestation.data.slot)
          "attestation epoch does not match target epoch").andThen fun _ =>
        -- REJECT unless the index in the data is below the count of `state` at the target epoch.
        (rejectUnless (decide (attestation.data.index <
          getCommitteeCountPerSlot state attestation.data.target.epoch))
          "committee index out of range").andThen fun _ =>
        -- REJECT unless `subnet` is the subnet of the topic.
        (rejectUnless (subnet == subnetId) "attestation is for wrong subnet").andThen fun _ =>
        -- REJECT unless exactly one bit is set.
        (rejectUnless (attestation.aggregationBits.bits.count true == 1)
          "attestation is not unaggregated").andThen fun _ =>
        -- REJECT unless there is one bit for each member of the committee.
        (rejectUnless (attestation.aggregationBits.bits.size == committee.size)
          "aggregation bits length does not match committee size").andThen fun _ =>
        -- IGNORE when a valid attestation of `attester` for the target epoch was seen.
        (ignoreUnless (!seen.attestationValidatorEpochs.contains
          (attestation.data.target.epoch, attester))
          "already seen attestation for this epoch and validator").andThen fun _ =>
        -- REJECT unless the signature is valid.
        (rejectUnless valid "invalid attestation signature").andThen fun _ =>
        -- Then come the checks of the ancestors, which have their own lemmas.
        ancestry) := by
  unfold validateBeaconAttestation
  simp only [head, subnetOf, clock, committeeOf, attesterOf, indexedOf, signature,
    ancestryOf, bind, Except.bind, pure, Except.pure, Except.mapError, ignoreUnless_andThenM,
    ignoreUnless_andThen, rejectUnless_andThenM, rejectUnless_andThen]
  cases votedBlockOutcome store attestation.data.beaconBlockRoot <;> cases time <;>
    simp only [ValidationResult.andThenM, ValidationResult.andThen, pure, Except.pure,
      apply_ite (Except.ok (ε := ForkChoiceError))]

/-- An attestation is valid exactly when every check passes. -/
theorem validateBeaconAttestation_eq_accept
    -- The voted block's state, advanced to the start of the target epoch when earlier, is `state`.
    (head : store.blockStateAtEpoch config checks attestation.data.beaconBlockRoot
      attestation.data.target.epoch = .ok state)
    -- With the count of `state` at the target epoch, the committee's subnet is `subnet`.
    (subnetOf : computeSubnetForAttestation preset config
      (getCommitteeCountPerSlot state attestation.data.target.epoch) attestation.data.slot
      attestation.data.index = .ok subnet)
    -- The checks of the clock on the slot of the vote give `time`.
    (clock : voteTimeOutcome config store attestation.data.slot currentTimeMs
      "attestation slot is from a future slot"
      "attestation epoch is not current or previous epoch" = .ok time)
    -- In `state` the committee at the slot and the index in the data is `committee`.
    (committeeOf : getBeaconCommittee state attestation.data.slot attestation.data.index =
      .ok committee)
    -- The member of `committee` whose bit is set first is `attester`.
    (attesterOf : firstAttester committee attestation.aggregationBits.bits = some attester)
    -- In `state` the indexed form of the attestation is `indexed`.
    (indexedOf : getIndexedAttestation state attestation = .ok indexed)
    -- In `state` the check of `indexed`, its signature included, gives `valid`.
    (signature : isValidIndexedAttestation config checks state indexed = .ok valid)
    -- The checks of the target and of the finalized checkpoint give `ancestry`.
    (ancestryOf : voteAncestryOutcome store attestation.data.beaconBlockRoot
      attestation.data.target = .ok ancestry) :
    -- The attestation is accepted exactly when all the facts below hold.
    validateBeaconAttestation config checks seen store early attestation currentTimeMs subnetId =
        .ok accept ↔
      -- The store holds the block voted for.
      attestation.data.beaconBlockRoot ∈ store.blocks ∧
        -- The store holds the state of that block.
        attestation.data.beaconBlockRoot ∈ store.blockStates ∧
        -- The checks of the clock accept.
        time = accept ∧
        -- The target epoch is the epoch of the slot.
        attestation.data.target.epoch = computeEpochAtSlot preset attestation.data.slot ∧
        -- The index in the data is less than the count of `state` at the target epoch.
        attestation.data.index < getCommitteeCountPerSlot state attestation.data.target.epoch ∧
        -- The subnet `subnet` is the subnet of the topic.
        subnet = subnetId ∧
        -- The attestation sets exactly one bit.
        attestation.aggregationBits.bits.count true = 1 ∧
        -- It has one bit for each member of the committee.
        attestation.aggregationBits.bits.size = committee.size ∧
        -- No valid attestation of `attester` for the target epoch was seen.
        (attestation.data.target.epoch, attester) ∉ seen.attestationValidatorEpochs ∧
        -- The signature is valid.
        valid = true ∧
        -- The checks of the ancestors accept.
        ancestry = accept := by
  rw [validateBeaconAttestation_eq head subnetOf clock committeeOf attesterOf indexedOf
    signature ancestryOf]
  simp only [Except.ok.injEq, andThen_eq_accept, ignoreUnless_eq_accept, rejectUnless_eq_accept,
    votedBlockOutcome_eq_accept]
  simp
  grind

/-- Once its inputs are computed, an attestation is ignored in four cases. -/
theorem validateBeaconAttestation_ignored
    -- The voted block's state, advanced to the start of the target epoch when earlier, is `state`.
    (head : store.blockStateAtEpoch config checks attestation.data.beaconBlockRoot
      attestation.data.target.epoch = .ok state)
    -- With the count of `state` at the target epoch, the committee's subnet is `subnet`.
    (subnetOf : computeSubnetForAttestation preset config
      (getCommitteeCountPerSlot state attestation.data.target.epoch) attestation.data.slot
      attestation.data.index = .ok subnet)
    -- The checks of the clock on the slot of the vote give `time`.
    (clock : voteTimeOutcome config store attestation.data.slot currentTimeMs
      "attestation slot is from a future slot"
      "attestation epoch is not current or previous epoch" = .ok time)
    -- In `state` the committee at the slot and the index in the data is `committee`.
    (committeeOf : getBeaconCommittee state attestation.data.slot attestation.data.index =
      .ok committee)
    -- The member of `committee` whose bit is set first is `attester`.
    (attesterOf : firstAttester committee attestation.aggregationBits.bits = some attester)
    -- In `state` the indexed form of the attestation is `indexed`.
    (indexedOf : getIndexedAttestation state attestation = .ok indexed)
    -- In `state` the check of `indexed`, its signature included, gives `valid`.
    (signature : isValidIndexedAttestation config checks state indexed = .ok valid)
    -- The checks of the target and of the finalized checkpoint give `ancestry`.
    (ancestryOf : voteAncestryOutcome store attestation.data.beaconBlockRoot
      attestation.data.target = .ok ancestry) :
    -- The attestation is ignored, for some reason, exactly when a case below holds.
    (∃ reason, validateBeaconAttestation config checks seen store early attestation
        currentTimeMs subnetId = .ok (.ignore reason)) ↔
      -- Case 1: the store does not hold the block voted for.
      attestation.data.beaconBlockRoot ∉ store.blocks ∨
        -- Otherwise, the store holds the block voted for.
        attestation.data.beaconBlockRoot ∈ store.blocks ∧
        -- The store holds the state of that block.
        attestation.data.beaconBlockRoot ∈ store.blockStates ∧
        -- Case 2: the checks of the clock ignore it.
        ((∃ reason, time = .ignore reason) ∨
          -- Otherwise, the checks of the clock accept.
          time = accept ∧
          -- The target epoch is the epoch of the slot.
          attestation.data.target.epoch = computeEpochAtSlot preset attestation.data.slot ∧
          -- The index in the data is less than the count of `state` at the target epoch.
          attestation.data.index < getCommitteeCountPerSlot state attestation.data.target.epoch ∧
          -- The subnet `subnet` is the subnet of the topic.
          subnet = subnetId ∧
          -- The attestation sets exactly one bit.
          attestation.aggregationBits.bits.count true = 1 ∧
          -- It has one bit for each member of the committee.
          attestation.aggregationBits.bits.size = committee.size ∧
          -- Case 3: a valid attestation of `attester` for the target epoch was seen.
          ((attestation.data.target.epoch, attester) ∈ seen.attestationValidatorEpochs ∨
            -- Otherwise, the signature is valid.
            valid = true ∧
            -- Case 4: the finalized checkpoint is not an ancestor of the block voted for.
            ∃ reason, ancestry = .ignore reason)) := by
  rw [validateBeaconAttestation_eq head subnetOf clock committeeOf attesterOf indexedOf
    signature ancestryOf]
  simp only [Except.ok.injEq, andThen_eq_ignore, ignoreUnless_eq_ignore, rejectUnless_ne_ignore,
    ignoreUnless_eq_accept, rejectUnless_eq_accept, votedBlockOutcome_eq_accept,
    votedBlockOutcome_eq_ignore]
  simp
  grind

/-- A valid attestation records its key, so the same attestation is then ignored. -/
theorem validateBeaconAttestation_recordAttestation
    -- The voted block's state, advanced to the start of the target epoch when earlier, is `state`.
    (head : store.blockStateAtEpoch config checks attestation.data.beaconBlockRoot
      attestation.data.target.epoch = .ok state)
    -- With the count of `state` at the target epoch, the committee's subnet is `subnet`.
    (subnetOf : computeSubnetForAttestation preset config
      (getCommitteeCountPerSlot state attestation.data.target.epoch) attestation.data.slot
      attestation.data.index = .ok subnet)
    -- The checks of the clock on the slot of the vote give `time`.
    (clock : voteTimeOutcome config store attestation.data.slot currentTimeMs
      "attestation slot is from a future slot"
      "attestation epoch is not current or previous epoch" = .ok time)
    -- In `state` the committee at the slot and the index in the data is `committee`.
    (committeeOf : getBeaconCommittee state attestation.data.slot attestation.data.index =
      .ok committee)
    -- The member of `committee` whose bit is set first is `attester`.
    (attesterOf : firstAttester committee attestation.aggregationBits.bits = some attester)
    -- In `state` the indexed form of the attestation is `indexed`.
    (indexedOf : getIndexedAttestation state attestation = .ok indexed)
    -- In `state` the check of `indexed`, its signature included, gives `valid`.
    (signature : isValidIndexedAttestation config checks state indexed = .ok valid)
    -- The checks of the target and of the finalized checkpoint give `ancestry`.
    (ancestryOf : voteAncestryOutcome store attestation.data.beaconBlockRoot
      attestation.data.target = .ok ancestry)
    -- The attestation is accepted with the keys `seen`, which the inputs above do not read.
    (accepted : validateBeaconAttestation config checks seen store early attestation
      currentTimeMs subnetId = .ok accept) :
    -- With its target epoch and `attester` recorded, the same attestation is then ignored.
    validateBeaconAttestation config checks
        (seen.recordAttestation attestation.data.target.epoch attester) store early attestation
        currentTimeMs subnetId =
      .ok (.ignore "already seen attestation for this epoch and validator") := by
  rw [validateBeaconAttestation_eq_accept head subnetOf clock committeeOf attesterOf
    indexedOf signature ancestryOf] at accepted
  rw [validateBeaconAttestation_eq head subnetOf clock committeeOf attesterOf indexedOf
    signature ancestryOf]
  obtain ⟨known, hasState, onTime, inEpoch, inRangeVoted, onSubnet, one, size, -, -, -⟩ :=
    accepted
  have epochMatches : (attestation.data.target.epoch ==
      computeEpochAtSlot preset attestation.data.slot) = true := beq_iff_eq.mpr inEpoch
  simp [votedBlockOutcome, known, hasState, onSubnet, onTime, epochMatches, inRangeVoted, one,
    size, Seen.recordAttestation]

/-- An attestation is rejected when its committee index is not below the count of a state.

That state is the voted block's state at the target epoch.

The rejection holds once the clock and target checks pass. -/
theorem validateBeaconAttestation_of_index_out_of_range
    -- The store holds the block voted for.
    (known : attestation.data.beaconBlockRoot ∈ store.blocks)
    -- The store holds the state of that block.
    (hasState : attestation.data.beaconBlockRoot ∈ store.blockStates)
    -- The checks of the clock accept.
    (clock : voteTimeOutcome config store attestation.data.slot currentTimeMs
      "attestation slot is from a future slot"
      "attestation epoch is not current or previous epoch" = .ok accept)
    -- The target epoch is the epoch of the slot.
    (epoch : attestation.data.target.epoch = computeEpochAtSlot preset attestation.data.slot)
    -- The voted block's state, advanced to the start of the target epoch when earlier, is `state`.
    (voted : store.blockStateAtEpoch config checks attestation.data.beaconBlockRoot
      attestation.data.target.epoch = .ok state)
    -- The index in the data is at least the count of `state` at the target epoch.
    (outOfRange : getCommitteeCountPerSlot state attestation.data.target.epoch ≤
      attestation.data.index) :
    -- The attestation is rejected for its committee index.
    validateBeaconAttestation config checks seen store early attestation currentTimeMs subnetId =
      .ok (.reject "committee index out of range") := by
  have notLt := UInt64.not_lt.mpr outOfRange
  have sameEpoch : (attestation.data.target.epoch ==
      computeEpochAtSlot preset attestation.data.slot) = true := by simp [epoch]
  have votedBlock : votedBlockOutcome store attestation.data.beaconBlockRoot = accept :=
    votedBlockOutcome_eq_accept.mpr ⟨known, hasState⟩
  simp [validateBeaconAttestation, votedBlock, clock, sameEpoch, voted, notLt, bind, Except.bind,
    pure, Except.pure, ValidationResult.andThenM, rejectUnless]

/-- An attestation is rejected on another subnet than the one that a state gives.

That state is the voted block's state at the target epoch.

The rejection holds once the clock and target checks pass. -/
theorem validateBeaconAttestation_of_wrong_subnet
    -- The store holds the block voted for.
    (known : attestation.data.beaconBlockRoot ∈ store.blocks)
    -- The store holds the state of that block.
    (hasState : attestation.data.beaconBlockRoot ∈ store.blockStates)
    -- The checks of the clock accept.
    (clock : voteTimeOutcome config store attestation.data.slot currentTimeMs
      "attestation slot is from a future slot"
      "attestation epoch is not current or previous epoch" = .ok accept)
    -- The target epoch is the epoch of the slot.
    (epoch : attestation.data.target.epoch = computeEpochAtSlot preset attestation.data.slot)
    -- The voted block's state, advanced to the start of the target epoch when earlier, is `state`.
    (voted : store.blockStateAtEpoch config checks attestation.data.beaconBlockRoot
      attestation.data.target.epoch = .ok state)
    -- The index in the data is less than the count of `state` at the target epoch.
    (inRange : attestation.data.index <
      getCommitteeCountPerSlot state attestation.data.target.epoch)
    -- With the count of `state` at the target epoch, the committee's subnet is `subnet`.
    (subnetOf : computeSubnetForAttestation preset config
      (getCommitteeCountPerSlot state attestation.data.target.epoch) attestation.data.slot
      attestation.data.index = .ok subnet)
    -- The subnet `subnet` is not the subnet of the topic.
    (wrong : subnet ≠ subnetId) :
    -- The attestation is rejected for its subnet.
    validateBeaconAttestation config checks seen store early attestation currentTimeMs subnetId =
      .ok (.reject "attestation is for wrong subnet") := by
  have sameEpoch : (attestation.data.target.epoch ==
      computeEpochAtSlot preset attestation.data.slot) = true := by simp [epoch]
  have votedBlock : votedBlockOutcome store attestation.data.beaconBlockRoot = accept :=
    votedBlockOutcome_eq_accept.mpr ⟨known, hasState⟩
  simp [validateBeaconAttestation, votedBlock, clock, sameEpoch, voted, inRange, subnetOf, wrong,
    bind, Except.bind, pure, Except.pure, Except.mapError, ValidationResult.andThenM,
    rejectUnless]

/-- An attestation is accepted only on the subnet that a state gives.

That state is the voted block's state at the target epoch.

Its committee index is then below the committee count of that state. -/
theorem subnet_of_validateBeaconAttestation_accept
    -- The attestation passes gossip validation on `subnetId`.
    (accepted : validateBeaconAttestation config checks seen store early attestation currentTimeMs
      subnetId = .ok .accept) :
    -- The voted block's state, advanced to the start of the target epoch when earlier, is `state`.
    ∃ state, store.blockStateAtEpoch config checks attestation.data.beaconBlockRoot
        attestation.data.target.epoch = .ok state ∧
      -- The committee index is below the count of `state` at the target epoch.
      attestation.data.index < getCommitteeCountPerSlot state attestation.data.target.epoch ∧
      -- With that count, the subnet of the committee is `subnetId`, the subnet of the topic.
      computeSubnetForAttestation preset config
        (getCommitteeCountPerSlot state attestation.data.target.epoch)
        attestation.data.slot attestation.data.index = .ok subnetId := by
  unfold validateBeaconAttestation at accepted
  cases hv : votedBlockOutcome store attestation.data.beaconBlockRoot with
  | ignore _ | reject _ => simp [hv, ValidationResult.andThenM, pure, Except.pure] at accepted
  | accept =>
    simp only [hv, ValidationResult.andThenM, bind, Except.bind] at accepted
    cases hc : voteTimeOutcome config store attestation.data.slot currentTimeMs
        "attestation slot is from a future slot"
        "attestation epoch is not current or previous epoch" with
    | error => simp [hc] at accepted
    | ok time =>
      simp only [hc] at accepted
      cases time with
      | ignore _ | reject _ => simp [pure, Except.pure] at accepted
      | accept =>
        by_cases hep : attestation.data.target.epoch =
            computeEpochAtSlot preset attestation.data.slot
        · have hb : (attestation.data.target.epoch ==
              computeEpochAtSlot preset attestation.data.slot) = true := by simp [hep]
          simp only [hb, rejectUnless, ↓reduceIte] at accepted
          cases head : store.blockStateAtEpoch config checks attestation.data.beaconBlockRoot
              attestation.data.target.epoch with
          | error => simp [head] at accepted
          | ok state =>
            simp only [head] at accepted
            by_cases hidx : attestation.data.index <
                getCommitteeCountPerSlot state attestation.data.target.epoch
            · simp only [hidx] at accepted
              cases hsub : computeSubnetForAttestation preset config
                  (getCommitteeCountPerSlot state attestation.data.target.epoch)
                  attestation.data.slot attestation.data.index with
              | error => simp [hsub, Except.mapError] at accepted
              | ok subnet =>
                simp only [hsub, Except.mapError] at accepted
                by_cases heq : subnet = subnetId
                · exact ⟨state, rfl, hidx, heq ▸ hsub⟩
                · simp [heq, pure, Except.pure] at accepted
            · simp [hidx, pure, Except.pure] at accepted
        · have hb : (attestation.data.target.epoch ==
              computeEpochAtSlot preset attestation.data.slot) = false := by simp [hep]
          simp [hb, rejectUnless, pure, Except.pure] at accepted

end Attestations

/-! ## Aggregates -/

section Aggregates

variable {signed : SignedAggregateAndProof preset fork} {index : CommitteeIndex} {root : Root}
  {state : BeaconState preset fork} {time ancestry : ValidationResult}
  {committee : Array ValidatorIndex} {participants : List ValidatorIndex}
  {aggregator : Validator} {selected byAggregator valid : Bool}
  {indexed : IndexedAttestation preset fork}

/-- Before Electra the committee of an aggregate is the index in its data. -/
theorem validateAggregateAndProof_of_lt_electra (early : ¬ .pectra ≤ fork) :
    validateAggregateAndProof config checks seen store statuses signed currentTimeMs =
      validateAggregateInCommittee config checks seen store statuses signed
        signed.message.aggregate.data.index currentTimeMs := by
  simp [validateAggregateAndProof, early]

/-- From Electra an aggregate whose data has a nonzero index is rejected first. -/
theorem validateAggregateAndProof_of_index_ne_zero (gloas : ¬ .glamsterdam ≤ fork)
    (electra : .pectra ≤ fork) (nonzero : signed.message.aggregate.data.index ≠ 0) :
    validateAggregateAndProof config checks seen store statuses signed currentTimeMs =
      .ok (.reject "aggregate data index is non-zero") := by
  simp [validateAggregateAndProof, dataIndexOutcome, isValidDataIndex, gloas, electra, nonzero,
    pure, Except.pure]

/-- From Gloas an aggregate whose data index is above 1 is rejected first. -/
theorem validateAggregateAndProof_of_gloas_index (gloas : .glamsterdam ≤ fork)
    (large : 1 < signed.message.aggregate.data.index) :
    validateAggregateAndProof config checks seen store statuses signed currentTimeMs =
      .ok (.reject "aggregate data index must be 0 or 1") := by
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) gloas
  have notSmall : ¬ signed.message.aggregate.data.index ≤ 1 := UInt64.not_le.mpr large
  simp [validateAggregateAndProof, dataIndexOutcome, isValidDataIndex, gloas, electra, notSmall,
    pure, Except.pure]

/-- From Electra an aggregate whose committee bits do not name exactly one committee is rejected.

That check comes right after the check of the index in its data. -/
theorem validateAggregateAndProof_of_not_one_committee (electra : .pectra ≤ fork)
    (validIndex : isValidDataIndex fork signed.message.aggregate.data.index = true)
    (notOne : ∀ index,
      getCommitteeIndices (signed.message.aggregate.committeeBits electra) ≠ [index]) :
    validateAggregateAndProof config checks seen store statuses signed currentTimeMs =
      .ok (.reject "aggregate committee bits must specify exactly one committee") := by
  -- The bits name no single committee, so `simp` takes the last branch of the match.
  simp only [validateAggregateAndProof, dataIndexOutcome, electra, validIndex, dite_true,
    rejectUnless_andThenM, ite_true]
  rfl

/-- From Electra the committee of an aggregate is the one that its committee bits name.

This holds when the index in its data is zero. -/
theorem validateAggregateAndProof_of_electra (electra : .pectra ≤ fork)
    (validIndex : isValidDataIndex fork signed.message.aggregate.data.index = true)
    (one : getCommitteeIndices (signed.message.aggregate.committeeBits electra) = [index]) :
    validateAggregateAndProof config checks seen store statuses signed currentTimeMs =
      validateAggregateInCommittee config checks seen store statuses signed index
        currentTimeMs := by
  simp [validateAggregateAndProof, dataIndexOutcome, electra, validIndex, one]

/-- The checks of an aggregate in its committee equal those that call the accessors. -/
theorem validateAggregateInCommittee_eq_accessors :
    -- The checks equal the chain below, errors included.
    validateAggregateInCommittee config checks seen store statuses signed index currentTimeMs =
      (do
        -- Name the message, its aggregate, the data and the bits of the aggregate.
        let proof := signed.message
        let aggregate := proof.aggregate
        let data := aggregate.data
        let bits := aggregate.aggregationBits.bits
        -- Compute the root of the data.
        let root ← (Serialization.Ssz.SszType.hashTreeRoot data).mapError .ssz
        -- Collect the bits of the valid aggregates seen for that root and the committee.
        let seenBits := seen.aggregateBitsFor (aggregateKey fork root index)
        -- IGNORE when one earlier bit list of the same length sets every bit the aggregate sets.
        (ignoreUnless (!isNonStrictSuperset seenBits bits.toList)
          "already seen aggregate for this data").andThenM fun _ =>
        -- IGNORE when a valid aggregate of the aggregator for the target epoch was seen.
        (ignoreUnless (!seen.aggregatorEpochs.contains (data.target.epoch, proof.aggregatorIndex))
          "already seen aggregate for this epoch and aggregator").andThenM fun _ =>
        -- IGNORE unless the block voted for is known, and REJECT unless it passed validation.
        (votedBlockOutcome store data.beaconBlockRoot).andThenM fun _ => do
        -- IGNORE unless the clock allows the slot of the vote.
        (← voteTimeOutcome config store data.slot currentTimeMs
          "aggregate slot is from a future slot"
          "aggregate epoch is not current or previous epoch").andThenM fun _ =>
        -- REJECT unless the target epoch is the epoch of the slot.
        (rejectUnless (data.target.epoch == computeEpochAtSlot preset data.slot)
          "attestation epoch does not match target epoch").andThenM fun _ => do
        -- Read the voted block's state, advanced to the start of the target epoch when earlier.
        let state ← store.blockStateAtEpoch config checks data.beaconBlockRoot data.target.epoch
        -- REJECT unless `index` is below the count of that state at the target epoch.
        (rejectUnless (index < getCommitteeCountPerSlot state data.target.epoch)
          "committee index out of range").andThenM fun _ => do
        -- Read the committee at the slot from that state, by its accessor.
        let committee ← (getBeaconCommittee state data.slot index).mapError .accessor
        -- REJECT unless there is one bit for each member of the committee.
        (rejectUnless (bits.size == committee.size)
          "aggregation bits length does not match committee size").andThenM fun _ => do
        -- Read the participants from that state, by their accessor.
        let participants ← (getAttestingIndices state aggregate).mapError .accessor
        -- REJECT unless the aggregate has one participant at least.
        (rejectUnless (!participants.isEmpty) "aggregate has no participants").andThenM fun _ =>
        -- REJECT unless the selection proof selects the aggregator, for the size of the committee.
        (rejectUnless (isAggregator committee.size proof.selectionProof)
          "validator is not selected as aggregator").andThenM fun _ =>
        -- REJECT unless the aggregator is a member of the committee.
        (rejectUnless (committee.contains proof.aggregatorIndex)
          "aggregator is not a member of the committee").andThenM fun _ => do
        -- Read the validator of the aggregator index.
        let aggregator ← (getValidator state proof.aggregatorIndex).mapError .accessor
        -- Check that the selection proof is the signature of the aggregator on the slot.
        let selected ← isValidSignatureAtEpoch config checks state DOMAIN_SELECTION_PROOF
          data.target.epoch data.slot aggregator.pubkey proof.selectionProof
        -- REJECT unless that check passes.
        (rejectUnless selected "invalid selection proof signature").andThenM fun _ => do
        -- Check that the aggregator signed the message.
        let signedByAggregator ← isValidSignatureAtEpoch config checks state
          DOMAIN_AGGREGATE_AND_PROOF data.target.epoch proof aggregator.pubkey signed.signature
        -- REJECT unless that check passes.
        (rejectUnless signedByAggregator "invalid aggregator signature").andThenM fun _ => do
        -- Read the indexed form from that state, by its accessor.
        let indexed ← (getIndexedAttestation state aggregate).mapError .accessor
        -- Check the indexed form, its signature included.
        let valid ← (isValidIndexedAttestation config checks state indexed).mapError .transition
        -- REJECT unless that check passes.
        (rejectUnless valid "invalid aggregate signature").andThenM fun _ =>
        -- End with the checks of the ancestors, then from Gloas of the payload.
        voteOutcome store statuses data) := by
  simp only [validateAggregateInCommittee, getIndexedAttestation]
  cases store.blockStateAtEpoch config checks signed.message.aggregate.data.beaconBlockRoot
      signed.message.aggregate.data.target.epoch with
  | error e => simp only [bind, Except.bind]
  | ok state =>
    simp only [bind, Except.bind]
    -- The checks of an aggregate cut its committee and its participants from one shuffle.
    cases shuffleOk : attesterShuffle state
        (computeEpochAtSlot preset signed.message.aggregate.data.slot) with
    -- Without the shuffle, the left side reads the committee and the participants alone.
    | error e =>
      simp only [Except.mapError]
      cases getAttestingIndices state signed.message.aggregate <;> rfl
    | ok pair =>
      obtain ⟨active, shuffled⟩ := pair
      -- With this shuffle, each read of the participants on the right equals the one on the left.
      simp only [Except.mapError, getAttestingIndices_of_attesterShuffle shuffleOk,
        getBeaconCommittee_eq_of_attesterShuffle shuffleOk]
      cases attestingIndicesOf signed.message.aggregate
          (getCommitteeCountPerSlot state
            (computeEpochAtSlot preset signed.message.aggregate.data.slot)) active shuffled <;>
        rfl

/-- An aggregate whose bits a valid aggregate for its data and committee covers is ignored.

This needs only the root of its data. -/
theorem validateAggregateInCommittee_of_covered
    (rootOf : Serialization.Ssz.SszType.hashTreeRoot signed.message.aggregate.data = .ok root)
    (covered : isNonStrictSuperset (seen.aggregateBitsFor (aggregateKey fork root index))
      signed.message.aggregate.aggregationBits.bits.toList = true) :
    validateAggregateInCommittee config checks seen store statuses signed index currentTimeMs =
      .ok (.ignore "already seen aggregate for this data") := by
  simp [validateAggregateInCommittee, rootOf, covered, bind, Except.bind, Except.mapError, pure,
    Except.pure]

/-- Before Electra the key of an aggregate holds the committee 0. -/
theorem aggregateKeyCommittee_of_lt_electra {aggregate : Attestation preset fork}
    (early : ¬ .pectra ≤ fork) : aggregateKeyCommittee aggregate = 0 := by
  simp [aggregateKeyCommittee, early]

/-- From Electra the key of an aggregate that names one committee holds that committee. -/
theorem aggregateKeyCommittee_of_electra {aggregate : Attestation preset fork}
    (electra : .pectra ≤ fork)
    (one : getCommitteeIndices (aggregate.committeeBits electra) = [index]) :
    aggregateKeyCommittee aggregate = index := by
  simp [aggregateKeyCommittee, electra, one]

/-- A valid aggregate records its bits, so the same aggregate in its committee is then ignored.

The key that it records holds the committee of the check, as the two lemmas before show. -/
theorem validateAggregateInCommittee_recordAggregateAndProof
    (rootOf : Serialization.Ssz.SszType.hashTreeRoot signed.message.aggregate.data = .ok root)
    (keyOf : aggregateKeyCommittee signed.message.aggregate =
      if .pectra ≤ fork then index else 0) :
    validateAggregateInCommittee config checks (seen.recordAggregateAndProof signed root) store
        statuses signed index currentTimeMs =
      .ok (.ignore "already seen aggregate for this data") := by
  apply validateAggregateInCommittee_of_covered rootOf
  apply isNonStrictSuperset_of_mem
  simp [Seen.aggregateBitsFor, Seen.recordAggregateAndProof, aggregateKey, keyOf]

/-- The outcome of an aggregate in its committee is its chain of checks, in order. -/
theorem validateAggregateInCommittee_eq
    -- The root of the data of the aggregate is `root`.
    (rootOf : Serialization.Ssz.SszType.hashTreeRoot signed.message.aggregate.data = .ok root)
    -- The voted block's state, advanced to the start of the target epoch when earlier, is `state`.
    (head : store.blockStateAtEpoch config checks signed.message.aggregate.data.beaconBlockRoot
      signed.message.aggregate.data.target.epoch = .ok state)
    -- The checks of the clock on the slot of the vote give `time`.
    (clock : voteTimeOutcome config store signed.message.aggregate.data.slot currentTimeMs
      "aggregate slot is from a future slot"
      "aggregate epoch is not current or previous epoch" = .ok time)
    -- In `state` the committee at the slot and the index `index` is `committee`.
    (committeeOf : getBeaconCommittee state signed.message.aggregate.data.slot index =
      .ok committee)
    -- In `state` the attesting indices of the aggregate are `participants`.
    (participantsOf : getAttestingIndices state signed.message.aggregate = .ok participants)
    -- In `state` the aggregator index names the validator `aggregator`.
    (found : state.validators.data[signed.message.aggregatorIndex.toNat]? = some aggregator)
    -- The check that `aggregator` signed the slot as the selection proof gives `selected`.
    (selectedOf : isValidSignatureAtEpoch config checks state DOMAIN_SELECTION_PROOF
      signed.message.aggregate.data.target.epoch signed.message.aggregate.data.slot
      aggregator.pubkey signed.message.selectionProof = .ok selected)
    -- The check that `aggregator` signed the message gives `byAggregator`.
    (signedOf : isValidSignatureAtEpoch config checks state DOMAIN_AGGREGATE_AND_PROOF
      signed.message.aggregate.data.target.epoch signed.message aggregator.pubkey
      signed.signature = .ok byAggregator)
    -- In `state` the indexed form of the aggregate is `indexed`.
    (indexedOf : getIndexedAttestation state signed.message.aggregate = .ok indexed)
    -- In `state` the check of `indexed`, its signature included, gives `valid`.
    (signature : isValidIndexedAttestation config checks state indexed = .ok valid)
    -- The checks of the ancestors, then from Gloas of the payload, give `ancestry`.
    (ancestryOf : voteOutcome store statuses signed.message.aggregate.data = .ok ancestry) :
    -- The checks raise no error, and their outcome is the chain below.
    validateAggregateInCommittee config checks seen store statuses signed index currentTimeMs =
      -- IGNORE when a valid aggregate of the same data and committee sets each bit this one sets.
      .ok ((ignoreUnless
          (!isNonStrictSuperset (seen.aggregateBitsFor (aggregateKey fork root index))
            signed.message.aggregate.aggregationBits.bits.toList)
          "already seen aggregate for this data").andThen fun _ =>
        -- IGNORE when a valid aggregate of the aggregator for the target epoch was seen.
        (ignoreUnless (!seen.aggregatorEpochs.contains
          (signed.message.aggregate.data.target.epoch, signed.message.aggregatorIndex))
          "already seen aggregate for this epoch and aggregator").andThen fun _ =>
        -- IGNORE unless the block voted for is known, and REJECT unless it passed validation.
        (votedBlockOutcome store signed.message.aggregate.data.beaconBlockRoot).andThen fun _ =>
        -- Then come the checks of the clock, which have their own lemmas.
        time.andThen fun _ =>
        -- REJECT unless the target epoch is the epoch of the slot.
        (rejectUnless (signed.message.aggregate.data.target.epoch ==
          computeEpochAtSlot preset signed.message.aggregate.data.slot)
          "attestation epoch does not match target epoch").andThen fun _ =>
        -- REJECT unless `index` is below the count of `state` at the target epoch.
        (rejectUnless (decide (index <
          getCommitteeCountPerSlot state signed.message.aggregate.data.target.epoch))
          "committee index out of range").andThen fun _ =>
        -- REJECT unless there is one bit for each member of the committee.
        (rejectUnless (signed.message.aggregate.aggregationBits.bits.size == committee.size)
          "aggregation bits length does not match committee size").andThen fun _ =>
        -- REJECT unless the aggregate has one participant at least.
        (rejectUnless (!participants.isEmpty) "aggregate has no participants").andThen fun _ =>
        -- REJECT unless the selection proof selects the aggregator, for the size of the committee.
        (rejectUnless (isAggregator committee.size signed.message.selectionProof)
          "validator is not selected as aggregator").andThen fun _ =>
        -- REJECT unless the aggregator is a member of the committee.
        (rejectUnless (committee.contains signed.message.aggregatorIndex)
          "aggregator is not a member of the committee").andThen fun _ =>
        -- REJECT unless the selection proof is a valid signature.
        (rejectUnless selected "invalid selection proof signature").andThen fun _ =>
        -- REJECT unless the signature of the aggregator is valid.
        (rejectUnless byAggregator "invalid aggregator signature").andThen fun _ =>
        -- REJECT unless the aggregate signature is valid.
        (rejectUnless valid "invalid aggregate signature").andThen fun _ =>
        -- Then come the checks of the ancestors and the payload, which have their own lemmas.
        ancestry) := by
  rw [validateAggregateInCommittee_eq_accessors]
  simp only [rootOf, head, clock, committeeOf, participantsOf, getValidator, found,
    selectedOf, signedOf, indexedOf, signature, ancestryOf, bind, Except.bind, pure, Except.pure,
    Except.mapError, ignoreUnless_andThenM, ignoreUnless_andThen, rejectUnless_andThenM,
    rejectUnless_andThen,
    apply_ite (Except.ok (ε := ForkChoiceError))]
  cases votedBlockOutcome store signed.message.aggregate.data.beaconBlockRoot <;> cases time <;>
    simp only [ValidationResult.andThenM, ValidationResult.andThen, pure, Except.pure,
      apply_ite (Except.ok (ε := ForkChoiceError))]

/-- An aggregate in its committee is valid exactly when every check passes. -/
theorem validateAggregateInCommittee_eq_accept
    -- The root of the data of the aggregate is `root`.
    (rootOf : Serialization.Ssz.SszType.hashTreeRoot signed.message.aggregate.data = .ok root)
    -- The voted block's state, advanced to the start of the target epoch when earlier, is `state`.
    (head : store.blockStateAtEpoch config checks signed.message.aggregate.data.beaconBlockRoot
      signed.message.aggregate.data.target.epoch = .ok state)
    -- The checks of the clock on the slot of the vote give `time`.
    (clock : voteTimeOutcome config store signed.message.aggregate.data.slot currentTimeMs
      "aggregate slot is from a future slot"
      "aggregate epoch is not current or previous epoch" = .ok time)
    -- In `state` the committee at the slot and the index `index` is `committee`.
    (committeeOf : getBeaconCommittee state signed.message.aggregate.data.slot index =
      .ok committee)
    -- In `state` the attesting indices of the aggregate are `participants`.
    (participantsOf : getAttestingIndices state signed.message.aggregate = .ok participants)
    -- In `state` the aggregator index names the validator `aggregator`.
    (found : state.validators.data[signed.message.aggregatorIndex.toNat]? = some aggregator)
    -- The check that `aggregator` signed the slot as the selection proof gives `selected`.
    (selectedOf : isValidSignatureAtEpoch config checks state DOMAIN_SELECTION_PROOF
      signed.message.aggregate.data.target.epoch signed.message.aggregate.data.slot
      aggregator.pubkey signed.message.selectionProof = .ok selected)
    -- The check that `aggregator` signed the message gives `byAggregator`.
    (signedOf : isValidSignatureAtEpoch config checks state DOMAIN_AGGREGATE_AND_PROOF
      signed.message.aggregate.data.target.epoch signed.message aggregator.pubkey
      signed.signature = .ok byAggregator)
    -- In `state` the indexed form of the aggregate is `indexed`.
    (indexedOf : getIndexedAttestation state signed.message.aggregate = .ok indexed)
    -- In `state` the check of `indexed`, its signature included, gives `valid`.
    (signature : isValidIndexedAttestation config checks state indexed = .ok valid)
    -- The checks of the ancestors, then from Gloas of the payload, give `ancestry`.
    (ancestryOf : voteOutcome store statuses signed.message.aggregate.data = .ok ancestry) :
    -- The aggregate is accepted exactly when all the facts below hold.
    validateAggregateInCommittee config checks seen store statuses signed index currentTimeMs =
        .ok accept ↔
      -- No valid aggregate of the same data and committee sets every bit that it sets.
      isNonStrictSuperset (seen.aggregateBitsFor (aggregateKey fork root index))
          signed.message.aggregate.aggregationBits.bits.toList = false ∧
        -- No valid aggregate of the aggregator for the target epoch was seen.
        (signed.message.aggregate.data.target.epoch, signed.message.aggregatorIndex) ∉
          seen.aggregatorEpochs ∧
        -- The store holds the block voted for.
        signed.message.aggregate.data.beaconBlockRoot ∈ store.blocks ∧
        -- The store holds the state of that block.
        signed.message.aggregate.data.beaconBlockRoot ∈ store.blockStates ∧
        -- The checks of the clock accept.
        time = accept ∧
        -- The target epoch is the epoch of the slot.
        signed.message.aggregate.data.target.epoch =
          computeEpochAtSlot preset signed.message.aggregate.data.slot ∧
        -- The index `index` is less than the count of `state` at the target epoch.
        index < getCommitteeCountPerSlot state signed.message.aggregate.data.target.epoch ∧
        -- There is one bit for each member of the committee.
        signed.message.aggregate.aggregationBits.bits.size = committee.size ∧
        -- The aggregate has one participant at least.
        participants ≠ [] ∧
        -- The selection proof selects the aggregator, for the size of the committee.
        isAggregator committee.size signed.message.selectionProof = true ∧
        -- The aggregator is a member of the committee.
        signed.message.aggregatorIndex ∈ committee ∧
        -- The selection proof is a valid signature.
        selected = true ∧
        -- The signature of the aggregator is valid.
        byAggregator = true ∧
        -- The aggregate signature is valid.
        valid = true ∧
        -- The checks of the ancestors and the payload accept.
        ancestry = accept := by
  rw [validateAggregateInCommittee_eq rootOf head clock committeeOf participantsOf
    found selectedOf signedOf indexedOf signature ancestryOf]
  simp only [Except.ok.injEq, andThen_eq_accept, ignoreUnless_eq_accept, rejectUnless_eq_accept,
    votedBlockOutcome_eq_accept]
  simp
  grind

/-- Five checks of the attestation step that an aggregate passes in a committee at a state.

When gossip accepts, they hold at the state of the voted block, advanced to the target epoch.

It advances that state only when the block is earlier than the start of that epoch. -/
structure AggregateChecksPass (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (aggregate : Attestation preset fork)
    (index : CommitteeIndex) : Prop where
  /-- The target is the epoch of the slot. -/
  slotEpoch : aggregate.data.target.epoch = computeEpochAtSlot preset aggregate.data.slot
  /-- The committee index is below the count of committees in each slot of the target epoch. -/
  inRange : index < getCommitteeCountPerSlot state aggregate.data.target.epoch
  /-- The committee has a value, and the bits have one bit per member. -/
  sized : ∃ committee, getBeaconCommittee state aggregate.data.slot index = .ok committee ∧
    aggregate.aggregationBits.bits.size = committee.size
  /-- The aggregate has an attester. -/
  attested : ∃ participants, getAttestingIndices state aggregate = .ok participants ∧
    participants ≠ []
  /-- The indexed form passes the indexed check. -/
  valid : ∃ indexed, getIndexedAttestation state aggregate = .ok indexed ∧
    isValidIndexedAttestation config checks state indexed = .ok true

/-- An aggregate that gossip accepts in a committee passes those checks there.

The selection proof also passes the aggregator test for the size of the committee. -/
theorem AggregateChecksPass.of_accept
    -- Gossip accepts the signed aggregate in the committee `index`.
    (accepted : validateAggregateInCommittee config checks seen store statuses signed index
      currentTimeMs = .ok .accept) :
    -- Gossip reads the state `state` for the vote.
    ∃ state, store.blockStateAtEpoch config checks signed.message.aggregate.data.beaconBlockRoot
        signed.message.aggregate.data.target.epoch = .ok state ∧
      -- The aggregate passes the checks there.
      AggregateChecksPass config checks state signed.message.aggregate index ∧
      -- The selection proof selects the aggregator, for the size of the committee.
      ∀ committee,
        getBeaconCommittee state signed.message.aggregate.data.slot index = .ok committee →
        isAggregator committee.size signed.message.selectionProof = true := by
  rw [validateAggregateInCommittee_eq_accessors] at accepted
  -- Each check of the chain accepts, and each value that it reads is computed.
  obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨epochOk, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨state, stateOk, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨inRange, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨committee, committeeOk, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨sizedOk, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨participants, participantsOk, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨nonempty, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨selects, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨indexed, indexedOk, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨valid, validOk, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨validTrue, -⟩ := andThenM_eq_ok_accept.mp accepted
  simp only [rejectUnless_eq_accept, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true',
    List.isEmpty_eq_false_iff] at epochOk inRange sizedOk nonempty selects validTrue
  refine ⟨state, stateOk, ⟨epochOk, inRange, ⟨committee, mapError_ok_iff.mp committeeOk, sizedOk⟩,
    ⟨participants, mapError_ok_iff.mp participantsOk, nonempty⟩,
    ⟨indexed, mapError_ok_iff.mp indexedOk, ?_⟩⟩, fun other otherOk => ?_⟩
  · rw [← validTrue]
    exact mapError_ok_iff.mp validOk
  · rw [mapError_ok_iff.mp committeeOk, Except.ok.injEq] at otherOk
    exact otherOk ▸ selects

/-- An aggregate that gossip accepts in a committee passed the last checks of its vote. -/
theorem voteOutcome_of_validateAggregateInCommittee
    -- Gossip accepts the aggregate in the committee `index`.
    (accepted : validateAggregateInCommittee config checks seen store statuses signed index
      currentTimeMs = .ok .accept) :
    -- The checks of the ancestors, then from Gloas of the payload, accept.
    voteOutcome store statuses signed.message.aggregate.data = .ok .accept := by
  rw [validateAggregateInCommittee_eq_accessors] at accepted
  -- Each read gives a value and each check accepts, down to the last one.
  simp only [bind_ok_iff, andThenM_eq_ok_accept] at accepted
  repeat obtain ⟨_, accepted⟩ := accepted
  exact accepted

/-- From Electra, gossip accepts an aggregate exactly when it names one committee and passes there.

Its data index must also be allowed for the fork. -/
theorem validateAggregateAndProof_eq_accept_iff_of_electra (electra : .pectra ≤ fork) :
    validateAggregateAndProof config checks seen store statuses signed currentTimeMs =
        .ok .accept ↔
      isValidDataIndex fork signed.message.aggregate.data.index = true ∧
        ∃ index, getCommitteeIndices (signed.message.aggregate.committeeBits electra) = [index] ∧
          validateAggregateInCommittee config checks seen store statuses signed index
            currentTimeMs = .ok .accept := by
  refine ⟨fun accepted => ?_, fun ⟨validIndex, _, one, accepted⟩ => ?_⟩
  · -- Each other branch of the dispatch rejects.
    by_cases validIndex : isValidDataIndex fork signed.message.aggregate.data.index = true
    · refine ⟨validIndex, ?_⟩
      by_cases one : ∃ index,
          getCommitteeIndices (signed.message.aggregate.committeeBits electra) = [index]
      · obtain ⟨index, one⟩ := one
        exact ⟨index, one, (validateAggregateAndProof_of_electra electra validIndex one) ▸ accepted⟩
      · rw [validateAggregateAndProof_of_not_one_committee electra validIndex
          (fun index named => one ⟨index, named⟩)] at accepted
        cases accepted
    · by_cases gloas : .glamsterdam ≤ fork
      · rw [isValidDataIndex_of_gloas gloas, UInt64.not_le] at validIndex
        rw [validateAggregateAndProof_of_gloas_index gloas validIndex] at accepted
        cases accepted
      · rw [isValidDataIndex_of_lt_gloas gloas] at validIndex
        rw [validateAggregateAndProof_of_index_ne_zero gloas electra validIndex] at accepted
        cases accepted
  · rw [validateAggregateAndProof_of_electra electra validIndex one, accepted]

/-- At every fork, an aggregate that gossip accepts has the epoch of its slot as its target. -/
theorem slotEpoch_of_validateAggregateAndProof_eq_accept
    (accepted : validateAggregateAndProof config checks seen store statuses signed currentTimeMs =
      .ok .accept) :
    signed.message.aggregate.data.target.epoch =
      computeEpochAtSlot preset signed.message.aggregate.data.slot := by
  by_cases electra : .pectra ≤ fork
  · -- From Electra gossip checks the aggregate in the one committee that its bits name.
    obtain ⟨-, index, -, inCommittee⟩ :=
      (validateAggregateAndProof_eq_accept_iff_of_electra electra).mp accepted
    obtain ⟨_, -, pass, -⟩ := AggregateChecksPass.of_accept inCommittee
    exact pass.slotEpoch
  · -- Before Electra it checks the aggregate in the committee of its data index.
    rw [validateAggregateAndProof_of_lt_electra electra] at accepted
    obtain ⟨_, -, pass, -⟩ := AggregateChecksPass.of_accept accepted
    exact pass.slotEpoch

/-- Once its inputs are computed, an aggregate in its committee is ignored in five cases. -/
theorem validateAggregateInCommittee_ignored
    -- The root of the data of the aggregate is `root`.
    (rootOf : Serialization.Ssz.SszType.hashTreeRoot signed.message.aggregate.data = .ok root)
    -- The voted block's state, advanced to the start of the target epoch when earlier, is `state`.
    (head : store.blockStateAtEpoch config checks signed.message.aggregate.data.beaconBlockRoot
      signed.message.aggregate.data.target.epoch = .ok state)
    -- The checks of the clock on the slot of the vote give `time`.
    (clock : voteTimeOutcome config store signed.message.aggregate.data.slot currentTimeMs
      "aggregate slot is from a future slot"
      "aggregate epoch is not current or previous epoch" = .ok time)
    -- In `state` the committee at the slot and the index `index` is `committee`.
    (committeeOf : getBeaconCommittee state signed.message.aggregate.data.slot index =
      .ok committee)
    -- In `state` the attesting indices of the aggregate are `participants`.
    (participantsOf : getAttestingIndices state signed.message.aggregate = .ok participants)
    -- In `state` the aggregator index names the validator `aggregator`.
    (found : state.validators.data[signed.message.aggregatorIndex.toNat]? = some aggregator)
    -- The check that `aggregator` signed the slot as the selection proof gives `selected`.
    (selectedOf : isValidSignatureAtEpoch config checks state DOMAIN_SELECTION_PROOF
      signed.message.aggregate.data.target.epoch signed.message.aggregate.data.slot
      aggregator.pubkey signed.message.selectionProof = .ok selected)
    -- The check that `aggregator` signed the message gives `byAggregator`.
    (signedOf : isValidSignatureAtEpoch config checks state DOMAIN_AGGREGATE_AND_PROOF
      signed.message.aggregate.data.target.epoch signed.message aggregator.pubkey
      signed.signature = .ok byAggregator)
    -- In `state` the indexed form of the aggregate is `indexed`.
    (indexedOf : getIndexedAttestation state signed.message.aggregate = .ok indexed)
    -- In `state` the check of `indexed`, its signature included, gives `valid`.
    (signature : isValidIndexedAttestation config checks state indexed = .ok valid)
    -- The checks of the ancestors, then from Gloas of the payload, give `ancestry`.
    (ancestryOf : voteOutcome store statuses signed.message.aggregate.data = .ok ancestry) :
    -- The aggregate is ignored, for some reason, exactly when a case below holds.
    (∃ reason, validateAggregateInCommittee config checks seen store statuses signed index
        currentTimeMs = .ok (.ignore reason)) ↔
      -- Case 1: a valid aggregate of the same data and committee sets every bit that it sets.
      isNonStrictSuperset (seen.aggregateBitsFor (aggregateKey fork root index))
          signed.message.aggregate.aggregationBits.bits.toList = true ∨
        -- Case 2: a valid aggregate of the aggregator for the target epoch was seen.
        (signed.message.aggregate.data.target.epoch, signed.message.aggregatorIndex) ∈
          seen.aggregatorEpochs ∨
        -- Case 3: the store does not hold the block voted for.
        signed.message.aggregate.data.beaconBlockRoot ∉ store.blocks ∨
        -- Otherwise, the store holds the state of the block voted for.
        signed.message.aggregate.data.beaconBlockRoot ∈ store.blockStates ∧
        -- Case 4: the checks of the clock ignore it.
        ((∃ reason, time = .ignore reason) ∨
          -- Otherwise, the checks of the clock accept.
          time = accept ∧
          -- The target epoch is the epoch of the slot.
          signed.message.aggregate.data.target.epoch =
            computeEpochAtSlot preset signed.message.aggregate.data.slot ∧
          -- The index `index` is less than the count of `state` at the target epoch.
          index < getCommitteeCountPerSlot state signed.message.aggregate.data.target.epoch ∧
          -- There is one bit for each member of the committee.
          signed.message.aggregate.aggregationBits.bits.size = committee.size ∧
          -- The aggregate has one participant at least.
          participants ≠ [] ∧
          -- The selection proof selects the aggregator, for the size of the committee.
          isAggregator committee.size signed.message.selectionProof = true ∧
          -- The aggregator is a member of the committee.
          signed.message.aggregatorIndex ∈ committee ∧
          -- The selection proof is a valid signature.
          selected = true ∧
          -- The signature of the aggregator is valid.
          byAggregator = true ∧
          -- The aggregate signature is valid.
          valid = true ∧
          -- Case 5: the checks of the ancestors or, from Gloas, of the payload ignore it.
          ∃ reason, ancestry = .ignore reason) := by
  rw [validateAggregateInCommittee_eq rootOf head clock committeeOf participantsOf
    found selectedOf signedOf indexedOf signature ancestryOf]
  simp only [Except.ok.injEq, andThen_eq_ignore, ignoreUnless_eq_ignore, rejectUnless_ne_ignore,
    ignoreUnless_eq_accept, rejectUnless_eq_accept, votedBlockOutcome_eq_accept,
    votedBlockOutcome_eq_ignore]
  cases time <;> cases ancestry <;> simp <;> grind

/-- An aggregate is rejected when its committee index is not below the count of a state.

That state is the voted block's state at the target epoch.

The rejection holds once the clock and target checks pass. -/
theorem validateAggregateInCommittee_of_index_out_of_range
    -- The root of the data of the aggregate is `root`.
    (rootOf : Serialization.Ssz.SszType.hashTreeRoot signed.message.aggregate.data = .ok root)
    -- No valid aggregate of the same data and committee sets every bit that it sets.
    (uncovered : isNonStrictSuperset (seen.aggregateBitsFor (aggregateKey fork root index))
      signed.message.aggregate.aggregationBits.bits.toList = false)
    -- No valid aggregate of the aggregator for the target epoch was seen.
    (fresh : (signed.message.aggregate.data.target.epoch, signed.message.aggregatorIndex) ∉
      seen.aggregatorEpochs)
    -- The store holds the block voted for.
    (known : signed.message.aggregate.data.beaconBlockRoot ∈ store.blocks)
    -- The store holds the state of that block.
    (hasState : signed.message.aggregate.data.beaconBlockRoot ∈ store.blockStates)
    -- The checks of the clock accept.
    (clock : voteTimeOutcome config store signed.message.aggregate.data.slot currentTimeMs
      "aggregate slot is from a future slot"
      "aggregate epoch is not current or previous epoch" = .ok accept)
    -- The target epoch is the epoch of the slot.
    (epoch : signed.message.aggregate.data.target.epoch =
      computeEpochAtSlot preset signed.message.aggregate.data.slot)
    -- The voted block's state, advanced to the start of the target epoch when earlier, is `state`.
    (voted : store.blockStateAtEpoch config checks signed.message.aggregate.data.beaconBlockRoot
      signed.message.aggregate.data.target.epoch = .ok state)
    -- The index `index` is at least the count of `state` at the target epoch.
    (outOfRange : getCommitteeCountPerSlot state signed.message.aggregate.data.target.epoch ≤
      index) :
    -- The aggregate is rejected for its committee index.
    validateAggregateInCommittee config checks seen store statuses signed index currentTimeMs =
      .ok (.reject "committee index out of range") := by
  have notLt := UInt64.not_lt.mpr outOfRange
  have sameEpoch : (signed.message.aggregate.data.target.epoch ==
      computeEpochAtSlot preset signed.message.aggregate.data.slot) = true := by simp [epoch]
  have votedBlock :
      votedBlockOutcome store signed.message.aggregate.data.beaconBlockRoot = accept :=
    votedBlockOutcome_eq_accept.mpr ⟨known, hasState⟩
  simp [validateAggregateInCommittee, votedBlock, rootOf, uncovered, fresh, clock, sameEpoch,
    voted, notLt, bind, Except.bind, pure, Except.pure, Except.mapError, ValidationResult.andThenM,
    ignoreUnless, rejectUnless]

end Aggregates

/-! ## The committee of the vote's epoch

The attestation and aggregate checks read the committee from the voted block's state.

That state is advanced to the start of the vote's target epoch.

So the committee is the committee of the vote's epoch, not the stale one at the head.
-/

section TargetEpoch

variable {root : Root} {epoch : Epoch} {state : BeaconState preset fork} {start : Slot}

/-- A block's state advanced this way is at the start of the epoch, or later.

So its committee is the committee of that epoch, not of an earlier one.

A block's own state is not advanced this far, so it could give an earlier committee. -/
theorem blockStateAtEpoch_start_le_slot
    (startOf : computeStartSlotAtEpoch preset epoch = .ok start)
    (stateOf : store.blockStateAtEpoch config checks root epoch = .ok state) :
    start ≤ state.slot := by
  rw [Store.blockStateAtEpoch] at stateOf
  cases baseOf : store.blockState root with
  | error e => rw [baseOf] at stateOf; simp [bind, Except.bind] at stateOf
  | ok base =>
    rw [baseOf] at stateOf
    simp only [bind, Except.bind, startOf, Except.mapError] at stateOf
    split at stateOf
    · -- The block is behind the epoch start, so its state is advanced to the epoch start.
      have advanced : processSlots config checks base start = .ok state :=
        mapError_ok_iff.mp stateOf
      have reached : state.slot.toNat = start.toNat :=
        congrArg UInt64.toNat (processSlots_slot advanced).2
      rw [UInt64.le_iff_toNat_le]; omega
    · -- The block is already at the epoch start or later, so its state is kept.
      rename_i nlt
      have hbase : base = state := by injection stateOf
      exact hbase ▸ UInt64.not_lt.mp nlt

end TargetEpoch

end EthLib.Consensus
