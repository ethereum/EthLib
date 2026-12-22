module

public import EthLib.Consensus.Gossip.Sidecar
public import EthLib.Consensus.Proofs.DataAvailability.ColumnShape
public import EthLib.Networking.Proofs.Gossip.Validation

/-!
# Proofs: the outcomes of the sidecar topics

Which blob, column and partial column sidecars each gossip topic accepts, ignores and rejects.

Each outcome follows from the chain of checks of the topic, once its fallible steps are computed.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Cryptography.Kzg Networking.Gossip Networking.Gossip.ValidationResult

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {setup : TrustedSetup} {seen : Seen} {store : Store preset fork}
  {currentTimeMs subnetId : UInt64}

/-! ## Limits and keys -/

/-- A check that branches on a condition continues each branch with the same next checks. -/
theorem ite_andThen {condition : Prop} [Decidable condition] {first second : ValidationResult}
    {next : Unit → ValidationResult} :
    (if condition then first else second).andThen next =
      if condition then first.andThen next else second.andThen next := by
  split <;> rfl

/-- At Deneb the mainnet limit is 6 blobs per block.

The Deneb beacon chain specification sets it, §Configs, Execution. -/
theorem maxBlobSidecarsPerBlock_mainnet_deneb :
    maxBlobSidecarsPerBlock Config.mainnet .dencun = 6 := by
  decide

/-- At Electra the mainnet limit is 9 blobs per block, so index 6 passes there only.

The Electra beacon chain specification sets 9, §Configs, Execution. -/
theorem maxBlobSidecarsPerBlock_mainnet_electra :
    maxBlobSidecarsPerBlock Config.mainnet .pectra = 9 := by
  decide

/-- Recording a blob sidecar leaves unseen a sidecar with another index. -/
theorem Seen.recordBlobSidecar_contains_of_index_ne {first second : BlobSidecar preset}
    (other : first.index ≠ second.index) :
    (seen.recordBlobSidecar first).blobSidecarTuples.contains (blobSidecarKey second) =
      seen.blobSidecarTuples.contains (blobSidecarKey second) := by
  simp [Seen.recordBlobSidecar, blobSidecarKey, Ne.symm other]

/-- Recording a column sidecar leaves unseen a sidecar with another index. -/
theorem Seen.recordDataColumnSidecar_contains_of_index_ne {before : fork < .glamsterdam}
    {first second : DataColumnSidecar preset fork} (other : first.index ≠ second.index) :
    (seen.recordDataColumnSidecar before first).dataColumnSidecarTuples.contains
        (dataColumnSidecarKey before second) =
      seen.dataColumnSidecarTuples.contains (dataColumnSidecarKey before second) := by
  simp [Seen.recordDataColumnSidecar, dataColumnSidecarKey, Ne.symm other]

/-! ## The signed header

A blob sidecar and a column sidecar share the checks of their signed header.

Before the header, each topic checks the seen keys, the shape or index, and the subnet.

The header checks form a chain.

The finalized ancestor, the proofs of the data and the expected proposer complete it.
-/

section Header

variable {noun signedNoun : String} {signed : SignedBeaconBlockHeader}
  {proofs : Unit → Except ForkChoiceError ValidationResult} {future : Bool}
  {finalizedSlot : Slot} {parent : BeaconBlock preset fork}
  {parentState state : BeaconState preset fork} {proposer : Validator} {valid : Bool}
  {finalizedBlock : Root} {checked : ValidationResult} {expected : ValidatorIndex}

/-- A header whose parent the node has not seen is ignored, after the clock checks. -/
theorem validateSidecarHeader_of_unknown_parent
    -- The clock check gives `future`, whether the slot of the header is a future slot.
    (clock : store.isFutureSlot config signed.message.slot currentTimeMs = .ok future)
    -- The finalized epoch starts at slot `finalizedSlot`.
    (start : computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok finalizedSlot)
    -- The store holds no block for the parent root of the header.
    (unknown : store.blocks[signed.message.parentRoot]? = none) :
    -- The outcome is the chain of checks below, in order.
    validateSidecarHeader config checks store noun signedNoun signed currentTimeMs proofs =
      -- Ignore it if its slot is a future slot.
      .ok ((ignoreUnless (!future) s!"{noun} is from a future slot").andThen fun _ =>
        -- Ignore it unless its slot is after `finalizedSlot`.
        (ignoreUnless (decide (finalizedSlot < signed.message.slot))
          s!"{noun} is not from a slot greater than the latest finalized slot").andThen fun _ =>
        -- Then it is ignored, since the store holds no parent block.
        .ignore s!"{noun}'s parent has not been seen") := by
  unfold validateSidecarHeader
  simp only [clock, start, unknown, bind, Except.bind, pure, Except.pure, Except.mapError,
    ignoreUnless_andThenM, ignoreUnless_andThen, apply_ite (Except.ok (ε := ForkChoiceError))]

/-- A header whose parent the node saw without a state is rejected, after the clock checks. -/
theorem validateSidecarHeader_of_parent_failed
    -- The clock check gives `future`, whether the slot of the header is a future slot.
    (clock : store.isFutureSlot config signed.message.slot currentTimeMs = .ok future)
    -- The finalized epoch starts at slot `finalizedSlot`.
    (start : computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok finalizedSlot)
    -- The store holds the block `parent` for the parent root of the header.
    (known : store.blocks[signed.message.parentRoot]? = some parent)
    -- The store holds no state for that parent root.
    (failed : store.blockStates[signed.message.parentRoot]? = none) :
    -- The outcome is the chain of checks below, in order.
    validateSidecarHeader config checks store noun signedNoun signed currentTimeMs proofs =
      -- Ignore it if its slot is a future slot.
      .ok ((ignoreUnless (!future) s!"{noun} is from a future slot").andThen fun _ =>
        -- Ignore it unless its slot is after `finalizedSlot`.
        (ignoreUnless (decide (finalizedSlot < signed.message.slot))
          s!"{noun} is not from a slot greater than the latest finalized slot").andThen fun _ =>
        -- Then it is rejected, since the store holds no parent state.
        .reject s!"{noun}'s parent failed validation") := by
  unfold validateSidecarHeader
  simp only [clock, start, known, failed, bind, Except.bind, pure, Except.pure, Except.mapError,
    ignoreUnless_andThenM, ignoreUnless_andThen, apply_ite (Except.ok (ε := ForkChoiceError))]

/-- A header whose proposer index names no validator of the head state is rejected. -/
theorem validateSidecarHeader_of_proposer_out_of_range
    -- The clock check gives `future`, whether the slot of the header is a future slot.
    (clock : store.isFutureSlot config signed.message.slot currentTimeMs = .ok future)
    -- The finalized epoch starts at slot `finalizedSlot`.
    (start : computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok finalizedSlot)
    -- The store holds the block `parent` for the parent root of the header.
    (known : store.blocks[signed.message.parentRoot]? = some parent)
    -- The store holds the state `parentState` for that parent root.
    (parentKnown : store.blockStates[signed.message.parentRoot]? = some parentState)
    -- The state after the head is `state`.
    (head : store.headState config = .ok state)
    -- The proposer index of the header names no validator of `state`.
    (outOfRange : state.validators.data[signed.message.proposerIndex.toNat]? = none) :
    -- The outcome is the chain of checks below, in order.
    validateSidecarHeader config checks store noun signedNoun signed currentTimeMs proofs =
      -- Ignore it if its slot is a future slot.
      .ok ((ignoreUnless (!future) s!"{noun} is from a future slot").andThen fun _ =>
        -- Ignore it unless its slot is after `finalizedSlot`.
        (ignoreUnless (decide (finalizedSlot < signed.message.slot))
          s!"{noun} is not from a slot greater than the latest finalized slot").andThen fun _ =>
        -- Then it is rejected, since its proposer index names no validator.
        .reject "proposer index out of range") := by
  unfold validateSidecarHeader
  simp only [clock, start, known, parentKnown, head, outOfRange, bind, Except.bind, pure,
    Except.pure, Except.mapError, ignoreUnless_andThenM, ignoreUnless_andThen,
    apply_ite (Except.ok (ε := ForkChoiceError))]

/-- Once its inputs are computed, the outcome of a header is its chain of checks, in order. -/
theorem validateSidecarHeader_eq
    -- The clock check gives `future`, whether the slot of the header is a future slot.
    (clock : store.isFutureSlot config signed.message.slot currentTimeMs = .ok future)
    -- The finalized epoch starts at slot `finalizedSlot`.
    (start : computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok finalizedSlot)
    -- The store holds the block `parent` for the parent root of the header.
    (known : store.blocks[signed.message.parentRoot]? = some parent)
    -- The store holds the state `parentState` for that parent root.
    (parentKnown : store.blockStates[signed.message.parentRoot]? = some parentState)
    -- The state after the head is `state`.
    (head : store.headState config = .ok state)
    -- The proposer index of the header names the validator `proposer` of `state`.
    (found : state.validators.data[signed.message.proposerIndex.toNat]? = some proposer)
    -- The check of the proposer signature on the header gives `valid`.
    (signature : isValidSignatureAtSlot config checks state DOMAIN_BEACON_PROPOSER
      signed.message.slot signed.message proposer.pubkey signed.signature = .ok valid)
    -- The ancestor of the parent at the start of the finalized epoch has root `finalizedBlock`.
    (checkpoint : store.getCheckpointBlock signed.message.parentRoot
      store.finalizedCheckpoint.epoch = .ok finalizedBlock)
    -- The proofs of the data give the outcome `checked`.
    (data : proofs () = .ok checked)
    -- The expected proposer of the slot of the header, from `parentState`, is `expected`.
    (proposerOf : expectedProposer config checks parentState signed.message.slot = .ok expected) :
    -- The outcome is the chain of checks below, in order.
    validateSidecarHeader config checks store noun signedNoun signed currentTimeMs proofs =
      -- Ignore it if its slot is a future slot.
      .ok ((ignoreUnless (!future) s!"{noun} is from a future slot").andThen fun _ =>
        -- Ignore it unless its slot is after `finalizedSlot`.
        (ignoreUnless (decide (finalizedSlot < signed.message.slot))
          s!"{noun} is not from a slot greater than the latest finalized slot").andThen fun _ =>
        -- Reject it unless the proposer signature is valid.
        (rejectUnless valid s!"invalid proposer signature on {signedNoun}").andThen fun _ =>
        -- Reject it unless its slot is after the slot of `parent`.
        (rejectUnless (decide (parent.slot < signed.message.slot))
          s!"{noun} is not from a higher slot than its parent").andThen fun _ =>
        -- Reject it unless `finalizedBlock` is the root of the finalized checkpoint.
        (rejectUnless (finalizedBlock == store.finalizedCheckpoint.root)
          s!"finalized checkpoint is not an ancestor of {noun}'s block").andThen fun _ =>
        -- Then the proofs of the data give their outcome `checked`.
        checked.andThen fun _ =>
        -- Reject it unless its proposer index is `expected`.
        rejectUnless (signed.message.proposerIndex == expected)
          s!"{noun} proposer_index does not match expected proposer") := by
  unfold validateSidecarHeader
  simp only [clock, start, known, parentKnown, head, found, signature, checkpoint, data,
    proposerOf, bind, Except.bind, pure, Except.pure, Except.mapError, ignoreUnless_andThenM,
    ignoreUnless_andThen, rejectUnless_andThenM, rejectUnless_andThen,
    apply_ite (Except.ok (ε := ForkChoiceError))]
  cases checked <;> simp only [ValidationResult.andThenM, ValidationResult.andThen, pure,
    Except.pure]

/-- When the header checks accept, the proofs of the data of the sidecar accept too.

This holds whatever the parent, the store and the clock. -/
theorem validateSidecarHeader_accept {proofs : Unit → Except ForkChoiceError ValidationResult}
    (accepted : validateSidecarHeader config checks store noun signedNoun signed currentTimeMs
      proofs = .ok accept) :
    proofs () = .ok accept := by
  unfold validateSidecarHeader at accepted
  simp only [bind_ok_iff, andThenM_eq_ok_accept] at accepted
  obtain ⟨_, -, -, _, -, -, rest⟩ := accepted
  -- The parent, its state and the proposer must be found, then each check passes.
  split at rest
  · simp [pure, Except.pure] at rest
  split at rest
  · simp [pure, Except.pure] at rest
  simp only [bind_ok_iff] at rest
  obtain ⟨_, -, rest⟩ := rest
  split at rest
  · simp [pure, Except.pure] at rest
  simp only [bind_ok_iff, andThenM_eq_ok_accept] at rest
  obtain ⟨_, -, -, -, _, -, -, verdict, proved, rest⟩ := rest
  cases verdict with
  | accept => exact proved
  | _ => simp [pure, Except.pure] at rest

end Header

/-! ## Blob sidecars, at Deneb and Electra -/

section Blob

variable {blobs : .dencun ≤ fork ∧ fork < .fusaka} {sidecar : BlobSidecar preset}

/-- A blob sidecar whose key a valid sidecar had already is ignored. -/
theorem validateBlobSidecar_of_seen (known : blobSidecarKey sidecar ∈ seen.blobSidecarTuples) :
    validateBlobSidecar config checks setup seen store blobs sidecar currentTimeMs subnetId =
      .ok (.ignore "already seen blob sidecar from this proposer for this slot and index") := by
  simp [validateBlobSidecar, known, pure, Except.pure]

/-- A valid blob sidecar records its key, so the same sidecar is then ignored. -/
theorem validateBlobSidecar_recordBlobSidecar :
    validateBlobSidecar config checks setup (seen.recordBlobSidecar sidecar) store blobs sidecar
        currentTimeMs subnetId =
      .ok (.ignore "already seen blob sidecar from this proposer for this slot and index") :=
  validateBlobSidecar_of_seen (by simp [Seen.recordBlobSidecar])

/-- An unseen blob sidecar whose index reaches the limit of the fork is rejected. -/
theorem validateBlobSidecar_of_limit_le (unseen : blobSidecarKey sidecar ∉ seen.blobSidecarTuples)
    (outOfRange : maxBlobSidecarsPerBlock config fork ≤ sidecar.index) :
    validateBlobSidecar config checks setup seen store blobs sidecar currentTimeMs subnetId =
      .ok (.reject "blob index out of range") := by
  have : ¬ sidecar.index < maxBlobSidecarsPerBlock config fork := UInt64.not_lt.mpr outOfRange
  simp [validateBlobSidecar, unseen, this, pure, Except.pure]

variable {subnet : SubnetID} {future : Bool} {finalizedSlot : Slot}
  {parent : BeaconBlock preset fork} {parentState state : BeaconState preset fork}
  {proposer : Validator} {valid kzgValid : Bool} {finalizedBlock : Root}
  {expected : ValidatorIndex}

/-- Once its KZG check is computed, the proofs of a blob sidecar are a chain of two checks.

An input that the KZG check cannot read counts as a failed check. -/
theorem blobSidecarProofs_eq
    (kzg : (verifyBlobKzgProof setup sidecar.blob sidecar.kzgCommitment.bytes
      sidecar.kzgProof.bytes).toOption.getD false = kzgValid) :
    blobSidecarProofs setup fork sidecar =
      .ok ((rejectUnless (verifyBlobSidecarInclusionProof preset fork sidecar)
        "invalid blob sidecar inclusion proof").andThen fun _ =>
        rejectUnless kzgValid "invalid blob kzg proof") := by
  simp only [blobSidecarProofs, kzg, pure, Except.pure,
    rejectUnless_andThenM, rejectUnless_andThen, apply_ite (Except.ok (ε := ForkChoiceError))]

/-- A blob sidecar whose KZG check cannot read its inputs is rejected, once its branch passes.

The source catches the error of the check, so the sidecar is rejected and nothing fails. -/
theorem blobSidecarProofs_of_error {error : Cryptography.Kzg.KzgError}
    (kzg : verifyBlobKzgProof setup sidecar.blob sidecar.kzgCommitment.bytes
      sidecar.kzgProof.bytes = .error error)
    (included : verifyBlobSidecarInclusionProof preset fork sidecar = true) :
    blobSidecarProofs setup fork sidecar = .ok (.reject "invalid blob kzg proof") := by
  rw [blobSidecarProofs_eq (kzgValid := false) (by simp [kzg, Except.toOption])]
  simp [included, rejectUnless, ValidationResult.andThen]

/-- A blob sidecar whose commitment is not a point of `G1` is rejected, once its branch passes.

The KZG check reads the commitment first, and fails on it. -/
theorem blobSidecarProofs_of_invalid_commitment
    (invalid : Cryptography.Kzg.validateKzgG1 sidecar.kzgCommitment.bytes = false)
    (included : verifyBlobSidecarInclusionProof preset fork sidecar = true) :
    blobSidecarProofs setup fork sidecar = .ok (.reject "invalid blob kzg proof") :=
  blobSidecarProofs_of_error (error := .invalidCommitment none)
    (by simp [verifyBlobKzgProof, Cryptography.Kzg.bytesToKzgCommitment, invalid, bind,
      Except.bind]) included

/-- Once its inputs are computed, the outcome of a blob sidecar is its chain of checks. -/
theorem validateBlobSidecar_eq
    -- The subnet of the blob index of the sidecar is `subnet`.
    (subnetOf : computeSubnetForBlobSidecar config fork sidecar.index = .ok subnet)
    -- The clock check gives `future`, whether the slot of the header is a future slot.
    (clock : store.isFutureSlot config sidecar.signedBlockHeader.message.slot currentTimeMs =
      .ok future)
    -- The finalized epoch starts at slot `finalizedSlot`.
    (start : computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok finalizedSlot)
    -- The store holds the block `parent` for the parent root of the header.
    (known : store.blocks[sidecar.signedBlockHeader.message.parentRoot]? = some parent)
    -- The store holds the state `parentState` for that parent root.
    (parentKnown : store.blockStates[sidecar.signedBlockHeader.message.parentRoot]? =
      some parentState)
    -- The state after the head is `state`.
    (head : store.headState config = .ok state)
    -- The proposer index of the header names the validator `proposer` of `state`.
    (found : state.validators.data[sidecar.signedBlockHeader.message.proposerIndex.toNat]? =
      some proposer)
    -- The check of the proposer signature on the header gives `valid`.
    (signature : isValidSignatureAtSlot config checks state DOMAIN_BEACON_PROPOSER
      sidecar.signedBlockHeader.message.slot sidecar.signedBlockHeader.message proposer.pubkey
      sidecar.signedBlockHeader.signature = .ok valid)
    -- The ancestor of the parent at the start of the finalized epoch has root `finalizedBlock`.
    (checkpoint : store.getCheckpointBlock sidecar.signedBlockHeader.message.parentRoot
      store.finalizedCheckpoint.epoch = .ok finalizedBlock)
    -- The KZG check of the blob gives `kzgValid`, and an input it cannot read gives false.
    (kzg : (verifyBlobKzgProof setup sidecar.blob sidecar.kzgCommitment.bytes
      sidecar.kzgProof.bytes).toOption.getD false = kzgValid)
    -- The expected proposer of the slot of the header, from `parentState`, is `expected`.
    (proposerOf : expectedProposer config checks parentState
      sidecar.signedBlockHeader.message.slot = .ok expected) :
    -- The outcome is the chain of checks below, in order.
    validateBlobSidecar config checks setup seen store blobs sidecar currentTimeMs subnetId =
      -- Ignore it if a valid sidecar of its slot, proposer and index was already seen.
      .ok ((ignoreUnless (!seen.blobSidecarTuples.contains (blobSidecarKey sidecar))
          "already seen blob sidecar from this proposer for this slot and index").andThen fun _ =>
        -- Reject it unless its index is below the blob limit of the fork.
        (rejectUnless (decide (sidecar.index < maxBlobSidecarsPerBlock config fork))
          "blob index out of range").andThen fun _ =>
        -- Reject it unless `subnet` is `subnetId`.
        (rejectUnless (subnet == subnetId) "blob sidecar is for wrong subnet").andThen fun _ =>
        -- Ignore it if its slot is a future slot.
        (ignoreUnless (!future) "blob sidecar is from a future slot").andThen fun _ =>
        -- Ignore it unless its slot is after `finalizedSlot`.
        (ignoreUnless (decide (finalizedSlot < sidecar.signedBlockHeader.message.slot))
          "blob sidecar is not from a slot greater than the latest finalized slot").andThen fun _ =>
        -- Reject it unless the proposer signature is valid.
        (rejectUnless valid "invalid proposer signature on blob sidecar block header").andThen
          fun _ =>
        -- Reject it unless its slot is after the slot of `parent`.
        (rejectUnless (decide (parent.slot < sidecar.signedBlockHeader.message.slot))
          "blob sidecar is not from a higher slot than its parent").andThen fun _ =>
        -- Reject it unless `finalizedBlock` is the root of the finalized checkpoint.
        (rejectUnless (finalizedBlock == store.finalizedCheckpoint.root)
          "finalized checkpoint is not an ancestor of blob sidecar's block").andThen fun _ =>
        -- Reject it unless its branch climbs from its commitment to its body root.
        (rejectUnless (verifyBlobSidecarInclusionProof preset fork sidecar)
          "invalid blob sidecar inclusion proof").andThen fun _ =>
        -- Reject it unless the KZG check passes.
        (rejectUnless kzgValid "invalid blob kzg proof").andThen fun _ =>
        -- Reject it unless its proposer index is `expected`.
        rejectUnless (sidecar.signedBlockHeader.message.proposerIndex == expected)
          "blob sidecar proposer_index does not match expected proposer") := by
  unfold validateBlobSidecar
  simp only [subnetOf, bind, Except.bind, pure, Except.pure, Except.mapError,
    ignoreUnless_andThenM, ignoreUnless_andThen, rejectUnless_andThenM, rejectUnless_andThen,
    validateSidecarHeader_eq (proofs := fun _ => blobSidecarProofs setup fork sidecar) clock start
      known parentKnown head found signature checkpoint (blobSidecarProofs_eq kzg) proposerOf,
    apply_ite (Except.ok (ε := ForkChoiceError))]
  simp only [toString, String.reduceAppend, ite_andThen, rejectUnless_andThen]
  simp only [ValidationResult.andThen, apply_ite (Except.ok (ε := ForkChoiceError))]

/-- Once its inputs are computed, a blob sidecar is valid exactly when every check passes. -/
theorem validateBlobSidecar_eq_accept
    -- The subnet of the blob index of the sidecar is `subnet`.
    (subnetOf : computeSubnetForBlobSidecar config fork sidecar.index = .ok subnet)
    -- The clock check gives `future`, whether the slot of the header is a future slot.
    (clock : store.isFutureSlot config sidecar.signedBlockHeader.message.slot currentTimeMs =
      .ok future)
    -- The finalized epoch starts at slot `finalizedSlot`.
    (start : computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok finalizedSlot)
    -- The store holds the block `parent` for the parent root of the header.
    (known : store.blocks[sidecar.signedBlockHeader.message.parentRoot]? = some parent)
    -- The store holds the state `parentState` for that parent root.
    (parentKnown : store.blockStates[sidecar.signedBlockHeader.message.parentRoot]? =
      some parentState)
    -- The state after the head is `state`.
    (head : store.headState config = .ok state)
    -- The proposer index of the header names the validator `proposer` of `state`.
    (found : state.validators.data[sidecar.signedBlockHeader.message.proposerIndex.toNat]? =
      some proposer)
    -- The check of the proposer signature on the header gives `valid`.
    (signature : isValidSignatureAtSlot config checks state DOMAIN_BEACON_PROPOSER
      sidecar.signedBlockHeader.message.slot sidecar.signedBlockHeader.message proposer.pubkey
      sidecar.signedBlockHeader.signature = .ok valid)
    -- The ancestor of the parent at the start of the finalized epoch has root `finalizedBlock`.
    (checkpoint : store.getCheckpointBlock sidecar.signedBlockHeader.message.parentRoot
      store.finalizedCheckpoint.epoch = .ok finalizedBlock)
    -- The KZG check of the blob gives `kzgValid`, and an input it cannot read gives false.
    (kzg : (verifyBlobKzgProof setup sidecar.blob sidecar.kzgCommitment.bytes
      sidecar.kzgProof.bytes).toOption.getD false = kzgValid)
    -- The expected proposer of the slot of the header, from `parentState`, is `expected`.
    (proposerOf : expectedProposer config checks parentState
      sidecar.signedBlockHeader.message.slot = .ok expected) :
    -- The sidecar is valid exactly when all the facts below hold.
    validateBlobSidecar config checks setup seen store blobs sidecar currentTimeMs subnetId =
        .ok accept ↔
      -- No valid sidecar of its slot, proposer and index was seen yet.
      blobSidecarKey sidecar ∉ seen.blobSidecarTuples ∧
        -- Its index is below the blob limit of the fork.
        sidecar.index < maxBlobSidecarsPerBlock config fork ∧
        -- Its subnet `subnet` is `subnetId`.
        subnet = subnetId ∧
        -- Its slot is not a future slot.
        future = false ∧
        -- Its slot is after `finalizedSlot`.
        finalizedSlot < sidecar.signedBlockHeader.message.slot ∧
        -- The proposer signature is valid.
        valid = true ∧
        -- Its slot is after the slot of `parent`.
        parent.slot < sidecar.signedBlockHeader.message.slot ∧
        -- The root of the finalized checkpoint is `finalizedBlock`.
        finalizedBlock = store.finalizedCheckpoint.root ∧
        -- Its branch climbs from its commitment to its body root.
        verifyBlobSidecarInclusionProof preset fork sidecar = true ∧
        -- The KZG check passes.
        kzgValid = true ∧
        -- Its proposer index is `expected`.
        sidecar.signedBlockHeader.message.proposerIndex = expected := by
  rw [validateBlobSidecar_eq subnetOf clock start known parentKnown head found signature
    checkpoint kzg proposerOf]
  simp only [Except.ok.injEq, andThen_eq_accept, ignoreUnless_eq_accept, rejectUnless_eq_accept]
  grind

/-- Once its inputs are computed, a blob sidecar is ignored exactly in the cases below. -/
theorem validateBlobSidecar_ignored
    -- The subnet of the blob index of the sidecar is `subnet`.
    (subnetOf : computeSubnetForBlobSidecar config fork sidecar.index = .ok subnet)
    -- The clock check gives `future`, whether the slot of the header is a future slot.
    (clock : store.isFutureSlot config sidecar.signedBlockHeader.message.slot currentTimeMs =
      .ok future)
    -- The finalized epoch starts at slot `finalizedSlot`.
    (start : computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok finalizedSlot)
    -- The store holds the block `parent` for the parent root of the header.
    (known : store.blocks[sidecar.signedBlockHeader.message.parentRoot]? = some parent)
    -- The store holds the state `parentState` for that parent root.
    (parentKnown : store.blockStates[sidecar.signedBlockHeader.message.parentRoot]? =
      some parentState)
    -- The state after the head is `state`.
    (head : store.headState config = .ok state)
    -- The proposer index of the header names the validator `proposer` of `state`.
    (found : state.validators.data[sidecar.signedBlockHeader.message.proposerIndex.toNat]? =
      some proposer)
    -- The check of the proposer signature on the header gives `valid`.
    (signature : isValidSignatureAtSlot config checks state DOMAIN_BEACON_PROPOSER
      sidecar.signedBlockHeader.message.slot sidecar.signedBlockHeader.message proposer.pubkey
      sidecar.signedBlockHeader.signature = .ok valid)
    -- The ancestor of the parent at the start of the finalized epoch has root `finalizedBlock`.
    (checkpoint : store.getCheckpointBlock sidecar.signedBlockHeader.message.parentRoot
      store.finalizedCheckpoint.epoch = .ok finalizedBlock)
    -- The KZG check of the blob gives `kzgValid`, and an input it cannot read gives false.
    (kzg : (verifyBlobKzgProof setup sidecar.blob sidecar.kzgCommitment.bytes
      sidecar.kzgProof.bytes).toOption.getD false = kzgValid)
    -- The expected proposer of the slot of the header, from `parentState`, is `expected`.
    (proposerOf : expectedProposer config checks parentState
      sidecar.signedBlockHeader.message.slot = .ok expected) :
    -- The sidecar is ignored, for some reason, exactly in one of two cases.
    (∃ reason, validateBlobSidecar config checks setup seen store blobs sidecar currentTimeMs
        subnetId = .ok (.ignore reason)) ↔
      -- Either a valid sidecar of its slot, proposer and index was already seen.
      blobSidecarKey sidecar ∈ seen.blobSidecarTuples ∨
        -- Or its index is below the blob limit of the fork, and the two facts below hold.
        (sidecar.index < maxBlobSidecarsPerBlock config fork ∧
          -- Its subnet `subnet` is `subnetId`.
          subnet = subnetId ∧
          -- Its slot is a future slot, or at most `finalizedSlot`.
          (future = true ∨ sidecar.signedBlockHeader.message.slot ≤ finalizedSlot)) := by
  rw [validateBlobSidecar_eq subnetOf clock start known parentKnown head found signature
    checkpoint kzg proposerOf]
  simp only [Except.ok.injEq, andThen_eq_ignore, ignoreUnless_eq_ignore, rejectUnless_ne_ignore,
    ignoreUnless_eq_accept, rejectUnless_eq_accept]
  simp [UInt64.not_lt]
  grind

/-- Once its inputs are computed, a blob sidecar is rejected exactly when a check rejects it. -/
theorem validateBlobSidecar_rejected
    -- The subnet of the blob index of the sidecar is `subnet`.
    (subnetOf : computeSubnetForBlobSidecar config fork sidecar.index = .ok subnet)
    -- The clock check gives `future`, whether the slot of the header is a future slot.
    (clock : store.isFutureSlot config sidecar.signedBlockHeader.message.slot currentTimeMs =
      .ok future)
    -- The finalized epoch starts at slot `finalizedSlot`.
    (start : computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok finalizedSlot)
    -- The store holds the block `parent` for the parent root of the header.
    (known : store.blocks[sidecar.signedBlockHeader.message.parentRoot]? = some parent)
    -- The store holds the state `parentState` for that parent root.
    (parentKnown : store.blockStates[sidecar.signedBlockHeader.message.parentRoot]? =
      some parentState)
    -- The state after the head is `state`.
    (head : store.headState config = .ok state)
    -- The proposer index of the header names the validator `proposer` of `state`.
    (found : state.validators.data[sidecar.signedBlockHeader.message.proposerIndex.toNat]? =
      some proposer)
    -- The check of the proposer signature on the header gives `valid`.
    (signature : isValidSignatureAtSlot config checks state DOMAIN_BEACON_PROPOSER
      sidecar.signedBlockHeader.message.slot sidecar.signedBlockHeader.message proposer.pubkey
      sidecar.signedBlockHeader.signature = .ok valid)
    -- The ancestor of the parent at the start of the finalized epoch has root `finalizedBlock`.
    (checkpoint : store.getCheckpointBlock sidecar.signedBlockHeader.message.parentRoot
      store.finalizedCheckpoint.epoch = .ok finalizedBlock)
    -- The KZG check of the blob gives `kzgValid`, and an input it cannot read gives false.
    (kzg : (verifyBlobKzgProof setup sidecar.blob sidecar.kzgCommitment.bytes
      sidecar.kzgProof.bytes).toOption.getD false = kzgValid)
    -- The expected proposer of the slot of the header, from `parentState`, is `expected`.
    (proposerOf : expectedProposer config checks parentState
      sidecar.signedBlockHeader.message.slot = .ok expected) :
    -- The sidecar is rejected, for some reason, exactly when the facts below hold.
    (∃ reason, validateBlobSidecar config checks setup seen store blobs sidecar currentTimeMs
        subnetId = .ok (.reject reason)) ↔
      -- No valid sidecar of its slot, proposer and index was seen yet.
      blobSidecarKey sidecar ∉ seen.blobSidecarTuples ∧
        -- And either its index reaches the blob limit of the fork.
        (maxBlobSidecarsPerBlock config fork ≤ sidecar.index ∨
          -- Or its subnet `subnet` is not `subnetId`.
          subnet ≠ subnetId ∨
          -- Or its slot is not a future slot, and the two facts below hold.
          (future = false ∧
            -- Its slot is after `finalizedSlot`.
            finalizedSlot < sidecar.signedBlockHeader.message.slot ∧
            -- And either the proposer signature is invalid.
            (valid = false ∨
              -- Or its slot is at most the slot of `parent`.
              sidecar.signedBlockHeader.message.slot ≤ parent.slot ∨
              -- Or the root of the finalized checkpoint is not `finalizedBlock`.
              finalizedBlock ≠ store.finalizedCheckpoint.root ∨
              -- Or its branch fails to climb from its commitment to its body root.
              verifyBlobSidecarInclusionProof preset fork sidecar = false ∨
              -- Or the KZG check fails.
              kzgValid = false ∨
              -- Or its proposer index is not `expected`.
              sidecar.signedBlockHeader.message.proposerIndex ≠ expected))) := by
  have accepted := validateBlobSidecar_eq_accept (seen := seen) (blobs := blobs)
    (subnetId := subnetId) subnetOf clock start known parentKnown head found signature checkpoint
    kzg proposerOf
  have ignored := validateBlobSidecar_ignored (seen := seen) (blobs := blobs)
    (subnetId := subnetId) subnetOf clock start known parentKnown head found signature checkpoint
    kzg proposerOf
  rw [validateBlobSidecar_eq subnetOf clock start known parentKnown head found signature
    checkpoint kzg proposerOf] at accepted ignored ⊢
  generalize ValidationResult.andThen _ _ = outcome at accepted ignored ⊢
  cases outcome <;> simp [UInt64.not_le] at accepted ignored ⊢ <;> grind

/-- A valid blob sidecar was unseen, names a blob within the limit, and proves its blob. -/
theorem validateBlobSidecar_accept
    -- The blob sidecar is valid, whatever the store, the clock and the subnet.
    (accepted : validateBlobSidecar config checks setup seen store blobs sidecar currentTimeMs
      subnetId = .ok accept) :
    -- No valid sidecar of its slot, proposer and index was seen yet.
    blobSidecarKey sidecar ∉ seen.blobSidecarTuples ∧
      -- Its index is below the blob limit of the fork.
      sidecar.index < maxBlobSidecarsPerBlock config fork ∧
      -- Its branch climbs from its commitment to the body root of its header.
      verifyBlobSidecarInclusionProof preset fork sidecar = true ∧
      -- Its KZG proof shows that its blob matches its commitment.
      verifyBlobKzgProof setup sidecar.blob sidecar.kzgCommitment.bytes sidecar.kzgProof.bytes =
        .ok true := by
  unfold validateBlobSidecar at accepted
  simp only [bind_ok_iff, andThenM_eq_ok_accept, ignoreUnless_eq_accept,
    rejectUnless_eq_accept] at accepted
  obtain ⟨unseen, inside, _, -, -, header⟩ := accepted
  have proved := validateSidecarHeader_accept header
  unfold blobSidecarProofs at proved
  simp only [andThenM_eq_ok_accept, rejectUnless_eq_accept, pure, Except.pure,
    Except.ok.injEq] at proved
  obtain ⟨included, valid⟩ := proved
  refine ⟨by simpa using unseen, by simpa using inside, included, ?_⟩
  -- An error of the check reads as false, so the check returned true.
  revert valid
  cases verifyBlobKzgProof setup sidecar.blob sidecar.kzgCommitment.bytes sidecar.kzgProof.bytes <;>
    simp [Except.toOption]

end Blob

/-! ## Column sidecars, from Fulu before Gloas -/

section Column

variable {columns : .fusaka ≤ fork ∧ fork < .glamsterdam}
  {sidecar : DataColumnSidecar preset fork}

/-- A column sidecar whose key a valid sidecar had already is ignored. -/
theorem validateDataColumnSidecar_of_seen
    (known : dataColumnSidecarKey columns.2 sidecar ∈ seen.dataColumnSidecarTuples) :
    validateDataColumnSidecar config checks setup seen store columns sidecar currentTimeMs
        subnetId =
      .ok (.ignore "already seen sidecar from this proposer for this slot and index") := by
  simp [validateDataColumnSidecar, known, pure, Except.pure]

/-- A valid column sidecar records its key, so the same sidecar is then ignored. -/
theorem validateDataColumnSidecar_recordDataColumnSidecar :
    validateDataColumnSidecar config checks setup (seen.recordDataColumnSidecar columns.2 sidecar)
        store columns sidecar currentTimeMs subnetId =
      .ok (.ignore "already seen sidecar from this proposer for this slot and index") :=
  validateDataColumnSidecar_of_seen (by simp [Seen.recordDataColumnSidecar])

/-- An unseen column sidecar with an invalid shape is rejected. -/
theorem validateDataColumnSidecar_of_invalid
    (unseen : dataColumnSidecarKey columns.2 sidecar ∉ seen.dataColumnSidecarTuples)
    (invalid : verifyDataColumnSidecar preset config sidecar (noBidBeforeGloas columns.2) = false) :
    validateDataColumnSidecar config checks setup seen store columns sidecar currentTimeMs
        subnetId =
      .ok (.reject "invalid sidecar") := by
  simp [validateDataColumnSidecar, unseen, invalid, pure, Except.pure]

variable {signed : SignedBeaconBlockHeader} {subnet : SubnetID} {future : Bool}
  {finalizedSlot : Slot} {parent : BeaconBlock preset fork}
  {parentState state : BeaconState preset fork}
  {proposer : Validator} {valid kzgValid : Bool} {finalizedBlock : Root}
  {expected : ValidatorIndex}

/-- Once its KZG check is computed, the proofs of a column sidecar are a chain of two checks. -/
theorem dataColumnSidecarProofs_eq {before : fork < .glamsterdam}
    (kzg : verifyDataColumnSidecarKzgProofs setup sidecar (noBidBeforeGloas before) =
      kzgValid) :
    dataColumnSidecarProofs setup before sidecar =
      .ok ((rejectUnless (verifyDataColumnSidecarInclusionProof preset before sidecar)
        "invalid sidecar inclusion proof").andThen fun _ =>
        rejectUnless kzgValid "invalid sidecar kzg proofs") := by
  simp only [dataColumnSidecarProofs, kzg, pure, Except.pure,
    rejectUnless_andThenM, rejectUnless_andThen, apply_ite (Except.ok (ε := ForkChoiceError))]

/-- Once its inputs are computed, the outcome of a column sidecar is its chain of checks. -/
theorem validateDataColumnSidecar_eq
    -- The signed header of the sidecar is `signed`.
    (header : sidecar.signedBlockHeader columns.2 = signed)
    -- The subnet of the column index of the sidecar is `subnet`.
    (subnetOf : computeSubnetForDataColumnSidecar config sidecar.index = .ok subnet)
    -- The clock check gives `future`, whether the slot of the header is a future slot.
    (clock : store.isFutureSlot config signed.message.slot currentTimeMs = .ok future)
    -- The finalized epoch starts at slot `finalizedSlot`.
    (start : computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok finalizedSlot)
    -- The store holds the block `parent` for the parent root of the header.
    (known : store.blocks[signed.message.parentRoot]? = some parent)
    -- The store holds the state `parentState` for that parent root.
    (parentKnown : store.blockStates[signed.message.parentRoot]? = some parentState)
    -- The state after the head is `state`.
    (head : store.headState config = .ok state)
    -- The proposer index of the header names the validator `proposer` of `state`.
    (found : state.validators.data[signed.message.proposerIndex.toNat]? = some proposer)
    -- The check of the proposer signature on the header gives `valid`.
    (signature : isValidSignatureAtSlot config checks state DOMAIN_BEACON_PROPOSER
      signed.message.slot signed.message proposer.pubkey signed.signature = .ok valid)
    -- The ancestor of the parent at the start of the finalized epoch has root `finalizedBlock`.
    (checkpoint : store.getCheckpointBlock signed.message.parentRoot
      store.finalizedCheckpoint.epoch = .ok finalizedBlock)
    -- The KZG check of the cells against the commitments of the sidecar gives `kzgValid`.
    (kzg : verifyDataColumnSidecarKzgProofs setup sidecar (noBidBeforeGloas columns.2) =
      kzgValid)
    -- The expected proposer of the slot of the header, from `parentState`, is `expected`.
    (proposerOf : expectedProposer config checks parentState signed.message.slot = .ok expected) :
    -- The outcome is the chain of checks below, in order.
    validateDataColumnSidecar config checks setup seen store columns sidecar currentTimeMs
        subnetId =
      -- Ignore it if a valid sidecar of its slot, proposer and index was already seen.
      .ok ((ignoreUnless
          (!seen.dataColumnSidecarTuples.contains (dataColumnSidecarKey columns.2 sidecar))
          "already seen sidecar from this proposer for this slot and index").andThen fun _ =>
        -- Reject it unless its index, commitment count, cells and proofs have a valid shape.
        (rejectUnless (verifyDataColumnSidecar preset config sidecar (noBidBeforeGloas columns.2))
          "invalid sidecar").andThen fun _ =>
        -- Reject it unless `subnet` is `subnetId`.
        (rejectUnless (subnet == subnetId) "sidecar is for wrong subnet").andThen fun _ =>
        -- Ignore it if its slot is a future slot.
        (ignoreUnless (!future) "sidecar is from a future slot").andThen fun _ =>
        -- Ignore it unless its slot is after `finalizedSlot`.
        (ignoreUnless (decide (finalizedSlot < signed.message.slot))
          "sidecar is not from a slot greater than the latest finalized slot").andThen fun _ =>
        -- Reject it unless the proposer signature is valid.
        (rejectUnless valid "invalid proposer signature on sidecar block header").andThen
          fun _ =>
        -- Reject it unless its slot is after the slot of `parent`.
        (rejectUnless (decide (parent.slot < signed.message.slot))
          "sidecar is not from a higher slot than its parent").andThen fun _ =>
        -- Reject it unless `finalizedBlock` is the root of the finalized checkpoint.
        (rejectUnless (finalizedBlock == store.finalizedCheckpoint.root)
          "finalized checkpoint is not an ancestor of sidecar's block").andThen fun _ =>
        -- Reject it unless its branch climbs from its commitments root to its body root.
        (rejectUnless (verifyDataColumnSidecarInclusionProof preset columns.2 sidecar)
          "invalid sidecar inclusion proof").andThen fun _ =>
        -- Reject it unless the KZG check passes.
        (rejectUnless kzgValid "invalid sidecar kzg proofs").andThen fun _ =>
        -- Reject it unless its proposer index is `expected`.
        rejectUnless (signed.message.proposerIndex == expected)
          "sidecar proposer_index does not match expected proposer") := by
  subst header
  have chain := validateSidecarHeader_eq (noun := "sidecar") (signedNoun := "sidecar block header")
    (proofs := fun _ => dataColumnSidecarProofs setup columns.2 sidecar) clock start known
    parentKnown head found signature checkpoint
    (dataColumnSidecarProofs_eq (before := columns.2) kzg) proposerOf
  unfold validateDataColumnSidecar
  simp only [subnetOf, chain, bind, Except.bind, pure, Except.pure, Except.mapError,
    ignoreUnless_andThenM, ignoreUnless_andThen, rejectUnless_andThenM, rejectUnless_andThen,
    apply_ite (Except.ok (ε := ForkChoiceError))]
  simp only [toString, String.reduceAppend, ite_andThen, rejectUnless_andThen]
  simp only [ValidationResult.andThen, apply_ite (Except.ok (ε := ForkChoiceError))]

/-- Once its inputs are computed, a column sidecar is valid exactly when every check passes. -/
theorem validateDataColumnSidecar_eq_accept
    -- The signed header of the sidecar is `signed`.
    (header : sidecar.signedBlockHeader columns.2 = signed)
    -- The subnet of the column index of the sidecar is `subnet`.
    (subnetOf : computeSubnetForDataColumnSidecar config sidecar.index = .ok subnet)
    -- The clock check gives `future`, whether the slot of the header is a future slot.
    (clock : store.isFutureSlot config signed.message.slot currentTimeMs = .ok future)
    -- The finalized epoch starts at slot `finalizedSlot`.
    (start : computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok finalizedSlot)
    -- The store holds the block `parent` for the parent root of the header.
    (known : store.blocks[signed.message.parentRoot]? = some parent)
    -- The store holds the state `parentState` for that parent root.
    (parentKnown : store.blockStates[signed.message.parentRoot]? = some parentState)
    -- The state after the head is `state`.
    (head : store.headState config = .ok state)
    -- The proposer index of the header names the validator `proposer` of `state`.
    (found : state.validators.data[signed.message.proposerIndex.toNat]? = some proposer)
    -- The check of the proposer signature on the header gives `valid`.
    (signature : isValidSignatureAtSlot config checks state DOMAIN_BEACON_PROPOSER
      signed.message.slot signed.message proposer.pubkey signed.signature = .ok valid)
    -- The ancestor of the parent at the start of the finalized epoch has root `finalizedBlock`.
    (checkpoint : store.getCheckpointBlock signed.message.parentRoot
      store.finalizedCheckpoint.epoch = .ok finalizedBlock)
    -- The KZG check of the cells against the commitments of the sidecar gives `kzgValid`.
    (kzg : verifyDataColumnSidecarKzgProofs setup sidecar (noBidBeforeGloas columns.2) =
      kzgValid)
    -- The expected proposer of the slot of the header, from `parentState`, is `expected`.
    (proposerOf : expectedProposer config checks parentState signed.message.slot = .ok expected) :
    -- The sidecar is valid exactly when all the facts below hold.
    validateDataColumnSidecar config checks setup seen store columns sidecar currentTimeMs
        subnetId = .ok accept ↔
      -- No valid sidecar of its slot, proposer and index was seen yet.
      dataColumnSidecarKey columns.2 sidecar ∉ seen.dataColumnSidecarTuples ∧
        -- Its index, commitment count, cells and proofs have a valid shape.
        verifyDataColumnSidecar preset config sidecar (noBidBeforeGloas columns.2) = true ∧
        -- Its subnet `subnet` is `subnetId`.
        subnet = subnetId ∧
        -- Its slot is not a future slot.
        future = false ∧
        -- Its slot is after `finalizedSlot`.
        finalizedSlot < signed.message.slot ∧
        -- The proposer signature is valid.
        valid = true ∧
        -- Its slot is after the slot of `parent`.
        parent.slot < signed.message.slot ∧
        -- The root of the finalized checkpoint is `finalizedBlock`.
        finalizedBlock = store.finalizedCheckpoint.root ∧
        -- Its branch climbs from its commitments root to its body root.
        verifyDataColumnSidecarInclusionProof preset columns.2 sidecar = true ∧
        -- The KZG check passes.
        kzgValid = true ∧
        -- Its proposer index is `expected`.
        signed.message.proposerIndex = expected := by
  rw [validateDataColumnSidecar_eq header subnetOf clock start known parentKnown head found
    signature checkpoint kzg proposerOf]
  simp only [Except.ok.injEq, andThen_eq_accept, ignoreUnless_eq_accept, rejectUnless_eq_accept]
  grind

/-- Once its inputs are computed, a column sidecar is ignored exactly in the cases below. -/
theorem validateDataColumnSidecar_ignored
    -- The signed header of the sidecar is `signed`.
    (header : sidecar.signedBlockHeader columns.2 = signed)
    -- The subnet of the column index of the sidecar is `subnet`.
    (subnetOf : computeSubnetForDataColumnSidecar config sidecar.index = .ok subnet)
    -- The clock check gives `future`, whether the slot of the header is a future slot.
    (clock : store.isFutureSlot config signed.message.slot currentTimeMs = .ok future)
    -- The finalized epoch starts at slot `finalizedSlot`.
    (start : computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok finalizedSlot)
    -- The store holds the block `parent` for the parent root of the header.
    (known : store.blocks[signed.message.parentRoot]? = some parent)
    -- The store holds the state `parentState` for that parent root.
    (parentKnown : store.blockStates[signed.message.parentRoot]? = some parentState)
    -- The state after the head is `state`.
    (head : store.headState config = .ok state)
    -- The proposer index of the header names the validator `proposer` of `state`.
    (found : state.validators.data[signed.message.proposerIndex.toNat]? = some proposer)
    -- The check of the proposer signature on the header gives `valid`.
    (signature : isValidSignatureAtSlot config checks state DOMAIN_BEACON_PROPOSER
      signed.message.slot signed.message proposer.pubkey signed.signature = .ok valid)
    -- The ancestor of the parent at the start of the finalized epoch has root `finalizedBlock`.
    (checkpoint : store.getCheckpointBlock signed.message.parentRoot
      store.finalizedCheckpoint.epoch = .ok finalizedBlock)
    -- The KZG check of the cells against the commitments of the sidecar gives `kzgValid`.
    (kzg : verifyDataColumnSidecarKzgProofs setup sidecar (noBidBeforeGloas columns.2) =
      kzgValid)
    -- The expected proposer of the slot of the header, from `parentState`, is `expected`.
    (proposerOf : expectedProposer config checks parentState signed.message.slot = .ok expected) :
    -- The sidecar is ignored, for some reason, exactly in one of two cases.
    (∃ reason, validateDataColumnSidecar config checks setup seen store columns sidecar
        currentTimeMs subnetId = .ok (.ignore reason)) ↔
      -- Either a valid sidecar of its slot, proposer and index was already seen.
      dataColumnSidecarKey columns.2 sidecar ∈ seen.dataColumnSidecarTuples ∨
        -- Or its index, commitment count, cells and proofs have a valid shape, and two facts hold.
        (verifyDataColumnSidecar preset config sidecar (noBidBeforeGloas columns.2) = true ∧
          -- Its subnet `subnet` is `subnetId`.
          subnet = subnetId ∧
          -- Its slot is a future slot, or at most `finalizedSlot`.
          (future = true ∨ signed.message.slot ≤ finalizedSlot)) := by
  rw [validateDataColumnSidecar_eq header subnetOf clock start known parentKnown head found
    signature checkpoint kzg proposerOf]
  simp only [Except.ok.injEq, andThen_eq_ignore, ignoreUnless_eq_ignore, rejectUnless_ne_ignore,
    ignoreUnless_eq_accept, rejectUnless_eq_accept]
  simp [UInt64.not_lt]
  grind

/-- Once its inputs are computed, a column sidecar is rejected exactly when a check rejects it. -/
theorem validateDataColumnSidecar_rejected
    -- The signed header of the sidecar is `signed`.
    (header : sidecar.signedBlockHeader columns.2 = signed)
    -- The subnet of the column index of the sidecar is `subnet`.
    (subnetOf : computeSubnetForDataColumnSidecar config sidecar.index = .ok subnet)
    -- The clock check gives `future`, whether the slot of the header is a future slot.
    (clock : store.isFutureSlot config signed.message.slot currentTimeMs = .ok future)
    -- The finalized epoch starts at slot `finalizedSlot`.
    (start : computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok finalizedSlot)
    -- The store holds the block `parent` for the parent root of the header.
    (known : store.blocks[signed.message.parentRoot]? = some parent)
    -- The store holds the state `parentState` for that parent root.
    (parentKnown : store.blockStates[signed.message.parentRoot]? = some parentState)
    -- The state after the head is `state`.
    (head : store.headState config = .ok state)
    -- The proposer index of the header names the validator `proposer` of `state`.
    (found : state.validators.data[signed.message.proposerIndex.toNat]? = some proposer)
    -- The check of the proposer signature on the header gives `valid`.
    (signature : isValidSignatureAtSlot config checks state DOMAIN_BEACON_PROPOSER
      signed.message.slot signed.message proposer.pubkey signed.signature = .ok valid)
    -- The ancestor of the parent at the start of the finalized epoch has root `finalizedBlock`.
    (checkpoint : store.getCheckpointBlock signed.message.parentRoot
      store.finalizedCheckpoint.epoch = .ok finalizedBlock)
    -- The KZG check of the cells against the commitments of the sidecar gives `kzgValid`.
    (kzg : verifyDataColumnSidecarKzgProofs setup sidecar (noBidBeforeGloas columns.2) =
      kzgValid)
    -- The expected proposer of the slot of the header, from `parentState`, is `expected`.
    (proposerOf : expectedProposer config checks parentState signed.message.slot = .ok expected) :
    -- The sidecar is rejected, for some reason, exactly when the facts below hold.
    (∃ reason, validateDataColumnSidecar config checks setup seen store columns sidecar
        currentTimeMs subnetId = .ok (.reject reason)) ↔
      -- No valid sidecar of its slot, proposer and index was seen yet.
      dataColumnSidecarKey columns.2 sidecar ∉ seen.dataColumnSidecarTuples ∧
        -- And either its index, commitment count, cells or proofs have an invalid shape.
        (verifyDataColumnSidecar preset config sidecar (noBidBeforeGloas columns.2) = false ∨
          -- Or its subnet `subnet` is not `subnetId`.
          subnet ≠ subnetId ∨
          -- Or its slot is not a future slot, and the two facts below hold.
          (future = false ∧
            -- Its slot is after `finalizedSlot`.
            finalizedSlot < signed.message.slot ∧
            -- And either the proposer signature is invalid.
            (valid = false ∨
              -- Or its slot is at most the slot of `parent`.
              signed.message.slot ≤ parent.slot ∨
              -- Or the root of the finalized checkpoint is not `finalizedBlock`.
              finalizedBlock ≠ store.finalizedCheckpoint.root ∨
              -- Or its branch fails to climb from its commitments root to its body root.
              verifyDataColumnSidecarInclusionProof preset columns.2 sidecar = false ∨
              -- Or the KZG check fails.
              kzgValid = false ∨
              -- Or its proposer index is not `expected`.
              signed.message.proposerIndex ≠ expected))) := by
  have accepted := validateDataColumnSidecar_eq_accept (seen := seen) (columns := columns)
    (subnetId := subnetId) header subnetOf clock start known parentKnown head found signature
    checkpoint kzg proposerOf
  have ignored := validateDataColumnSidecar_ignored (seen := seen) (columns := columns)
    (subnetId := subnetId) header subnetOf clock start known parentKnown head found signature
    checkpoint kzg proposerOf
  rw [validateDataColumnSidecar_eq header subnetOf clock start known parentKnown head found
    signature checkpoint kzg proposerOf] at accepted ignored ⊢
  generalize ValidationResult.andThen _ _ = outcome at accepted ignored ⊢
  cases outcome <;> simp [UInt64.not_le] at accepted ignored ⊢ <;> grind

/-- A valid column sidecar was unseen, has a valid shape, and proves its column.

Its branch climbs to the body root of its header, and its KZG proofs match its commitments.

This holds whatever the store, the clock and the subnet. -/
theorem validateDataColumnSidecar_accept
    (accepted : validateDataColumnSidecar config checks setup seen store columns sidecar
      currentTimeMs subnetId = .ok accept) :
    dataColumnSidecarKey columns.2 sidecar ∉ seen.dataColumnSidecarTuples ∧
      verifyDataColumnSidecar preset config sidecar (noBidBeforeGloas columns.2) = true ∧
      verifyDataColumnSidecarInclusionProof preset columns.2 sidecar = true ∧
      verifyDataColumnSidecarKzgProofs setup sidecar (noBidBeforeGloas columns.2) = true := by
  unfold validateDataColumnSidecar at accepted
  simp only [bind_ok_iff, andThenM_eq_ok_accept, ignoreUnless_eq_accept,
    rejectUnless_eq_accept] at accepted
  obtain ⟨unseen, shape, _, -, -, header⟩ := accepted
  have proved := validateSidecarHeader_accept header
  unfold dataColumnSidecarProofs at proved
  simp only [andThenM_eq_ok_accept, rejectUnless_eq_accept, pure, Except.pure,
    Except.ok.injEq] at proved
  obtain ⟨included, valid⟩ := proved
  exact ⟨by simpa using unseen, shape, included, by simpa [rejectUnless] using valid⟩

/-- A valid column sidecar names a column of the extended matrix. -/
theorem validateDataColumnSidecar_index_lt
    (accepted : validateDataColumnSidecar config checks setup seen store columns sidecar
      currentTimeMs subnetId = .ok accept) :
    sidecar.index < preset.NUMBER_OF_COLUMNS :=
  (verifyDataColumnSidecar_eq_true_iff.mp (validateDataColumnSidecar_accept accepted).2.1).1

end Column

/-! ## Column sidecars from Gloas

From Gloas a column sidecar has no header, and its chain reads the block that it names.
-/

section GloasColumn

variable {gloas : .glamsterdam ≤ fork} {sidecar : DataColumnSidecar preset fork}
  {subnet : SubnetID} {future valid : Bool} {block : BeaconBlock preset fork}
  {state : BeaconState preset fork}

/-- From Gloas the commitments of a sidecar are those of the bid it is checked against. -/
theorem DataColumnSidecar.commitments_of_gloas
    {bidCommitments : Since .glamsterdam fork (BlobKZGCommitments preset fork)} :
    sidecar.commitments bidCommitments = bidCommitments gloas := by
  have notBefore : ¬ fork < .glamsterdam := Nat.not_lt_of_le gloas
  simp [DataColumnSidecar.commitments, notBefore]

/-- From Gloas a column sidecar whose block and column a valid sidecar had already is ignored. -/
theorem validateGloasDataColumnSidecar_of_seen
    (known : (sidecar.beaconBlockRoot gloas, sidecar.index) ∈ seen.dataColumnSidecarRoots) :
    validateGloasDataColumnSidecar config setup seen store gloas sidecar currentTimeMs subnetId =
      .ok (.ignore "already seen sidecar for this block root and index") := by
  simp [validateGloasDataColumnSidecar, known, pure, Except.pure]

/-- From Gloas a valid column sidecar records its key, so the same sidecar is then ignored. -/
theorem validateGloasDataColumnSidecar_recordGloasDataColumnSidecar :
    validateGloasDataColumnSidecar config setup (seen.recordGloasDataColumnSidecar gloas sidecar)
        store gloas sidecar currentTimeMs subnetId =
      .ok (.ignore "already seen sidecar for this block root and index") :=
  validateGloasDataColumnSidecar_of_seen (by simp [Seen.recordGloasDataColumnSidecar])

/-- From Gloas, once its inputs are computed, a column sidecar gives its chain of checks. -/
theorem validateGloasDataColumnSidecar_eq
    -- The subnet of the column index of the sidecar is `subnet`.
    (subnetOf : computeSubnetForDataColumnSidecar config sidecar.index = .ok subnet)
    -- The clock check gives `future`, whether the slot of the sidecar is a future slot.
    (clock : store.isFutureSlot config (sidecar.slot gloas) currentTimeMs = .ok future)
    -- The store holds the block `block` for the block root that the sidecar names.
    (known : store.blocks[sidecar.beaconBlockRoot gloas]? = some block)
    -- The store holds the state `state` for that block root.
    (held : store.blockStates[sidecar.beaconBlockRoot gloas]? = some state)
    -- The KZG check of the cells against the bid commitments of `block` gives `valid`.
    (proofs : verifyDataColumnSidecarKzgProofs setup sidecar block.bidCommitments = valid) :
    -- The outcome is the chain of checks below, in order.
    validateGloasDataColumnSidecar config setup seen store gloas sidecar currentTimeMs subnetId =
      -- Ignore it if its block root and column are among the seen keys.
      .ok ((ignoreUnless (!seen.dataColumnSidecarRoots.contains
          (sidecar.beaconBlockRoot gloas, sidecar.index))
          "already seen sidecar for this block root and index").andThen fun _ =>
        -- Reject it unless `subnet` is `subnetId`.
        (rejectUnless (subnet == subnetId) "sidecar is for wrong subnet").andThen fun _ =>
        -- Ignore it if its slot is a future slot.
        (ignoreUnless (!future) "sidecar is from a future slot").andThen fun _ =>
        -- Reject it unless its slot is the slot of `block`.
        (rejectUnless (sidecar.slot gloas == block.slot)
          "sidecar's slot does not match block's slot").andThen fun _ =>
        -- Reject it unless its shape is valid for the bid commitments of `block`.
        (rejectUnless (verifyDataColumnSidecar preset config sidecar block.bidCommitments)
          "invalid sidecar").andThen fun _ =>
        -- Reject it unless the KZG check passes.
        rejectUnless valid "invalid sidecar kzg proofs") := by
  unfold validateGloasDataColumnSidecar
  simp only [subnetOf, clock, known, held, proofs, bind, Except.bind, pure, Except.pure,
    Except.mapError, ignoreUnless_andThenM, ignoreUnless_andThen, rejectUnless_andThenM,
    rejectUnless_andThen, apply_ite (Except.ok (ε := ForkChoiceError))]

/-- From Gloas, once its inputs are computed, a column sidecar is valid when every check passes. -/
theorem validateGloasDataColumnSidecar_eq_accept
    -- The subnet of the column index of the sidecar is `subnet`.
    (subnetOf : computeSubnetForDataColumnSidecar config sidecar.index = .ok subnet)
    -- The clock check gives `future`, whether the slot of the sidecar is a future slot.
    (clock : store.isFutureSlot config (sidecar.slot gloas) currentTimeMs = .ok future)
    -- The store holds the block `block` for the block root that the sidecar names.
    (known : store.blocks[sidecar.beaconBlockRoot gloas]? = some block)
    -- The store holds the state `state` for that block root.
    (held : store.blockStates[sidecar.beaconBlockRoot gloas]? = some state)
    -- The KZG check of the cells against the bid commitments of `block` gives `valid`.
    (proofs : verifyDataColumnSidecarKzgProofs setup sidecar block.bidCommitments = valid) :
    -- The sidecar is valid exactly when all the facts below hold.
    validateGloasDataColumnSidecar config setup seen store gloas sidecar currentTimeMs subnetId =
        .ok accept ↔
      -- Its block root and column are not among the seen keys.
      (sidecar.beaconBlockRoot gloas, sidecar.index) ∉ seen.dataColumnSidecarRoots ∧
        -- Its subnet `subnet` is `subnetId`.
        subnet = subnetId ∧
        -- Its slot is not a future slot.
        future = false ∧
        -- Its slot is the slot of `block`.
        sidecar.slot gloas = block.slot ∧
        -- Its shape is valid for the bid commitments of `block`.
        verifyDataColumnSidecar preset config sidecar block.bidCommitments = true ∧
        -- The KZG check passes.
        valid = true := by
  rw [validateGloasDataColumnSidecar_eq subnetOf clock known held proofs]
  simp only [Except.ok.injEq, andThen_eq_accept, ignoreUnless_eq_accept, rejectUnless_eq_accept]
  simp

/-- From Gloas a valid column sidecar matches the slot and the bid commitments of its block. -/
theorem validateGloasDataColumnSidecar_shape
    -- The store holds the block `block` for the block root that the sidecar names.
    (known : store.blocks[sidecar.beaconBlockRoot gloas]? = some block)
    -- The column sidecar is valid.
    (accepted : validateGloasDataColumnSidecar config setup seen store gloas sidecar currentTimeMs
      subnetId = .ok accept) :
    -- Its slot is the slot of `block`.
    sidecar.slot gloas = block.slot ∧
      -- It carries one cell per commitment of the bid of `block`.
      sidecar.column.data.size =
        ((block.body.signedExecutionPayloadBid gloas).message.blobKzgCommitments).data.size ∧
      -- It carries at least one cell.
      sidecar.column.data.size ≠ 0 := by
  unfold validateGloasDataColumnSidecar at accepted
  simp only [known, ignoreUnless_andThenM, rejectUnless_andThenM, bind, Except.bind] at accepted
  revert accepted
  repeat' (first | split | intro)
  all_goals simp_all [pure, Except.pure, Except.mapError, verifyDataColumnSidecar,
    DataColumnSidecar.commitments_of_gloas (gloas := gloas), BeaconBlock.bidCommitments]

end GloasColumn

/-! ## Partial column sidecars, from Fulu

A partial column sidecar is checked in three parts: its counts, its header, then its cells.
-/

section Partial

variable {headers : PartialHeaders preset fork} {root other : Root}
  {header : PartialDataColumnHeader preset fork} {sidecar : PartialDataColumnSidecar preset fork}

/-- A header recorded for a block is the header found for that block. -/
theorem PartialHeaders.find?_record_self :
    (headers.record root header).find? root = some header := by
  simp [PartialHeaders.record, PartialHeaders.find?]

/-- Recording a header for one block keeps the header found for another block. -/
theorem PartialHeaders.find?_record_of_ne (ne : other ≠ root) :
    (headers.record root header).find? other = headers.find? other := by
  unfold PartialHeaders.record PartialHeaders.find?
  have differ : (root == other) = false := by simp [Ne.symm ne]
  simp only [List.find?_cons, differ, List.find?_filter]
  congr 2
  funext entry
  by_cases same : entry.1 = other <;> simp_all

/-! ### The counts, which read nothing but the sidecar

They decide first, whatever the store holds.
-/

/-- The counts reject a sidecar as empty exactly when it has no header and no set bit. -/
theorem partialCountsOutcome_eq_empty :
    partialCountsOutcome sidecar = .reject "partial message is semantically empty" ↔
      sidecar.headers.size ≠ 1 ∧ sidecar.cellsPresentBitmap.bits.count true = 0 := by
  simp only [partialCountsOutcome, rejectUnless_andThen]
  simp +decide [rejectUnless, apply_ite (· = reject "partial message is semantically empty")]

/-- The counts reject the cells exactly when the sidecar is not empty and its cells miscount. -/
theorem partialCountsOutcome_eq_cells :
    partialCountsOutcome sidecar = .reject "number of cells does not match number of set bits" ↔
      (sidecar.headers.size = 1 ∨ sidecar.cellsPresentBitmap.bits.count true ≠ 0) ∧
        sidecar.partialColumn.data.size ≠ sidecar.cellsPresentBitmap.bits.count true := by
  simp only [partialCountsOutcome, rejectUnless_andThen]
  simp +decide [rejectUnless,
    apply_ite (· = reject "number of cells does not match number of set bits")]

/-- The counts reject the proofs exactly when the earlier counts pass and the proofs miscount. -/
theorem partialCountsOutcome_eq_proofs :
    partialCountsOutcome sidecar = .reject "number of proofs does not match number of set bits" ↔
      (sidecar.headers.size = 1 ∨ sidecar.cellsPresentBitmap.bits.count true ≠ 0) ∧
        sidecar.partialColumn.data.size = sidecar.cellsPresentBitmap.bits.count true ∧
        sidecar.kzgProofs.data.size ≠ sidecar.cellsPresentBitmap.bits.count true := by
  simp only [partialCountsOutcome, rejectUnless_andThen]
  simp +decide [rejectUnless,
    apply_ite (· = reject "number of proofs does not match number of set bits")]

/-- The counts pass exactly when the sidecar is not empty and its cells and proofs count. -/
theorem partialCountsOutcome_eq_accept :
    partialCountsOutcome sidecar = .accept ↔
      (sidecar.headers.size = 1 ∨ sidecar.cellsPresentBitmap.bits.count true ≠ 0) ∧
        sidecar.partialColumn.data.size = sidecar.cellsPresentBitmap.bits.count true ∧
        sidecar.kzgProofs.data.size = sidecar.cellsPresentBitmap.bits.count true := by
  simp only [partialCountsOutcome, andThen_eq_accept, rejectUnless_eq_accept]
  simp

/-- The counts never ignore a sidecar. -/
theorem partialCountsOutcome_ne_ignore {reason : String} :
    partialCountsOutcome sidecar ≠ .ignore reason := by
  simp only [partialCountsOutcome, ne_eq, andThen_eq_ignore, rejectUnless_ne_ignore, false_or,
    and_false, not_false_eq_true]

/-- An empty partial sidecar: no bit, no cell, no proof and no header. -/
def emptyPartialSidecar : PartialDataColumnSidecar preset fork :=
  { cellsPresentBitmap := ⟨#[], Serialization.Ssz.withinBound_zero _⟩
    partialColumn := ⟨#[], Serialization.Ssz.withinBound_zero _⟩
    kzgProofs := ⟨#[], Serialization.Ssz.withinBound_zero _⟩
    header := fun _ => ⟨#[], by simp⟩ }

/-- An empty partial sidecar is rejected as empty, so that reason can occur. -/
theorem partialCountsOutcome_emptyPartialSidecar :
    partialCountsOutcome (emptyPartialSidecar (preset := preset) (fork := fork)) =
      .reject "partial message is semantically empty" :=
  partialCountsOutcome_eq_empty.mpr
    (by simp only [emptyPartialSidecar, PartialDataColumnSidecar.headers]; split <;> simp)

/-- Before Gloas, a partial sidecar with only a header passes the counts.

So their accept case can occur. -/
theorem partialCountsOutcome_header_only (before : fork < .glamsterdam) :
    partialCountsOutcome { (emptyPartialSidecar : PartialDataColumnSidecar preset fork) with
      header := fun _ => ⟨#[header], by simp⟩ } = .accept :=
  partialCountsOutcome_eq_accept.mpr
    (by simp [emptyPartialSidecar, PartialDataColumnSidecar.headers, before])

/-- In the minimal preset, one set bit with no cell is rejected for its cell count. -/
theorem partialCountsOutcome_bit_without_cell :
    partialCountsOutcome
        { (emptyPartialSidecar : PartialDataColumnSidecar Preset.minimal fork) with
          cellsPresentBitmap :=
            ⟨#[true], Serialization.Ssz.withinBound_forkLimit_same (by decide)⟩ } =
      .reject "number of cells does not match number of set bits" :=
  partialCountsOutcome_eq_cells.mpr (by simp [emptyPartialSidecar])

/-! ### The header, against the headers seen and the store -/

variable {config : Config} {setup : TrustedSetup} {currentTimeMs : UInt64}
  {blockRoot : Root} {future : Bool} {finalizedSlot : Slot} {parent : BeaconBlock preset fork}
  {parentState state : BeaconState preset fork} {proposer : Validator} {valid kzgValid : Bool}
  {finalizedBlock : Root} {expected : ValidatorIndex}
  {columnIndex : DataAvailability.ColumnIndex}

/-- A first check that passes leaves the next check, before a chain that may fail. -/
theorem andThen_andThenM {first : ValidationResult} {next : Unit → ValidationResult}
    {rest : Unit → Except ForkChoiceError ValidationResult} :
    (first.andThen next).andThenM rest = first.andThenM fun _ => (next ()).andThenM rest := by
  cases first <;> rfl

/-- The checks of a partial header that read only the headers seen and the header, in order. -/
def partialHeaderPrechecks (config : Config) (headers : PartialHeaders preset fork) (root : Root)
    (header : PartialDataColumnHeader preset fork) (blockRoot : Root) : ValidationResult :=
  (rejectUnless ((headers.find? root).all (· == header))
    "header differs from previously validated header").andThen fun _ =>
  (rejectUnless (blockRoot == root)
    "header's block root does not match group id's block root").andThen fun _ =>
  (rejectUnless (header.kzgCommitments.data.size != 0)
    "header's kzg_commitments is empty").andThen fun _ =>
  rejectUnless (decide (header.kzgCommitments.data.size ≤ (config.getBlobParameters
      (computeEpochAtSlot preset header.signedBlockHeader.message.slot)).maxBlobsPerBlock.toNat))
    "header's kzg_commitments is too long"

/-- A partial header runs its checks that read no store first, then the checks of a header. -/
theorem partialHeaderOutcome_eq_prechecks
    -- The hash tree root of the block header of `header` is `blockRoot`.
    (hash : Serialization.Ssz.SszType.hashTreeRoot header.signedBlockHeader.message =
      .ok blockRoot) :
    -- Whatever the store holds, the outcome of the header is the chain below.
    partialHeaderOutcome config checks headers store root header currentTimeMs =
      -- First come the checks that read only the headers seen and the header.
      (partialHeaderPrechecks config headers root header blockRoot).andThenM fun _ =>
        -- Then come the checks of a signed header.
        validateSidecarHeader config checks store "header" "header" header.signedBlockHeader
          currentTimeMs fun _ =>
        -- The data proofs that those checks run reject it unless its branch reaches its body root.
        pure (rejectUnless (verifyPartialDataColumnHeaderInclusionProof preset header)
          "invalid header inclusion proof") := by
  unfold partialHeaderOutcome partialHeaderPrechecks
  simp only [hash, bind, Except.bind, Except.mapError, andThen_andThenM]

/-- A header that fails a check reading no store gets its outcome, whatever the store holds.

This holds once the root of its block is computed. -/
theorem partialHeaderOutcome_of_prechecks
    (hash : Serialization.Ssz.SszType.hashTreeRoot header.signedBlockHeader.message =
      .ok blockRoot)
    (failed : partialHeaderPrechecks config headers root header blockRoot ≠ .accept) :
    partialHeaderOutcome config checks headers store root header currentTimeMs =
      .ok (partialHeaderPrechecks config headers root header blockRoot) := by
  rw [partialHeaderOutcome_eq_prechecks hash, andThenM_of_ne_accept failed]
  rfl

/-- Once its inputs are computed, the outcome of a partial header is its chain of checks. -/
theorem partialHeaderOutcome_eq
    -- The hash tree root of the block header of `header` is `blockRoot`.
    (hash : Serialization.Ssz.SszType.hashTreeRoot header.signedBlockHeader.message =
      .ok blockRoot)
    -- The clock check gives `future`, whether the slot of `header` is a future slot.
    (clock : store.isFutureSlot config header.signedBlockHeader.message.slot currentTimeMs =
      .ok future)
    -- The finalized epoch starts at slot `finalizedSlot`.
    (start : computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok finalizedSlot)
    -- The store holds the block `parent` for the parent root of the header.
    (known : store.blocks[header.signedBlockHeader.message.parentRoot]? = some parent)
    -- The store holds the state `parentState` for that parent root.
    (parentKnown : store.blockStates[header.signedBlockHeader.message.parentRoot]? =
      some parentState)
    -- The state after the head is `state`.
    (head : store.headState config = .ok state)
    -- The proposer index of the header names the validator `proposer` of `state`.
    (found : state.validators.data[header.signedBlockHeader.message.proposerIndex.toNat]? =
      some proposer)
    -- The check of the proposer signature on the header gives `valid`.
    (signature : isValidSignatureAtSlot config checks state DOMAIN_BEACON_PROPOSER
      header.signedBlockHeader.message.slot header.signedBlockHeader.message proposer.pubkey
      header.signedBlockHeader.signature = .ok valid)
    -- The ancestor of the parent at the start of the finalized epoch has root `finalizedBlock`.
    (checkpoint : store.getCheckpointBlock header.signedBlockHeader.message.parentRoot
      store.finalizedCheckpoint.epoch = .ok finalizedBlock)
    -- The expected proposer of the slot of the header, from `parentState`, is `expected`.
    (proposerOf : expectedProposer config checks parentState
      header.signedBlockHeader.message.slot = .ok expected) :
    -- The outcome is the chain of checks below, in order.
    partialHeaderOutcome config checks headers store root header currentTimeMs =
      -- Reject it unless it equals the header recorded for `root`, if any; no store is read yet.
      .ok ((rejectUnless ((headers.find? root).all (· == header))
          "header differs from previously validated header").andThen fun _ =>
        -- Reject it unless `blockRoot` is `root`.
        (rejectUnless (blockRoot == root)
          "header's block root does not match group id's block root").andThen fun _ =>
        -- Reject it unless it carries at least one commitment.
        (rejectUnless (header.kzgCommitments.data.size != 0)
          "header's kzg_commitments is empty").andThen fun _ =>
        -- Reject it unless it carries at most as many commitments as the blob limit of its epoch.
        (rejectUnless (decide (header.kzgCommitments.data.size ≤ (config.getBlobParameters
        (computeEpochAtSlot preset header.signedBlockHeader.message.slot)).maxBlobsPerBlock.toNat))
          "header's kzg_commitments is too long").andThen fun _ =>
        -- Ignore it if its slot is a future slot.
        (ignoreUnless (!future) "header is from a future slot").andThen fun _ =>
        -- Ignore it unless its slot is after `finalizedSlot`.
        (ignoreUnless (decide (finalizedSlot < header.signedBlockHeader.message.slot))
          "header is not from a slot greater than the latest finalized slot").andThen fun _ =>
        -- Reject it unless the proposer signature is valid.
        (rejectUnless valid "invalid proposer signature on header").andThen fun _ =>
        -- Reject it unless its slot is after the slot of `parent`.
        (rejectUnless (decide (parent.slot < header.signedBlockHeader.message.slot))
          "header is not from a higher slot than its parent").andThen fun _ =>
        -- Reject it unless `finalizedBlock` is the root of the finalized checkpoint.
        (rejectUnless (finalizedBlock == store.finalizedCheckpoint.root)
          "finalized checkpoint is not an ancestor of header's block").andThen fun _ =>
        -- Reject it unless its branch climbs from its commitments root to its body root.
        (rejectUnless (verifyPartialDataColumnHeaderInclusionProof preset header)
          "invalid header inclusion proof").andThen fun _ =>
        -- Reject it unless its proposer index is `expected`.
        rejectUnless (header.signedBlockHeader.message.proposerIndex == expected)
          "header proposer_index does not match expected proposer") := by
  have chain := validateSidecarHeader_eq (noun := "header") (signedNoun := "header")
    (proofs := fun _ => pure (rejectUnless (verifyPartialDataColumnHeaderInclusionProof preset
      header) "invalid header inclusion proof")) clock start known parentKnown head found
    signature checkpoint rfl proposerOf
  unfold partialHeaderOutcome
  simp only [chain]
  simp only [hash, bind, Except.bind, pure, Except.pure, Except.mapError, ignoreUnless_andThen,
    rejectUnless_andThenM, rejectUnless_andThen, apply_ite (Except.ok (ε := ForkChoiceError))]
  simp only [toString, String.reduceAppend]

/-- Once its inputs are computed, a partial header is valid exactly when every check passes. -/
theorem partialHeaderOutcome_eq_accept
    -- The hash tree root of the block header of `header` is `blockRoot`.
    (hash : Serialization.Ssz.SszType.hashTreeRoot header.signedBlockHeader.message =
      .ok blockRoot)
    -- The clock check gives `future`, whether the slot of `header` is a future slot.
    (clock : store.isFutureSlot config header.signedBlockHeader.message.slot currentTimeMs =
      .ok future)
    -- The finalized epoch starts at slot `finalizedSlot`.
    (start : computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok finalizedSlot)
    -- The store holds the block `parent` for the parent root of the header.
    (known : store.blocks[header.signedBlockHeader.message.parentRoot]? = some parent)
    -- The store holds the state `parentState` for that parent root.
    (parentKnown : store.blockStates[header.signedBlockHeader.message.parentRoot]? =
      some parentState)
    -- The state after the head is `state`.
    (head : store.headState config = .ok state)
    -- The proposer index of the header names the validator `proposer` of `state`.
    (found : state.validators.data[header.signedBlockHeader.message.proposerIndex.toNat]? =
      some proposer)
    -- The check of the proposer signature on the header gives `valid`.
    (signature : isValidSignatureAtSlot config checks state DOMAIN_BEACON_PROPOSER
      header.signedBlockHeader.message.slot header.signedBlockHeader.message proposer.pubkey
      header.signedBlockHeader.signature = .ok valid)
    -- The ancestor of the parent at the start of the finalized epoch has root `finalizedBlock`.
    (checkpoint : store.getCheckpointBlock header.signedBlockHeader.message.parentRoot
      store.finalizedCheckpoint.epoch = .ok finalizedBlock)
    -- The expected proposer of the slot of the header, from `parentState`, is `expected`.
    (proposerOf : expectedProposer config checks parentState
      header.signedBlockHeader.message.slot = .ok expected) :
    -- The header is valid exactly when all the facts below hold.
    partialHeaderOutcome config checks headers store root header currentTimeMs = .ok accept ↔
      -- It equals the header recorded for `root`, if any.
      (∀ prior, headers.find? root = some prior → prior = header) ∧
        -- The block root `blockRoot` is `root`.
        blockRoot = root ∧
        -- It carries at least one commitment.
        header.kzgCommitments.data.size ≠ 0 ∧
        -- It carries at most as many commitments as the blob limit of its epoch.
        header.kzgCommitments.data.size ≤ (config.getBlobParameters
        (computeEpochAtSlot preset header.signedBlockHeader.message.slot)).maxBlobsPerBlock.toNat ∧
        -- Its slot is not a future slot.
        future = false ∧
        -- Its slot is after `finalizedSlot`.
        finalizedSlot < header.signedBlockHeader.message.slot ∧
        -- The proposer signature is valid.
        valid = true ∧
        -- Its slot is after the slot of `parent`.
        parent.slot < header.signedBlockHeader.message.slot ∧
        -- The root of the finalized checkpoint is `finalizedBlock`.
        finalizedBlock = store.finalizedCheckpoint.root ∧
        -- Its branch climbs from its commitments root to its body root.
        verifyPartialDataColumnHeaderInclusionProof preset header = true ∧
        -- Its proposer index is `expected`.
        header.signedBlockHeader.message.proposerIndex = expected := by
  rw [partialHeaderOutcome_eq hash clock start known parentKnown head found signature checkpoint
    proposerOf]
  simp only [Except.ok.injEq, andThen_eq_accept, ignoreUnless_eq_accept, rejectUnless_eq_accept]
  cases headers.find? root <;> simp

/-- Once its inputs are computed, a partial header is ignored exactly when the clock ignores it. -/
theorem partialHeaderOutcome_ignored
    -- The hash tree root of the block header of `header` is `blockRoot`.
    (hash : Serialization.Ssz.SszType.hashTreeRoot header.signedBlockHeader.message =
      .ok blockRoot)
    -- The clock check gives `future`, whether the slot of `header` is a future slot.
    (clock : store.isFutureSlot config header.signedBlockHeader.message.slot currentTimeMs =
      .ok future)
    -- The finalized epoch starts at slot `finalizedSlot`.
    (start : computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok finalizedSlot)
    -- The store holds the block `parent` for the parent root of the header.
    (known : store.blocks[header.signedBlockHeader.message.parentRoot]? = some parent)
    -- The store holds the state `parentState` for that parent root.
    (parentKnown : store.blockStates[header.signedBlockHeader.message.parentRoot]? =
      some parentState)
    -- The state after the head is `state`.
    (head : store.headState config = .ok state)
    -- The proposer index of the header names the validator `proposer` of `state`.
    (found : state.validators.data[header.signedBlockHeader.message.proposerIndex.toNat]? =
      some proposer)
    -- The check of the proposer signature on the header gives `valid`.
    (signature : isValidSignatureAtSlot config checks state DOMAIN_BEACON_PROPOSER
      header.signedBlockHeader.message.slot header.signedBlockHeader.message proposer.pubkey
      header.signedBlockHeader.signature = .ok valid)
    -- The ancestor of the parent at the start of the finalized epoch has root `finalizedBlock`.
    (checkpoint : store.getCheckpointBlock header.signedBlockHeader.message.parentRoot
      store.finalizedCheckpoint.epoch = .ok finalizedBlock)
    -- The expected proposer of the slot of the header, from `parentState`, is `expected`.
    (proposerOf : expectedProposer config checks parentState
      header.signedBlockHeader.message.slot = .ok expected) :
    -- The header is ignored, for some reason, exactly when the facts below hold.
    (∃ reason, partialHeaderOutcome config checks headers store root header currentTimeMs =
        .ok (.ignore reason)) ↔
      -- It equals the header recorded for `root`, if any.
      (∀ prior, headers.find? root = some prior → prior = header) ∧
        -- The block root `blockRoot` is `root`.
        blockRoot = root ∧
        -- It carries at least one commitment.
        header.kzgCommitments.data.size ≠ 0 ∧
        -- It carries at most as many commitments as the blob limit of its epoch.
        header.kzgCommitments.data.size ≤ (config.getBlobParameters
        (computeEpochAtSlot preset header.signedBlockHeader.message.slot)).maxBlobsPerBlock.toNat ∧
        -- Its slot is a future slot, or at most `finalizedSlot`.
        (future = true ∨ header.signedBlockHeader.message.slot ≤ finalizedSlot) := by
  rw [partialHeaderOutcome_eq hash clock start known parentKnown head found signature checkpoint
    proposerOf]
  simp only [Except.ok.injEq, andThen_eq_ignore, ignoreUnless_eq_ignore, rejectUnless_ne_ignore,
    ignoreUnless_eq_accept, rejectUnless_eq_accept]
  cases headers.find? root <;> simp [UInt64.not_lt] <;> grind

/-- Once its inputs are computed, a partial header is rejected exactly when a check rejects it. -/
theorem partialHeaderOutcome_rejected
    -- The hash tree root of the block header of `header` is `blockRoot`.
    (hash : Serialization.Ssz.SszType.hashTreeRoot header.signedBlockHeader.message =
      .ok blockRoot)
    -- The clock check gives `future`, whether the slot of `header` is a future slot.
    (clock : store.isFutureSlot config header.signedBlockHeader.message.slot currentTimeMs =
      .ok future)
    -- The finalized epoch starts at slot `finalizedSlot`.
    (start : computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok finalizedSlot)
    -- The store holds the block `parent` for the parent root of the header.
    (known : store.blocks[header.signedBlockHeader.message.parentRoot]? = some parent)
    -- The store holds the state `parentState` for that parent root.
    (parentKnown : store.blockStates[header.signedBlockHeader.message.parentRoot]? =
      some parentState)
    -- The state after the head is `state`.
    (head : store.headState config = .ok state)
    -- The proposer index of the header names the validator `proposer` of `state`.
    (found : state.validators.data[header.signedBlockHeader.message.proposerIndex.toNat]? =
      some proposer)
    -- The check of the proposer signature on the header gives `valid`.
    (signature : isValidSignatureAtSlot config checks state DOMAIN_BEACON_PROPOSER
      header.signedBlockHeader.message.slot header.signedBlockHeader.message proposer.pubkey
      header.signedBlockHeader.signature = .ok valid)
    -- The ancestor of the parent at the start of the finalized epoch has root `finalizedBlock`.
    (checkpoint : store.getCheckpointBlock header.signedBlockHeader.message.parentRoot
      store.finalizedCheckpoint.epoch = .ok finalizedBlock)
    -- The expected proposer of the slot of the header, from `parentState`, is `expected`.
    (proposerOf : expectedProposer config checks parentState
      header.signedBlockHeader.message.slot = .ok expected) :
    -- The header is rejected, for some reason, exactly in one of the cases below.
    (∃ reason, partialHeaderOutcome config checks headers store root header currentTimeMs =
        .ok (.reject reason)) ↔
      -- Either a header other than it is recorded for `root`.
      (∃ prior, headers.find? root = some prior ∧ prior ≠ header) ∨
        -- Or the block root `blockRoot` is not `root`.
        blockRoot ≠ root ∨
        -- Or it carries no commitment.
        header.kzgCommitments.data.size = 0 ∨
        -- Or it carries more commitments than the blob limit of the epoch of its slot.
        (config.getBlobParameters (computeEpochAtSlot preset
          header.signedBlockHeader.message.slot)).maxBlobsPerBlock.toNat <
          header.kzgCommitments.data.size ∨
        -- Or its slot is not a future slot, and the two facts below hold.
        (future = false ∧
          -- Its slot is after `finalizedSlot`.
          finalizedSlot < header.signedBlockHeader.message.slot ∧
          -- And either the proposer signature is invalid.
          (valid = false ∨
            -- Or its slot is at most the slot of `parent`.
            header.signedBlockHeader.message.slot ≤ parent.slot ∨
            -- Or the root of the finalized checkpoint is not `finalizedBlock`.
            finalizedBlock ≠ store.finalizedCheckpoint.root ∨
            -- Or its branch fails to climb from its commitments root to its body root.
            verifyPartialDataColumnHeaderInclusionProof preset header = false ∨
            -- Or its proposer index is not `expected`.
            header.signedBlockHeader.message.proposerIndex ≠ expected)) := by
  have accepted := partialHeaderOutcome_eq_accept (headers := headers) (root := root)
    hash clock start known parentKnown head found signature checkpoint proposerOf
  have ignored := partialHeaderOutcome_ignored (headers := headers) (root := root)
    hash clock start known parentKnown head found signature checkpoint proposerOf
  rw [partialHeaderOutcome_eq hash clock start known parentKnown head found signature checkpoint
    proposerOf] at accepted ignored ⊢
  generalize ValidationResult.andThen _ _ = outcome at accepted ignored ⊢
  cases outcome <;> simp [UInt64.not_le] at accepted ignored ⊢ <;> grind

/-! ### The cells, against the header recorded for their block -/

/-- Cells whose block has no recorded header are ignored. -/
theorem partialCellsOutcome_of_unknown (unknown : headers.find? root = none) :
    partialCellsOutcome config setup headers store root sidecar currentTimeMs columnIndex =
      .ok (.ignore "valid corresponding header has not been seen") := by
  simp [partialCellsOutcome, unknown, pure, Except.pure]

/-- Once their inputs are computed, the outcome of cells is their chain of checks, in order. -/
theorem partialCellsOutcome_eq
    -- The header recorded for the block root `root` is `header`.
    (recorded : headers.find? root = some header)
    -- The clock check gives `future`, whether the slot of `header` is a future slot.
    (clock : store.isFutureSlot config header.signedBlockHeader.message.slot currentTimeMs =
      .ok future)
    -- The finalized epoch starts at slot `finalizedSlot`.
    (start : computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok finalizedSlot)
    -- The KZG check of the cells against the commitments of `header` gives `kzgValid`.
    (kzg : verifyPartialDataColumnSidecarKzgProofs setup sidecar header.kzgCommitments
      columnIndex = kzgValid) :
    -- The outcome is the chain of checks below, in order.
    partialCellsOutcome config setup headers store root sidecar currentTimeMs columnIndex =
      -- Ignore it if the slot of `header` is a future slot.
      .ok ((ignoreUnless (!future) "corresponding header is from a future slot").andThen fun _ =>
        -- Ignore it unless the slot of `header` is after `finalizedSlot`.
        (ignoreUnless (decide (finalizedSlot < header.signedBlockHeader.message.slot))
          "corresponding header is not from a slot greater than the latest finalized slot").andThen
          fun _ =>
        -- Reject it unless its bitmap has one bit per commitment of `header`.
        (rejectUnless (sidecar.cellsPresentBitmap.bits.size == header.kzgCommitments.data.size)
          "bitmap length does not match commitments length").andThen fun _ =>
        -- Reject it unless the KZG check passes.
        rejectUnless kzgValid "invalid sidecar kzg proofs") := by
  unfold partialCellsOutcome
  simp only [recorded, clock, start, kzg, bind, Except.bind, pure, Except.pure, Except.mapError,
    ignoreUnless_andThenM, ignoreUnless_andThen, rejectUnless_andThenM, rejectUnless_andThen,
    apply_ite (Except.ok (ε := ForkChoiceError))]

/-- Once their inputs are computed, cells are valid exactly when every check passes. -/
theorem partialCellsOutcome_eq_accept
    -- The header recorded for the block root `root` is `header`.
    (recorded : headers.find? root = some header)
    -- The clock check gives `future`, whether the slot of `header` is a future slot.
    (clock : store.isFutureSlot config header.signedBlockHeader.message.slot currentTimeMs =
      .ok future)
    -- The finalized epoch starts at slot `finalizedSlot`.
    (start : computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok finalizedSlot)
    -- The KZG check of the cells against the commitments of `header` gives `kzgValid`.
    (kzg : verifyPartialDataColumnSidecarKzgProofs setup sidecar header.kzgCommitments
      columnIndex = kzgValid) :
    -- The cells are valid exactly when all the facts below hold.
    partialCellsOutcome config setup headers store root sidecar currentTimeMs columnIndex =
        .ok accept ↔
      -- The slot of `header` is not a future slot.
      future = false ∧
        -- The slot of `header` is after `finalizedSlot`.
        finalizedSlot < header.signedBlockHeader.message.slot ∧
        -- The bitmap has one bit per commitment of `header`.
        sidecar.cellsPresentBitmap.bits.size = header.kzgCommitments.data.size ∧
        -- The KZG check passes.
        kzgValid = true := by
  rw [partialCellsOutcome_eq recorded clock start kzg]
  simp only [Except.ok.injEq, andThen_eq_accept, ignoreUnless_eq_accept, rejectUnless_eq_accept]
  grind

/-- Once their inputs are computed, cells are ignored exactly when the clock ignores them. -/
theorem partialCellsOutcome_ignored
    -- The header recorded for the block root `root` is `header`.
    (recorded : headers.find? root = some header)
    -- The clock check gives `future`, whether the slot of `header` is a future slot.
    (clock : store.isFutureSlot config header.signedBlockHeader.message.slot currentTimeMs =
      .ok future)
    -- The finalized epoch starts at slot `finalizedSlot`.
    (start : computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok finalizedSlot)
    -- The KZG check of the cells against the commitments of `header` gives `kzgValid`.
    (kzg : verifyPartialDataColumnSidecarKzgProofs setup sidecar header.kzgCommitments
      columnIndex = kzgValid) :
    -- The cells are ignored, for some reason, exactly in one of two cases.
    (∃ reason, partialCellsOutcome config setup headers store root sidecar currentTimeMs
        columnIndex = .ok (.ignore reason)) ↔
      -- Either the slot of `header` is a future slot.
      future = true ∨
        -- Or the slot of `header` is at most `finalizedSlot`.
        header.signedBlockHeader.message.slot ≤ finalizedSlot := by
  rw [partialCellsOutcome_eq recorded clock start kzg]
  simp only [Except.ok.injEq, andThen_eq_ignore, ignoreUnless_eq_ignore, rejectUnless_ne_ignore,
    ignoreUnless_eq_accept, rejectUnless_eq_accept]
  simp [UInt64.not_lt]
  grind

/-- Once their inputs are computed, cells are rejected exactly when a later check rejects them. -/
theorem partialCellsOutcome_rejected
    -- The header recorded for the block root `root` is `header`.
    (recorded : headers.find? root = some header)
    -- The clock check gives `future`, whether the slot of `header` is a future slot.
    (clock : store.isFutureSlot config header.signedBlockHeader.message.slot currentTimeMs =
      .ok future)
    -- The finalized epoch starts at slot `finalizedSlot`.
    (start : computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok finalizedSlot)
    -- The KZG check of the cells against the commitments of `header` gives `kzgValid`.
    (kzg : verifyPartialDataColumnSidecarKzgProofs setup sidecar header.kzgCommitments
      columnIndex = kzgValid) :
    -- The cells are rejected, for some reason, exactly when the facts below hold.
    (∃ reason, partialCellsOutcome config setup headers store root sidecar currentTimeMs
        columnIndex = .ok (.reject reason)) ↔
      -- The slot of `header` is not a future slot.
      future = false ∧
        -- The slot of `header` is after `finalizedSlot`.
        finalizedSlot < header.signedBlockHeader.message.slot ∧
        -- And either the bitmap does not have one bit per commitment of `header`.
        (sidecar.cellsPresentBitmap.bits.size ≠ header.kzgCommitments.data.size ∨
          -- Or the KZG check fails.
          kzgValid = false) := by
  have accepted := partialCellsOutcome_eq_accept (setup := setup) (sidecar := sidecar)
    recorded clock start kzg
  have ignored := partialCellsOutcome_ignored (setup := setup) (sidecar := sidecar)
    recorded clock start kzg
  rw [partialCellsOutcome_eq recorded clock start kzg] at accepted ignored ⊢
  generalize ValidationResult.andThen _ _ = outcome at accepted ignored ⊢
  cases outcome <;> simp [UInt64.not_le] at accepted ignored ⊢ <;> grind

/-! ### The whole rule: counts, then header, then cells -/

variable {fulu : .fusaka ≤ fork ∧ fork < .glamsterdam} {group : PartialDataColumnGroupID fork}
  {outcome : ValidationResult}

/-- A sidecar whose counts fail gets their outcome, and the headers stay as they were.

The counts come first, so this holds whatever the store and the headers are. -/
theorem validatePartialDataColumnSidecar_of_counts
    (counts : partialCountsOutcome sidecar ≠ .accept) :
    validatePartialDataColumnSidecar config checks setup headers store fulu sidecar currentTimeMs
        group columnIndex =
      .ok (partialCountsOutcome sidecar, headers) := by
  unfold validatePartialDataColumnSidecar
  generalize partialCountsOutcome sidecar = first at counts ⊢
  cases first <;> simp_all [pure, Except.pure]

/-- A sidecar with a header that its checks do not accept gets their outcome. -/
theorem validatePartialDataColumnSidecar_of_header_not_accept
    -- The counts of the sidecar pass.
    (counts : partialCountsOutcome sidecar = .accept)
    -- The first header of the sidecar is `header`.
    (present : sidecar.headers[0]? = some header)
    -- The checks of `header` for the block root of the group give `outcome`.
    (checked : partialHeaderOutcome config checks headers store group.beaconBlockRoot header
      currentTimeMs = .ok outcome)
    -- That outcome is not accept.
    (notAccepted : outcome ≠ .accept) :
    -- The rule gives, with no error, `outcome` and the headers as they were, whatever the cells.
    validatePartialDataColumnSidecar config checks setup headers store fulu sidecar currentTimeMs
        group columnIndex =
      .ok (outcome, headers) := by
  unfold validatePartialDataColumnSidecar
  cases outcome <;> simp_all [bind, Except.bind, pure, Except.pure]

/-- A sidecar with a header that its checks accept records that header before its cells. -/
theorem validatePartialDataColumnSidecar_of_header_accept
    -- The counts of the sidecar pass.
    (counts : partialCountsOutcome sidecar = .accept)
    -- The first header of the sidecar is `header`.
    (present : sidecar.headers[0]? = some header)
    -- The checks of `header` for the block root of the group accept it.
    (checked : partialHeaderOutcome config checks headers store group.beaconBlockRoot header
      currentTimeMs = .ok .accept) :
    -- The rule gives the outcome below, with the headers after recording `header`.
    validatePartialDataColumnSidecar config checks setup headers store fulu sidecar currentTimeMs
        group columnIndex =
      -- With no set bit, the sidecar is valid.
      (if sidecar.cellsPresentBitmap.bits.count true = 0 then .ok .accept else
        -- Otherwise the outcome is that of the cells, against the headers after recording.
        partialCellsOutcome config setup (headers.record group.beaconBlockRoot header) store
          group.beaconBlockRoot sidecar currentTimeMs columnIndex).map
        (·, headers.record group.beaconBlockRoot header) := by
  unfold validatePartialDataColumnSidecar
  simp only [counts, present, checked, bind, Except.bind, pure, Except.pure]
  split
  · rfl
  · cases partialCellsOutcome config setup (headers.record group.beaconBlockRoot header) store
      group.beaconBlockRoot sidecar currentTimeMs columnIndex <;> rfl

/-- A sidecar with no header is the outcome of its cells, and the headers stay as they were. -/
theorem validatePartialDataColumnSidecar_of_no_header
    -- The counts of the sidecar pass.
    (counts : partialCountsOutcome sidecar = .accept)
    -- The sidecar carries no header.
    (absent : sidecar.headers[0]? = none) :
    -- The rule gives the outcome below, and the headers stay as they were.
    validatePartialDataColumnSidecar config checks setup headers store fulu sidecar currentTimeMs
        group columnIndex =
      -- With no set bit, the sidecar is valid.
      (if sidecar.cellsPresentBitmap.bits.count true = 0 then .ok .accept else
        -- Otherwise the outcome is that of the cells, against the headers as they were.
        partialCellsOutcome config setup headers store group.beaconBlockRoot sidecar
          currentTimeMs columnIndex).map (·, headers) := by
  unfold validatePartialDataColumnSidecar
  simp only [counts, absent, bind, Except.bind, pure, Except.pure]
  split
  · rfl
  · cases partialCellsOutcome config setup headers store group.beaconBlockRoot sidecar
      currentTimeMs columnIndex <;> rfl

/-- A header that its checks accept stays recorded whatever its cells give. -/
theorem validatePartialDataColumnSidecar_records_header {after : PartialHeaders preset fork}
    -- The counts of the sidecar pass.
    (counts : partialCountsOutcome sidecar = .accept)
    -- The first header of the sidecar is `header`.
    (present : sidecar.headers[0]? = some header)
    -- The checks of `header` for the block root of the group accept it.
    (checked : partialHeaderOutcome config checks headers store group.beaconBlockRoot header
      currentTimeMs = .ok .accept)
    -- The rule gives the outcome `outcome` and the headers `after`.
    (run : validatePartialDataColumnSidecar config checks setup headers store fulu sidecar
      currentTimeMs group columnIndex = .ok (outcome, after)) :
    -- The headers `after` are those with `header` recorded, even if the cells fail.
    after = headers.record group.beaconBlockRoot header := by
  rw [validatePartialDataColumnSidecar_of_header_accept counts present checked] at run
  split at run
  · simp_all [Except.map]
  · cases cells : partialCellsOutcome config setup (headers.record group.beaconBlockRoot header)
      store group.beaconBlockRoot sidecar currentTimeMs columnIndex <;>
      simp_all [Except.map]

/-- The validation outcome and updated partial-header cache for one partial sidecar. -/
private abbrev PartialAnswer (preset : Preset) (fork : Fork) :=
  Except ForkChoiceError (ValidationResult × PartialHeaders preset fork)

/-- Read the validation verdict and the cached header at one block root. -/
private def readPartialAnswerAt (key : Root) (answer : PartialAnswer preset fork) :
    Except ForkChoiceError (ValidationResult × Option (PartialDataColumnHeader preset fork)) :=
  answer.map fun pair => (pair.1, pair.2.find? key)

/-- Two partial-sidecar checks agree at `key`, keep every other root, and never overwrite `key`. -/
private def PartialReadsLocal (key : Root) (headers : PartialHeaders preset fork)
    (left right : PartialAnswer preset fork) : Prop :=
  readPartialAnswerAt key left = readPartialAnswerAt key right ∧
    ∀ outcome after, left = .ok (outcome, after) →
      (∀ other : Root, other ≠ key → after.find? other = headers.find? other) ∧
      (∀ existing, headers.find? key = some existing → after.find? key = some existing)

/-- Keeping the cache unchanged preserves locality when both caches agree at `key`. -/
private theorem partialReadsLocal_keep {otherHeaders : PartialHeaders preset fork} {key : Root}
    (same : headers.find? key = otherHeaders.find? key)
    (result : Except ForkChoiceError ValidationResult) :
    PartialReadsLocal key headers (result.map (·, headers)) (result.map (·, otherHeaders)) := by
  cases result <;> simp [PartialReadsLocal, readPartialAnswerAt, Except.map, same]

/-- Recording a header compatible with the cached entry preserves locality at `key`. -/
private theorem partialReadsLocal_record {otherHeaders : PartialHeaders preset fork} {key : Root}
    {recorded : PartialDataColumnHeader preset fork}
    (result : Except ForkChoiceError ValidationResult)
    (agrees : (headers.find? key).all (· == recorded) = true) :
    PartialReadsLocal key headers (result.map (·, headers.record key recorded))
      (result.map (·, otherHeaders.record key recorded)) := by
  cases result with
  | error => simp [PartialReadsLocal, readPartialAnswerAt, Except.map]
  | ok verdict =>
    refine ⟨?_, ?_⟩
    · simp [readPartialAnswerAt, Except.map, PartialHeaders.find?_record_self]
    · intro outcome after eq
      change Except.ok (verdict, headers.record key recorded) =
        Except.ok (ε := ForkChoiceError) (outcome, after) at eq
      cases eq
      refine ⟨fun _ ne => PartialHeaders.find?_record_of_ne ne, ?_⟩
      intro existing found
      rw [found, Option.all_some, beq_iff_eq] at agrees
      rw [agrees, PartialHeaders.find?_record_self]

/-- Validating a Fulu partial sidecar reads and writes only its own block root. -/
private theorem validatePartialDataColumnSidecar_local {otherHeaders : PartialHeaders preset fork}
    (same : headers.find? group.beaconBlockRoot = otherHeaders.find? group.beaconBlockRoot) :
    PartialReadsLocal group.beaconBlockRoot headers
      (validatePartialDataColumnSidecar config checks setup headers store fulu sidecar
        currentTimeMs group columnIndex)
      (validatePartialDataColumnSidecar config checks setup otherHeaders store fulu sidecar
        currentTimeMs group columnIndex) := by
  by_cases counts : partialCountsOutcome sidecar = .accept
  case neg =>
    rw [validatePartialDataColumnSidecar_of_counts counts,
      validatePartialDataColumnSidecar_of_counts counts]
    exact partialReadsLocal_keep same (.ok _)
  cases present : sidecar.headers[0]? with
  | none =>
    rw [validatePartialDataColumnSidecar_of_no_header counts present,
      validatePartialDataColumnSidecar_of_no_header counts present]
    have cells : partialCellsOutcome config setup headers store group.beaconBlockRoot sidecar
          currentTimeMs columnIndex =
        partialCellsOutcome config setup otherHeaders store group.beaconBlockRoot sidecar
          currentTimeMs columnIndex := by
      unfold partialCellsOutcome
      rw [same]
    rw [cells]
    exact partialReadsLocal_keep same _
  | some firstHeader =>
    have headerSame : partialHeaderOutcome config checks headers store group.beaconBlockRoot
          firstHeader currentTimeMs =
        partialHeaderOutcome config checks otherHeaders store group.beaconBlockRoot
          firstHeader currentTimeMs := by
      unfold partialHeaderOutcome
      rw [same]
    cases checked : partialHeaderOutcome config checks headers store group.beaconBlockRoot
        firstHeader currentTimeMs with
    | error err =>
      have otherErr := headerSame.symm.trans checked
      simp only [validatePartialDataColumnSidecar, counts, present, checked, otherErr, bind,
        Except.bind]
      simp [PartialReadsLocal, readPartialAnswerAt, Except.map]
    | ok verdict =>
      have otherChecked := headerSame.symm.trans checked
      by_cases accepted : verdict = .accept
      case neg =>
        rw [validatePartialDataColumnSidecar_of_header_not_accept counts present checked accepted,
          validatePartialDataColumnSidecar_of_header_not_accept counts present otherChecked
            accepted]
        exact partialReadsLocal_keep same (.ok verdict)
      subst verdict
      have agrees : (headers.find? group.beaconBlockRoot).all (· == firstHeader) = true := by
        cases h : (headers.find? group.beaconBlockRoot).all (· == firstHeader)
        · simp only [partialHeaderOutcome, h, rejectUnless, Bool.false_eq_true, ↓reduceIte,
            ValidationResult.andThenM, pure, Except.pure] at checked
          cases checked
        · rfl
      rw [validatePartialDataColumnSidecar_of_header_accept counts present checked,
        validatePartialDataColumnSidecar_of_header_accept counts present otherChecked]
      have cells : partialCellsOutcome config setup
            (headers.record group.beaconBlockRoot firstHeader) store group.beaconBlockRoot
            sidecar currentTimeMs columnIndex =
          partialCellsOutcome config setup
            (otherHeaders.record group.beaconBlockRoot firstHeader) store group.beaconBlockRoot
            sidecar currentTimeMs columnIndex := by
        unfold partialCellsOutcome
        rw [PartialHeaders.find?_record_self, PartialHeaders.find?_record_self]
      rw [cells]
      exact partialReadsLocal_record _ agrees

/-- A lookup view of cached partial headers by block root. -/
private abbrev HeaderView (preset : Preset) (fork : Fork) :=
  Root → Option (PartialDataColumnHeader preset fork)

/-- Read a partial-header cache as a lookup function. -/
private def headerView (cache : PartialHeaders preset fork) : HeaderView preset fork :=
  fun root => cache.find? root

/-- Build a single-entry partial-header cache for one root from a lookup view. -/
private def singleHeaderCache (key : Root) (view : HeaderView preset fork) :
    PartialHeaders preset fork :=
  ((view key).map (key, ·)).toList

/-- Looking up the root of a single-entry cache returns the view at that root. -/
private theorem find?_singleHeaderCache (key : Root) (view : HeaderView preset fork) :
    (singleHeaderCache key view).find? key = view key := by
  unfold singleHeaderCache
  cases view key <;> simp [PartialHeaders.find?]

/-- The header inserted by checking one event against an empty cache. -/
private def freshHeader {α : Type}
    (test : α → PartialHeaders preset fork → PartialAnswer preset fork) (item : α) :
    HeaderView preset fork :=
  fun root => (test item []).toOption.bind fun pair => pair.2.find? root

/-- A per-event check reads and writes only its own block root. -/
private def LocalPartialTest {α : Type} (key : α → Root)
    (test : α → PartialHeaders preset fork → PartialAnswer preset fork) : Prop :=
  ∀ (item : α) (left right : PartialHeaders preset fork),
    left.find? (key item) = right.find? (key item) →
    PartialReadsLocal (key item) left (test item left) (test item right)

/-- A local check gives the same verdict on the full cache as on its single-entry cache. -/
private theorem localPartialTest_verdict {α : Type} {key : α → Root}
    {test : α → PartialHeaders preset fork → PartialAnswer preset fork}
    (localTest : LocalPartialTest key test) (item : α) (cache : PartialHeaders preset fork) :
    (test item cache).map Prod.fst =
      (test item (singleHeaderCache (key item) (headerView cache))).map Prod.fst := by
  have eq := (localTest item cache _ (find?_singleHeaderCache (key item) (headerView cache)).symm).1
  have eq := congrArg (Except.map Prod.fst) eq
  unfold readPartialAnswerAt at eq
  cases left : test item cache <;>
    cases right : test item (singleHeaderCache (key item) (headerView cache)) <;>
    rw [left, right] at eq <;> exact eq

/-- A succeeding local check fills a missing header at its root and leaves all other roots alone. -/
private theorem localPartialTest_deposit {α : Type} {key : α → Root}
    {test : α → PartialHeaders preset fork → PartialAnswer preset fork}
    (localTest : LocalPartialTest key test) {item : α} {verdict : ValidationResult}
    {after : PartialHeaders preset fork} (ok : test item headers = .ok (verdict, after)) :
    headerView after = fun root => (headerView headers root).or (freshHeader test item root) := by
  funext root
  have frame := (localTest item headers headers rfl).2 _ _ ok
  by_cases hit : root = key item
  · subst root
    unfold headerView
    cases old : headers.find? (key item) with
    | some existing => exact frame.2 existing old
    | none =>
      have equal := (localTest item headers [] old).1
      rw [ok] at equal
      have seen := congrArg
        (fun z : Except ForkChoiceError (ValidationResult ×
            Option (PartialDataColumnHeader preset fork)) => z.toOption.bind Prod.snd) equal
      unfold freshHeader
      cases probe : test item [] <;> rw [probe] at seen <;> exact seen
  · rw [show headerView after root = headerView headers root from frame.1 root hit]
    have empty : freshHeader test item root = none := by
      unfold freshHeader
      cases probe : test item [] with
      | error => rfl
      | ok pair =>
        obtain ⟨verdict', after'⟩ := pair
        exact ((localTest item [] [] rfl).2 verdict' after' probe).1 root hit
    rw [empty]
    cases headerView headers root <;> rfl

/-- The explicit header replacement for an event at a root, if any. -/
private def resetHeaderAt {α : Type} (key : α → Root)
    (override : α → Option (PartialDataColumnHeader preset fork))
    (item : α) (root : Root) :
    Option (PartialDataColumnHeader preset fork) :=
  if root = key item then override item else none

/-- The header inserted by validation when no explicit header is given. -/
private def insertHeaderAt {α : Type}
    (override : α → Option (PartialDataColumnHeader preset fork))
    (test : α → PartialHeaders preset fork → PartialAnswer preset fork)
    (item : α) (root : Root) :
    Option (PartialDataColumnHeader preset fork) :=
  (override item).elim (freshHeader test item root) fun _ => none

/-- Predict the header lookup view after a sequence of events. -/
private def predictHeaderView {α : Type} (key : α → Root)
    (override : α → Option (PartialDataColumnHeader preset fork))
    (test : α → PartialHeaders preset fork → PartialAnswer preset fork)
    (initial : HeaderView preset fork) (items : List α) : HeaderView preset fork :=
  fun root =>
    (items.reverse.findSome? fun item =>
      resetHeaderAt key override item root).or
      ((initial root).or
        (items.findSome? fun item => insertHeaderAt override test item root))

/-- Advance a predicted header lookup view by one event. -/
private def advanceHeaderView {α : Type} (key : α → Root)
    (override : α → Option (PartialDataColumnHeader preset fork))
    (test : α → PartialHeaders preset fork → PartialAnswer preset fork)
    (initial : HeaderView preset fork) (item : α) : HeaderView preset fork :=
  fun root =>
    (resetHeaderAt key override item root).or
      ((initial root).or (insertHeaderAt override test item root))

/-- Predicting over an empty event list returns the initial view. -/
private theorem predictHeaderView_nil {α : Type} {key : α → Root}
    {override : α → Option (PartialDataColumnHeader preset fork)}
    {test : α → PartialHeaders preset fork → PartialAnswer preset fork}
    (initial : HeaderView preset fork) :
    predictHeaderView key override test initial [] = initial := by
  funext root
  simp [predictHeaderView]

/-- Predicting over a non-empty event list advances the initial view by the first event. -/
private theorem predictHeaderView_cons {α : Type} {key : α → Root}
    {override : α → Option (PartialDataColumnHeader preset fork)}
    {test : α → PartialHeaders preset fork → PartialAnswer preset fork}
    (initial : HeaderView preset fork) (item : α) (rest : List α) :
    predictHeaderView key override test initial (item :: rest) =
      predictHeaderView key override test
        (advanceHeaderView key override test initial item) rest := by
  funext root
  simp only [predictHeaderView, advanceHeaderView, List.reverse_cons, List.findSome?_append,
    List.findSome?_cons, List.findSome?_nil]
  cases resetHeaderAt key override item root <;>
    cases insertHeaderAt override test item root <;> simp

/-- Recording an explicit header matches advancing the predicted view. -/
private theorem headerView_record_eq_advance {α : Type} {key : α → Root}
    {override : α → Option (PartialDataColumnHeader preset fork)}
    {test : α → PartialHeaders preset fork → PartialAnswer preset fork}
    (initial : PartialHeaders preset fork) (item : α)
    {recorded : PartialDataColumnHeader preset fork} (present : override item = some recorded) :
    headerView (initial.record (key item) recorded) =
      advanceHeaderView key override test (headerView initial) item := by
  funext root
  by_cases eq : root = key item
  · subst root
    simp [headerView, advanceHeaderView, resetHeaderAt, present, PartialHeaders.find?_record_self]
  · simp [headerView, advanceHeaderView, resetHeaderAt, insertHeaderAt, eq, present,
      PartialHeaders.find?_record_of_ne eq]

/-- Validating a sidecar with no explicit header matches advancing the predicted view. -/
private theorem headerView_test_eq_advance {α : Type} {key : α → Root}
    {override : α → Option (PartialDataColumnHeader preset fork)}
    {test : α → PartialHeaders preset fork → PartialAnswer preset fork}
    (localTest : LocalPartialTest key test) (item : α) (absent : override item = none)
    {verdict : ValidationResult} {after : PartialHeaders preset fork}
    (ok : test item headers = .ok (verdict, after)) :
    headerView after = advanceHeaderView key override test (headerView headers) item := by
  rw [localPartialTest_deposit localTest ok]
  funext root
  simp [advanceHeaderView, resetHeaderAt, insertHeaderAt, absent]

/-- Result of running a batch of partial-sidecar validations and explicit header records. -/
private abbrev PartialBatch (preset : Preset) (fork : Fork) :=
  Except ForkChoiceError (List ValidationResult × HeaderView preset fork)

/-- Run a sequence of partial-sidecar events sequentially over a shared header cache. -/
private def runPartialSerial {α : Type} (key : α → Root)
    (override : α → Option (PartialDataColumnHeader preset fork))
    (test : α → PartialHeaders preset fork → PartialAnswer preset fork) (items : List α) :
    PartialHeaders preset fork → PartialBatch preset fork :=
  items.foldr (fun item next cache =>
    (override item).elim ((test item cache).bind fun pair =>
      (next pair.2).map fun rest => (pair.1 :: rest.1, rest.2))
      (fun recorded => next (cache.record (key item) recorded)))
    (fun cache => .ok ([], headerView cache))

/-- Validate one event against a single-entry cache from a predicted view. -/
private def probePartialEvent {α : Type} (key : α → Root)
    (override : α → Option (PartialDataColumnHeader preset fork))
    (test : α → PartialHeaders preset fork → PartialAnswer preset fork)
    (view : HeaderView preset fork) (item : α) :
    Except ForkChoiceError (List ValidationResult) :=
  (override item).elim
    (((test item (singleHeaderCache (key item) view)).map Prod.fst).map fun v => [v])
    fun _ => .ok []

/-- Validate each event independently from the view predicted by its prefix. -/
private def probePartialPrefix {α : Type} (key : α → Root)
    (override : α → Option (PartialDataColumnHeader preset fork))
    (test : α → PartialHeaders preset fork → PartialAnswer preset fork)
    (view : HeaderView preset fork) (items : List α) :
    List (Except ForkChoiceError (List ValidationResult)) :=
  items.mapIdx fun index item =>
    probePartialEvent key override test
      (predictHeaderView key override test view (items.take index)) item

/-- Combine independent event verdicts in order with a final lookup view. -/
private def gatherPartialVerdicts (parts : List (Except ForkChoiceError (List ValidationResult)))
    (finalView : HeaderView preset fork) : PartialBatch preset fork :=
  parts.foldr (fun part tail => part.bind fun verdicts => tail.map fun z => (verdicts ++ z.1, z.2))
    (.ok ([], finalView))

/-- Splitting the first event out of prefix probing advances the view by that event. -/
private theorem probePartialPrefix_cons {α : Type} {key : α → Root}
    {override : α → Option (PartialDataColumnHeader preset fork)}
    {test : α → PartialHeaders preset fork → PartialAnswer preset fork}
    -- The starting lookup view, leading event, and remaining events.
    (view : HeaderView preset fork) (item : α) (rest : List α) :
    -- Prefix probing splits into the leading probe followed by probing from the advanced view.
    probePartialPrefix key override test view (item :: rest) =
      probePartialEvent key override test view item ::
        probePartialPrefix key override test
          (advanceHeaderView key override test view item) rest := by
  simp only [probePartialPrefix, List.mapIdx_cons, List.take_zero, predictHeaderView_nil,
    List.take_succ_cons, predictHeaderView_cons]

/-- Prepending an empty verdict list leaves a gathered batch result unchanged. -/
private theorem gatherPartialVerdicts_skip (rest : PartialBatch preset fork) :
    rest = (Except.ok ([] : List ValidationResult)).bind
      (fun verdicts => rest.map fun z => (verdicts ++ z.1, z.2)) := by
  cases rest <;> rfl

/-- Sequential execution of local partial-sidecar checks equals independent prefix probing. -/
private theorem runPartialSerial_eq_gather {α : Type} {key : α → Root}
    {override : α → Option (PartialDataColumnHeader preset fork)}
    {test : α → PartialHeaders preset fork → PartialAnswer preset fork}
    -- Each single-event check reads and updates only its own block root.
    (localTest : LocalPartialTest key test)
    -- The ordered event list and starting partial-header cache.
    (items : List α) (initial : PartialHeaders preset fork) :
    -- Sequential execution agrees with ordered collection of independent prefix probes.
    runPartialSerial key override test items initial =
      gatherPartialVerdicts (probePartialPrefix key override test (headerView initial) items)
        (predictHeaderView key override test (headerView initial) items) := by
  induction items generalizing initial with
  | nil =>
    rw [predictHeaderView_nil]
    rfl
  | cons item rest ih =>
    rw [probePartialPrefix_cons, predictHeaderView_cons]
    unfold runPartialSerial gatherPartialVerdicts
    rw [List.foldr_cons, List.foldr_cons]
    unfold probePartialEvent
    cases present : override item with
    | some recorded =>
      rw [← headerView_record_eq_advance initial item present]
      have tail := ih (initial.record (key item) recorded)
      unfold runPartialSerial gatherPartialVerdicts at tail
      rw [← tail]
      exact gatherPartialVerdicts_skip _
    | none =>
      rw [← localPartialTest_verdict localTest item initial]
      cases step : test item initial with
      | error => rfl
      | ok pair =>
        obtain ⟨verdict, after⟩ := pair
        rw [← headerView_test_eq_advance localTest item present step]
        have tail := ih after
        unfold runPartialSerial gatherPartialVerdicts at tail
        rw [← tail]
        rfl

/-- Validating a Fulu partial sidecar reads and updates only its own block root.

Two caches that agree at that root give the same verdict and post-check header there.

No other root changes, and an existing cached header at that root is never replaced. -/
theorem validatePartialDataColumnSidecar_eq_of_find?_eq
    {otherHeaders : PartialHeaders preset fork}
    -- The two partial-header caches agree at the group's block root.
    (same : headers.find? group.beaconBlockRoot = otherHeaders.find? group.beaconBlockRoot) :
    -- Both caches yield the same verdict and post-check header at the group's block root.
    (validatePartialDataColumnSidecar config checks setup headers store fulu sidecar
        currentTimeMs group columnIndex).map
        (fun pair => (pair.1, pair.2.find? group.beaconBlockRoot)) =
      (validatePartialDataColumnSidecar config checks setup otherHeaders store fulu sidecar
        currentTimeMs group columnIndex).map
        (fun pair => (pair.1, pair.2.find? group.beaconBlockRoot)) ∧
    -- Whenever validation succeeds, other roots stay unchanged and an existing header stays.
    ∀ outcome after,
      validatePartialDataColumnSidecar config checks setup headers store fulu sidecar
        currentTimeMs group columnIndex = .ok (outcome, after) →
      (∀ other : Root, other ≠ group.beaconBlockRoot → after.find? other = headers.find? other) ∧
      (∀ existing, headers.find? group.beaconBlockRoot = some existing →
        after.find? group.beaconBlockRoot = some existing) :=
  validatePartialDataColumnSidecar_local same

/-- Fulu partial sidecars admit independent checks from prefix-predicted single-entry caches.

The last explicit header wins, then the initial header, then the first header recorded by a check.

Collecting the independent verdicts in order gives the first error or final verdicts and view. -/
theorem validatePartialDataColumnSidecar_batch_eq_prefix {α : Type}
    -- The fork is Fulu, before Gloas.
    (fulu : .fusaka ≤ fork ∧ fork < .glamsterdam)
    -- Per-event configuration, signature checks, KZG setup, store, group, time, column, sidecar.
    (cfg : α → Config) (sigChecks : α → SignatureChecks) (params : α → TrustedSetup)
    (stores : α → Store preset fork) (groups : α → PartialDataColumnGroupID fork)
    (times : α → UInt64) (columns : α → DataAvailability.ColumnIndex)
    (sidecars : α → PartialDataColumnSidecar preset fork)
    -- Optional explicit header record for each event; `none` validates the sidecar instead.
    (override : α → Option (PartialDataColumnHeader preset fork))
    -- The starting partial-header cache and the ordered event list.
    (initial : PartialHeaders preset fork) (events : List α) :
    -- The block root keyed by each event.
    let key := fun item => (groups item).beaconBlockRoot
    -- Single-event Fulu partial sidecar validation.
    let run := fun item cache =>
      validatePartialDataColumnSidecar (cfg item) (sigChecks item) (params item) cache
        (stores item) fulu (sidecars item) (times item) (groups item) (columns item)
    -- The result type: first error, or all verdicts and the final root-to-header view.
    let batch := Except ForkChoiceError
      (List ValidationResult × (Root → Option (PartialDataColumnHeader preset fork)))
    -- Sequential validation carrying the full cache and stopping at the first error.
    let serial : PartialHeaders preset fork → batch :=
      events.foldr (fun item next cache =>
        (override item).elim ((run item cache).bind fun pair =>
          (next pair.2).map fun rest => (pair.1 :: rest.1, rest.2))
          (fun recorded => next (cache.record (key item) recorded)))
        (fun cache => .ok ([], fun root => cache.find? root))
    -- Predicted header lookup after a prefix of events using explicit records and empty checks.
    let lookup := fun (earlier : List α) (root : Root) =>
      let replace :=
        earlier.reverse.findSome? fun item => if root = key item then override item else none
      let insert := earlier.findSome? fun item =>
        (override item).elim ((run item []).toOption.bind fun pair => pair.2.find? root)
          fun _ => none
      replace.or ((initial.find? root).or insert)
    -- Independent validation of each event against its single-entry predicted cache.
    let parts : List (Except ForkChoiceError (List ValidationResult)) :=
      events.mapIdx fun index item =>
        let one := ((lookup (events.take index) (key item)).map (key item, ·)).toList
        (override item).elim (((run item one).map Prod.fst).map fun v => [v]) fun _ => .ok []
    -- Sequential execution equals ordered collection of the independent prefix checks.
    serial initial =
      parts.foldr (fun part tail => part.bind fun vs => tail.map fun z => (vs ++ z.1, z.2))
        (.ok ([], lookup events)) := by
  intro key run batch serial lookup parts
  have localTest : LocalPartialTest key run := fun _ _ _ same =>
    validatePartialDataColumnSidecar_local same
  exact runPartialSerial_eq_gather (override := override) localTest events initial

end Partial

/-! ## Partial column sidecars, from Gloas

From Gloas a partial sidecar has no header either, and its chain also reads its block.

It is ignored only when that block is unseen.
-/

section GloasPartial

variable {gloas : .glamsterdam ≤ fork} {sidecar : PartialDataColumnSidecar preset fork}
  {group : PartialDataColumnGroupID fork} {columnIndex : DataAvailability.ColumnIndex}
  {block : BeaconBlock preset fork} {state : BeaconState preset fork} {valid : Bool}
  {reason : String}

/-- From Gloas, once its inputs are computed, a partial sidecar gives its chain of checks. -/
theorem validateGloasPartialDataColumnSidecar_eq
    -- The store holds the block `block` for the block root of the group.
    (known : store.blocks[group.beaconBlockRoot]? = some block)
    -- The store holds the state `state` for that block root.
    (held : store.blockStates[group.beaconBlockRoot]? = some state)
    -- The KZG check of the cells against the bid commitments of `block` gives `valid`.
    (proofs : verifyPartialDataColumnSidecarKzgProofs setup sidecar (block.bidCommitments gloas)
      columnIndex = valid) :
    -- The outcome is the chain of checks below, in order.
    validateGloasPartialDataColumnSidecar setup store gloas sidecar group columnIndex =
      -- The counts of the sidecar come first.
      .ok ((partialCountsOutcome sidecar).andThen fun _ =>
        -- Reject it unless the slot of the group is the slot of `block`.
        (rejectUnless (group.slot gloas == block.slot)
          "group id's slot does not match the block's slot").andThen fun _ =>
        -- Reject it unless its bitmap has one bit per bid commitment of `block`.
        (rejectUnless (sidecar.cellsPresentBitmap.bits.size ==
            (block.bidCommitments gloas).data.size)
          "bitmap length does not match commitments length").andThen fun _ =>
        -- Reject it unless the KZG check passes.
        rejectUnless valid "invalid sidecar kzg proofs") := by
  unfold validateGloasPartialDataColumnSidecar
  by_cases counts : partialCountsOutcome sidecar = .accept
  · simp only [counts, known, held, proofs, ValidationResult.accept_andThenM,
      ValidationResult.accept_andThen, pure, Except.pure,
      rejectUnless_andThenM, rejectUnless_andThen, apply_ite (Except.ok (ε := ForkChoiceError))]
  · simp only [ValidationResult.andThenM_of_ne_accept counts, ValidationResult.andThen_of_ne_accept
      counts, pure, Except.pure]

/-- From Gloas, once its inputs are computed, a partial sidecar is valid when every check passes. -/
theorem validateGloasPartialDataColumnSidecar_eq_accept
    -- The store holds the block `block` for the block root of the group.
    (known : store.blocks[group.beaconBlockRoot]? = some block)
    -- The store holds the state `state` for that block root.
    (held : store.blockStates[group.beaconBlockRoot]? = some state)
    -- The KZG check of the cells against the bid commitments of `block` gives `valid`.
    (proofs : verifyPartialDataColumnSidecarKzgProofs setup sidecar (block.bidCommitments gloas)
      columnIndex = valid) :
    -- The sidecar is valid exactly when all the facts below hold.
    validateGloasPartialDataColumnSidecar setup store gloas sidecar group columnIndex =
        .ok accept ↔
      -- Its counts pass.
      partialCountsOutcome sidecar = .accept ∧
        -- The slot of the group is the slot of `block`.
        group.slot gloas = block.slot ∧
        -- Its bitmap has one bit per bid commitment of `block`.
        sidecar.cellsPresentBitmap.bits.size = (block.bidCommitments gloas).data.size ∧
        -- The KZG check passes.
        valid = true := by
  rw [validateGloasPartialDataColumnSidecar_eq (gloas := gloas) known held proofs]
  simp only [Except.ok.injEq, ValidationResult.andThen_eq_accept, rejectUnless_eq_accept]
  simp

/-- From Gloas a partial sidecar is ignored exactly when its counts pass and its block is unseen.

So the rule ignores for no other reason, whatever the store and the KZG check give. -/
theorem validateGloasPartialDataColumnSidecar_eq_ignore :
    validateGloasPartialDataColumnSidecar setup store gloas sidecar group columnIndex =
        .ok (.ignore reason) ↔
      partialCountsOutcome sidecar = .accept ∧ store.blocks[group.beaconBlockRoot]? = none ∧
        reason = "group id's block has not been seen" := by
  unfold validateGloasPartialDataColumnSidecar
  by_cases counts : partialCountsOutcome sidecar = .accept
  · simp only [counts, ValidationResult.accept_andThenM, true_and]
    cases known : store.blocks[group.beaconBlockRoot]? with
    | none => simp [pure, Except.pure, eq_comm]
    | some block =>
      cases held : store.blockStates[group.beaconBlockRoot]? with
      | none => simp [pure, Except.pure]
      | some state =>
        simp only [reduceCtorEq, false_and, iff_false]
        simp only [pure, Except.pure, rejectUnless_andThenM]
        -- The slot check and the bitmap check reject, so they never ignore.
        split
        · split
          · -- The KZG check accepts or rejects, and never ignores.
            cases verifyPartialDataColumnSidecarKzgProofs setup sidecar
                (block.bidCommitments gloas) columnIndex <;> simp [rejectUnless]
          · simp
        · simp
  · simp only [ValidationResult.andThenM_of_ne_accept counts, pure, Except.pure, Except.ok.injEq]
    cases h : partialCountsOutcome sidecar <;> simp_all [partialCountsOutcome_ne_ignore]

/-- From Gloas a partial sidecar whose block is known without a state is rejected.

That holds once its counts pass, since its block failed validation. -/
theorem validateGloasPartialDataColumnSidecar_of_failed
    (counts : partialCountsOutcome sidecar = .accept)
    (known : store.blocks[group.beaconBlockRoot]? = some block)
    (failed : store.blockStates[group.beaconBlockRoot]? = none) :
    validateGloasPartialDataColumnSidecar setup store gloas sidecar group columnIndex =
      .ok (.reject "group id's block failed validation") := by
  unfold validateGloasPartialDataColumnSidecar
  simp [counts, known, failed, pure, Except.pure]

end GloasPartial

end EthLib.Consensus
