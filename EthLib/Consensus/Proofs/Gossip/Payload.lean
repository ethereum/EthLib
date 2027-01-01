module

public import EthLib.Consensus.Gossip.Payload
public import EthLib.Networking.Proofs.Gossip.Validation
import EthLib.Base.Proofs.MapM

/-!
# Proofs: the topics of envelopes and of votes on payloads

Each topic checks a message in a fixed order, so its outcome is a chain of checks.

Once the computed inputs are fixed, the outcome is that chain.

From the chain follows which messages each topic accepts and ignores.

A valid message records its key, and a message with the same key is then ignored.

The checks of a vote read the messages seen only at its own key.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Networking.Gossip Networking.Gossip.ValidationResult Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {blockHashOf : BlockHashOf preset fork} {seen : Seen} {store : Store preset fork}
  {gloas : .glamsterdam ≤ fork}

/-! ## Envelopes -/

section Envelope

variable {signed : SignedExecutionPayloadEnvelope preset fork} {block : BeaconBlock preset fork}
  {state : BeaconState preset fork} {finalizedSlot : Slot} {requestsRoot : Root} {time : UInt64}
  {withdrawalsRoot expectedRoot : Root} {maxGasLimit maxTransactions : UInt64} {valid : Bool}

/-- An envelope whose block and builder have a valid envelope already is ignored. -/
theorem validateExecutionPayloadEnvelope_of_seen
    (known : (signed.message.beaconBlockRoot, signed.message.builderIndex) ∈
      seen.executionPayloadEnvelopes) :
    validateExecutionPayloadEnvelope config checks blockHashOf seen store gloas signed =
      .ok (.ignore "already seen envelope for this block root from this builder") := by
  simp [validateExecutionPayloadEnvelope, known, pure, Except.pure]

/-- After a valid envelope, an envelope of the same builder for the same block is ignored. -/
theorem validateExecutionPayloadEnvelope_recordExecutionPayloadEnvelope
    {other : SignedExecutionPayloadEnvelope preset fork}
    (sameRoot : other.message.beaconBlockRoot = signed.message.beaconBlockRoot)
    (sameBuilder : other.message.builderIndex = signed.message.builderIndex) :
    validateExecutionPayloadEnvelope config checks blockHashOf
        (seen.recordExecutionPayloadEnvelope signed) store gloas other =
      .ok (.ignore "already seen envelope for this block root from this builder") :=
  validateExecutionPayloadEnvelope_of_seen (by
    simp [Seen.recordExecutionPayloadEnvelope, sameRoot, sameBuilder])

/-- Once its inputs are computed, the outcome of an envelope is its chain of checks, in order. -/
theorem validateExecutionPayloadEnvelope_eq
    -- The store holds `block` for the block root of the envelope.
    (known : store.blocks[signed.message.beaconBlockRoot]? = some block)
    -- The store holds `state` as the state after that block.
    (held : store.blockStates[signed.message.beaconBlockRoot]? = some state)
    -- The first slot of the finalized epoch is `finalizedSlot`.
    (finalized : computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok finalizedSlot)
    -- The root of the execution requests of the envelope is `requestsRoot`.
    (rooted : SszType.hashTreeRoot signed.message.executionRequests = .ok requestsRoot)
    -- The time of the slot of the block is `time`.
    (timed : computeTimeAtSlot config state.genesisTime block.slot = .ok time)
    -- The root of the withdrawals of the payload is `withdrawalsRoot`.
    (withdrawn : SszType.hashTreeRoot
      (signed.message.payload.withdrawals (Nat.le_trans (by decide) gloas)) = .ok withdrawalsRoot)
    -- The highest gas limit that the payload of the block may have is `maxGasLimit`.
    (bounded : store.getMaxPayloadGasLimit gloas block = .ok maxGasLimit)
    -- That limit divided by the minimum gas of a transaction is `maxTransactions`.
    (counted : divChecked maxGasLimit config.MIN_TRANSACTION_GAS = .ok maxTransactions)
    -- The root of the withdrawals that `state` expects is `expectedRoot`.
    (expected : SszType.hashTreeRoot (state.payloadExpectedWithdrawals gloas) = .ok expectedRoot)
    -- The check of the envelope signature in `state` gives `valid`.
    (signature : verifyExecutionPayloadEnvelopeSignature config checks state gloas signed =
      .ok valid) :
    -- The outcome is the chain of checks below, in order.
    validateExecutionPayloadEnvelope config checks blockHashOf seen store gloas signed =
      -- Ignore the envelope if a valid envelope of its builder for its block was already seen.
      .ok ((ignoreUnless (!seen.executionPayloadEnvelopes.contains
            (signed.message.beaconBlockRoot, signed.message.builderIndex))
          "already seen envelope for this block root from this builder").andThen fun _ =>
        -- Ignore it unless `finalizedSlot` is at most the slot of the payload.
        (ignoreUnless (finalizedSlot ≤ signed.message.payload.slotNumber gloas)
          "envelope is from a slot before the latest finalized slot").andThen fun _ =>
        -- Reject it unless the block is at the slot of the payload.
        (rejectUnless (block.slot == signed.message.payload.slotNumber gloas)
          "block's slot does not match payload's slot number").andThen fun _ =>
        -- Reject it unless the envelope names the parent root of the block.
        (rejectUnless (signed.message.parentBeaconBlockRoot == block.parentRoot)
          "envelope's parent beacon block root does not match the block's").andThen fun _ =>
        -- Reject it unless the envelope names the builder of the bid of the block.
        (rejectUnless (signed.message.builderIndex ==
            (block.body.signedExecutionPayloadBid gloas).message.builderIndex)
          "envelope's builder index does not match the bid's builder index").andThen fun _ =>
        -- Reject it unless the payload has the RANDAO mix of the bid.
        (rejectUnless (signed.message.payload.prevRandao ==
            (block.body.signedExecutionPayloadBid gloas).message.prevRandao)
          "payload's previous randao does not match the bid's previous randao").andThen fun _ =>
        -- Reject it unless the payload has the gas limit of the bid.
        (rejectUnless (signed.message.payload.gasLimit ==
            (block.body.signedExecutionPayloadBid gloas).message.gasLimit)
          "payload's gas limit does not match the bid's gas limit").andThen fun _ =>
        -- Reject it unless the payload has the block hash of the bid.
        (rejectUnless (signed.message.payload.blockHash ==
            (block.body.signedExecutionPayloadBid gloas).message.blockHash)
          "payload's block hash does not match the bid's block hash").andThen fun _ =>
        -- Reject it unless `requestsRoot` is the execution requests root of the bid.
        (rejectUnless (requestsRoot ==
            (block.body.signedExecutionPayloadBid gloas).message.executionRequestsRoot)
          "envelope's execution requests root does not match the bid's").andThen fun _ =>
        -- Reject it unless the payload has at most `maxTransactions` transactions.
        (rejectUnless (signed.message.payload.transactions.data.size ≤ maxTransactions.toNat)
          "too many transactions").andThen fun _ =>
        -- Reject it unless the parent hash of the payload is the latest block hash of `state`.
        (rejectUnless (signed.message.payload.parentHash == state.latestBlockHash gloas)
          "payload's parent hash does not match the latest block hash").andThen fun _ =>
        -- Reject it unless the timestamp of the payload is `time`.
        (rejectUnless (signed.message.payload.timestamp == time)
          "incorrect execution payload timestamp").andThen fun _ =>
        -- Reject it if a transaction of the payload is empty.
        (rejectUnless (!signed.message.payload.hasEmptyTransaction)
          "payload contains an empty transaction").andThen fun _ =>
        -- Reject it unless `withdrawalsRoot` is `expectedRoot`.
        (rejectUnless (withdrawalsRoot == expectedRoot)
          "payload's withdrawals do not match the expected withdrawals").andThen fun _ =>
        -- Reject it unless the block hash of the payload is the hash of its header.
        (rejectUnless (blockHashOf signed.message == some signed.message.payload.blockHash)
          "payload's block hash is not computed correctly").andThen fun _ =>
        -- Reject it unless the signature is valid.
        rejectUnless valid "invalid envelope signature") := by
  unfold validateExecutionPayloadEnvelope
  simp only [known, held, finalized, rooted, timed, withdrawn, bounded, counted, expected,
    signature, bind, Except.bind, pure, Except.pure, Except.mapError, ignoreUnless_andThenM,
    ignoreUnless_andThen, rejectUnless_andThenM, rejectUnless_andThen,
    apply_ite (Except.ok (ε := ForkChoiceError))]

/-- Once its inputs are computed, an envelope is ignored exactly in two cases. -/
theorem validateExecutionPayloadEnvelope_ignored
    -- The store holds `block` for the block root of the envelope.
    (known : store.blocks[signed.message.beaconBlockRoot]? = some block)
    -- The store holds `state` as the state after that block.
    (held : store.blockStates[signed.message.beaconBlockRoot]? = some state)
    -- The first slot of the finalized epoch is `finalizedSlot`.
    (finalized : computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok finalizedSlot)
    -- The root of the execution requests of the envelope is `requestsRoot`.
    (rooted : SszType.hashTreeRoot signed.message.executionRequests = .ok requestsRoot)
    -- The time of the slot of the block is `time`.
    (timed : computeTimeAtSlot config state.genesisTime block.slot = .ok time)
    -- The root of the withdrawals of the payload is `withdrawalsRoot`.
    (withdrawn : SszType.hashTreeRoot
      (signed.message.payload.withdrawals (Nat.le_trans (by decide) gloas)) = .ok withdrawalsRoot)
    -- The highest gas limit that the payload of the block may have is `maxGasLimit`.
    (bounded : store.getMaxPayloadGasLimit gloas block = .ok maxGasLimit)
    -- That limit divided by the minimum gas of a transaction is `maxTransactions`.
    (counted : divChecked maxGasLimit config.MIN_TRANSACTION_GAS = .ok maxTransactions)
    -- The root of the withdrawals that `state` expects is `expectedRoot`.
    (expected : SszType.hashTreeRoot (state.payloadExpectedWithdrawals gloas) = .ok expectedRoot)
    -- The check of the envelope signature in `state` gives `valid`.
    (signature : verifyExecutionPayloadEnvelopeSignature config checks state gloas signed =
      .ok valid) :
    -- The envelope is ignored for some reason exactly when one of the cases below holds.
    (∃ reason, validateExecutionPayloadEnvelope config checks blockHashOf seen store gloas signed =
        .ok (.ignore reason)) ↔
      -- A valid envelope of its builder for its block was already seen.
      (signed.message.beaconBlockRoot, signed.message.builderIndex) ∈
          seen.executionPayloadEnvelopes ∨
        -- Or the slot of the payload is less than `finalizedSlot`.
        signed.message.payload.slotNumber gloas < finalizedSlot := by
  rw [validateExecutionPayloadEnvelope_eq known held finalized rooted timed withdrawn bounded
    counted expected signature]
  simp only [Except.ok.injEq, andThen_eq_ignore, rejectUnless_ne_ignore, ignoreUnless_eq_ignore,
    ignoreUnless_eq_accept,
    and_false, or_false, exists_or, exists_and_left, exists_eq', and_true, Bool.not_eq_eq_eq_not,
    Bool.not_true, Bool.not_false, decide_eq_false_iff_not, decide_eq_true_eq, List.elem_eq_mem,
    UInt64.not_le]
  by_cases seenBefore : (signed.message.beaconBlockRoot, signed.message.builderIndex) ∈
    seen.executionPayloadEnvelopes <;> simp [seenBefore]

/-- Once its inputs are computed, an envelope is valid exactly when every check passes. -/
theorem validateExecutionPayloadEnvelope_eq_accept
    -- The store holds `block` for the block root of the envelope.
    (known : store.blocks[signed.message.beaconBlockRoot]? = some block)
    -- The store holds `state` as the state after that block.
    (held : store.blockStates[signed.message.beaconBlockRoot]? = some state)
    -- The first slot of the finalized epoch is `finalizedSlot`.
    (finalized : computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok finalizedSlot)
    -- The root of the execution requests of the envelope is `requestsRoot`.
    (rooted : SszType.hashTreeRoot signed.message.executionRequests = .ok requestsRoot)
    -- The time of the slot of the block is `time`.
    (timed : computeTimeAtSlot config state.genesisTime block.slot = .ok time)
    -- The root of the withdrawals of the payload is `withdrawalsRoot`.
    (withdrawn : SszType.hashTreeRoot
      (signed.message.payload.withdrawals (Nat.le_trans (by decide) gloas)) = .ok withdrawalsRoot)
    -- The highest gas limit that the payload of the block may have is `maxGasLimit`.
    (bounded : store.getMaxPayloadGasLimit gloas block = .ok maxGasLimit)
    -- That limit divided by the minimum gas of a transaction is `maxTransactions`.
    (counted : divChecked maxGasLimit config.MIN_TRANSACTION_GAS = .ok maxTransactions)
    -- The root of the withdrawals that `state` expects is `expectedRoot`.
    (expected : SszType.hashTreeRoot (state.payloadExpectedWithdrawals gloas) = .ok expectedRoot)
    -- The check of the envelope signature in `state` gives `valid`.
    (signature : verifyExecutionPayloadEnvelopeSignature config checks state gloas signed =
      .ok valid) :
    -- The envelope is accepted exactly when all the facts below hold.
    validateExecutionPayloadEnvelope config checks blockHashOf seen store gloas signed = .ok accept
        ↔
      -- No valid envelope of its builder for its block was seen yet.
      (signed.message.beaconBlockRoot, signed.message.builderIndex) ∉
          seen.executionPayloadEnvelopes ∧
        -- The slot `finalizedSlot` is at most the slot of the payload.
        finalizedSlot ≤ signed.message.payload.slotNumber gloas ∧
        -- The block is at the slot of the payload.
        block.slot = signed.message.payload.slotNumber gloas ∧
        -- The envelope names the parent root of the block.
        signed.message.parentBeaconBlockRoot = block.parentRoot ∧
        -- The envelope names the builder of the bid of the block.
        signed.message.builderIndex =
          (block.body.signedExecutionPayloadBid gloas).message.builderIndex ∧
        -- The payload has the RANDAO mix of the bid.
        signed.message.payload.prevRandao =
          (block.body.signedExecutionPayloadBid gloas).message.prevRandao ∧
        -- The payload has the gas limit of the bid.
        signed.message.payload.gasLimit =
          (block.body.signedExecutionPayloadBid gloas).message.gasLimit ∧
        -- The payload has the block hash of the bid.
        signed.message.payload.blockHash =
          (block.body.signedExecutionPayloadBid gloas).message.blockHash ∧
        -- The root `requestsRoot` is the execution requests root of the bid.
        requestsRoot = (block.body.signedExecutionPayloadBid gloas).message.executionRequestsRoot ∧
        -- The payload has at most `maxTransactions` transactions.
        signed.message.payload.transactions.data.size ≤ maxTransactions.toNat ∧
        -- The parent hash of the payload is the latest block hash of `state`.
        signed.message.payload.parentHash = state.latestBlockHash gloas ∧
        -- The timestamp of the payload is `time`.
        signed.message.payload.timestamp = time ∧
        -- No transaction of the payload is empty.
        signed.message.payload.hasEmptyTransaction = false ∧
        -- The root `withdrawalsRoot` is `expectedRoot`.
        withdrawalsRoot = expectedRoot ∧
        -- The block hash of the payload is the hash of its header.
        blockHashOf signed.message = some signed.message.payload.blockHash ∧
        -- The signature is valid.
        valid = true := by
  rw [validateExecutionPayloadEnvelope_eq known held finalized rooted timed withdrawn bounded
    counted expected signature]
  simp only [Except.ok.injEq, andThen_eq_accept, ignoreUnless_eq_accept, rejectUnless_eq_accept,
    Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, decide_eq_true_eq,
    List.elem_eq_mem, beq_iff_eq]

/-- An envelope whose block is not known is ignored, after the check of the seen keys. -/
theorem validateExecutionPayloadEnvelope_of_unknown
    (fresh : (signed.message.beaconBlockRoot, signed.message.builderIndex) ∉
      seen.executionPayloadEnvelopes)
    (unknown : store.blocks[signed.message.beaconBlockRoot]? = none) :
    validateExecutionPayloadEnvelope config checks blockHashOf seen store gloas signed =
      .ok (.ignore "envelope's block has not been seen") := by
  simp [validateExecutionPayloadEnvelope, fresh, unknown, pure, Except.pure]

/-- An envelope whose block is known without a state is rejected, after the seen keys. -/
theorem validateExecutionPayloadEnvelope_of_failed
    (fresh : (signed.message.beaconBlockRoot, signed.message.builderIndex) ∉
      seen.executionPayloadEnvelopes)
    (known : store.blocks[signed.message.beaconBlockRoot]? = some block)
    (failed : store.blockStates[signed.message.beaconBlockRoot]? = none) :
    validateExecutionPayloadEnvelope config checks blockHashOf seen store gloas signed =
      .ok (.reject "envelope's block failed validation") := by
  simp [validateExecutionPayloadEnvelope, fresh, known, failed, pure, Except.pure]

/-- An accepted envelope names a held block and state, and agrees with that block and its bid.

These are the checks of its import, with the bid checks stated against the bid of the block.

The check of the block root against the state, the data check and the engine are not covered. -/
theorem validateExecutionPayloadEnvelope_checks_of_accept
    -- The envelope is accepted.
    (accepted : validateExecutionPayloadEnvelope config checks blockHashOf seen store gloas signed =
      .ok accept) :
    -- The store holds a block `block` and a state `state` at the block root of the envelope.
    ∃ block state, store.blocks[signed.message.beaconBlockRoot]? = some block ∧
      store.blockStates[signed.message.beaconBlockRoot]? = some state ∧
      -- The signature is valid in `state`, and the envelope names the parent of `block`.
      verifyExecutionPayloadEnvelopeSignature config checks state gloas signed = .ok true ∧
      signed.message.parentBeaconBlockRoot = block.parentRoot ∧
      -- The envelope names the builder of the bid of `block`.
      signed.message.builderIndex =
        (block.body.signedExecutionPayloadBid gloas).message.builderIndex ∧
      -- The payload has the RANDAO mix and the gas limit of the bid.
      signed.message.payload.prevRandao =
        (block.body.signedExecutionPayloadBid gloas).message.prevRandao ∧
      signed.message.payload.gasLimit =
        (block.body.signedExecutionPayloadBid gloas).message.gasLimit ∧
      -- The payload has the block hash of the bid, and the requests have the root of the bid.
      signed.message.payload.blockHash =
        (block.body.signedExecutionPayloadBid gloas).message.blockHash ∧
      SszType.hashTreeRoot signed.message.executionRequests =
        .ok (block.body.signedExecutionPayloadBid gloas).message.executionRequestsRoot ∧
      -- The payload is at the slot of `block` and extends the latest block hash of `state`.
      signed.message.payload.slotNumber gloas = block.slot ∧
      signed.message.payload.parentHash = state.latestBlockHash gloas ∧
      -- The payload has the time of the slot of `block`.
      computeTimeAtSlot config state.genesisTime block.slot = .ok signed.message.payload.timestamp ∧
      -- Its withdrawals have the root of those that `state` expects.
      ∃ root, SszType.hashTreeRoot
          (signed.message.payload.withdrawals (Nat.le_trans (by decide) gloas)) = .ok root ∧
        SszType.hashTreeRoot (state.payloadExpectedWithdrawals gloas) = .ok root := by
  cases known : store.blocks[signed.message.beaconBlockRoot]? with
  | none =>
    simp [validateExecutionPayloadEnvelope, known, pure, Except.pure] at accepted
    split at accepted <;> simp at accepted
  | some block =>
  cases held : store.blockStates[signed.message.beaconBlockRoot]? with
  | none =>
    simp [validateExecutionPayloadEnvelope, known, held, pure, Except.pure] at accepted
    split at accepted <;> simp at accepted
  | some state =>
  unfold validateExecutionPayloadEnvelope at accepted
  simp only [known, held, andThenM_eq_ok_accept, ignoreUnless_eq_accept, rejectUnless_eq_accept,
    beq_iff_eq, bind_ok_iff, mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at accepted
  obtain ⟨-, -, -, -, slot, parent, builder, mix, gas, hash, _, rooted, rfl, -, -, -, -, -, prev,
    _, timed, rfl, -, _, withdrawn, _, expected, rfl, -, _, signature, rfl⟩ := accepted
  exact ⟨block, state, rfl, rfl, signature, parent, builder, mix, gas, hash, rooted, slot.symm,
    prev, timed, _, withdrawn, expected⟩

end Envelope

/-! ## Votes on payloads -/

section PayloadAttestation

variable {message : PayloadAttestationMessage} {currentTimeMs : UInt64} {current : Bool}
  {block : BeaconBlock preset fork} {state : BeaconState preset fork}
  {validator : Validator} {committee : PayloadTimelinessCommittee preset} {valid : Bool}

/-- From Gloas, a vote whose member has a valid vote at its slot already is ignored. -/
theorem validatePayloadAttestationMessage_of_seen
    (gloasSlot : config.GLOAS_FORK_EPOCH ≤ computeEpochAtSlot preset message.data.slot)
    (known : (message.data.slot, message.validatorIndex) ∈ seen.payloadAttestationValidators) :
    validatePayloadAttestationMessage config checks seen store gloas message currentTimeMs =
      .ok (.ignore "already seen payload attestation from this validator") := by
  simp [validatePayloadAttestationMessage, gloasSlot, known, pure, Except.pure]

/-- A valid vote records its key, so a vote of its member at its slot is then ignored. -/
theorem validatePayloadAttestationMessage_recordPayloadAttestationMessage
    -- Let `other` be a second vote.
    {other : PayloadAttestationMessage}
    -- The epoch of the slot of `other` is at least the Gloas fork epoch.
    (gloasSlot : config.GLOAS_FORK_EPOCH ≤ computeEpochAtSlot preset other.data.slot)
    -- The vote `other` has the slot of `message`.
    (sameSlot : other.data.slot = message.data.slot)
    -- The vote `other` has the validator index of `message`.
    (sameValidator : other.validatorIndex = message.validatorIndex) :
    -- Once `message` is recorded, `other` is ignored as a duplicate.
    validatePayloadAttestationMessage config checks
        (seen.recordPayloadAttestationMessage message) store gloas other currentTimeMs =
      .ok (.ignore "already seen payload attestation from this validator") :=
  validatePayloadAttestationMessage_of_seen gloasSlot (by
    simp [Seen.recordPayloadAttestationMessage, sameSlot, sameValidator])

/-- The checks of a vote read the messages seen only at the slot and the member of the vote. -/
theorem validatePayloadAttestationMessage_congr_seen
    -- Let `other` be a second record of the messages seen.
    {other : Seen}
    -- The two records agree on whether a vote of the member of the vote, at its slot, was seen.
    (same : (message.data.slot, message.validatorIndex) ∈ seen.payloadAttestationValidators ↔
      (message.data.slot, message.validatorIndex) ∈ other.payloadAttestationValidators) :
    -- The checks of the vote give the same outcome on both records.
    validatePayloadAttestationMessage config checks seen store gloas message currentTimeMs =
      validatePayloadAttestationMessage config checks other store gloas message currentTimeMs := by
  have contains : seen.payloadAttestationValidators.contains
      (message.data.slot, message.validatorIndex) =
      other.payloadAttestationValidators.contains (message.data.slot, message.validatorIndex) :=
    Bool.eq_iff_iff.mpr (by simpa only [List.contains_iff_mem] using same)
  simp only [validatePayloadAttestationMessage, contains]

/-- Once its inputs are computed, the outcome of a vote is its chain of checks, in order. -/
theorem validatePayloadAttestationMessage_eq
    -- The clock gives `current`: whether it is in the slot of the vote, up to the disparity.
    (clock : store.isCurrentSlot config message.data.slot currentTimeMs = .ok current)
    -- The store holds `block` for the block root of the vote.
    (known : store.blocks[message.data.beaconBlockRoot]? = some block)
    -- The store holds `state` as the state after that block.
    (held : store.blockStates[message.data.beaconBlockRoot]? = some state)
    -- The validator index of the vote names `validator` in `state`.
    (found : state.validators.data[message.validatorIndex.toNat]? = some validator)
    -- The payload timeliness committee of the slot of the vote, in `state`, is `committee`.
    (seated : getPtc config state gloas message.data.slot = .ok committee)
    -- The check of the vote signature by `validator`, under the committee domain, gives `valid`.
    (signature : isValidSignatureAtSlot config checks state DOMAIN_PTC_ATTESTER message.data.slot
      message.data validator.pubkey message.signature = .ok valid) :
    -- The outcome is the chain of checks below, in order.
    validatePayloadAttestationMessage config checks seen store gloas message currentTimeMs =
      -- Reject the vote unless the epoch of its slot is at least the Gloas fork epoch.
      .ok ((rejectUnless (config.GLOAS_FORK_EPOCH ≤ computeEpochAtSlot preset message.data.slot)
          "payload attestation's slot is pre-gloas").andThen fun _ =>
        -- Ignore it if a valid vote of its member at its slot was already seen.
        (ignoreUnless (!seen.payloadAttestationValidators.contains
            (message.data.slot, message.validatorIndex))
          "already seen payload attestation from this validator").andThen fun _ =>
        -- Ignore it unless the clock is in its slot.
        (ignoreUnless current "payload attestation is not for the current slot").andThen fun _ =>
        -- Ignore it unless the block is at the slot of the vote.
        (ignoreUnless (block.slot == message.data.slot)
          "payload attestation's block is not at the assigned slot").andThen fun _ =>
        -- Reject it unless its validator index is in `committee`.
        (rejectUnless (committee.toList.contains message.validatorIndex)
          "validator is not in the payload timeliness committee").andThen fun _ =>
        -- Reject it unless the signature is valid.
        rejectUnless valid "invalid payload attestation signature") := by
  unfold validatePayloadAttestationMessage
  simp only [clock, known, held, found, seated, signature, bind, Except.bind, pure,
    Except.pure, Except.mapError, ignoreUnless_andThenM, ignoreUnless_andThen,
    rejectUnless_andThenM, rejectUnless_andThen, apply_ite (Except.ok (ε := ForkChoiceError))]

/-- Once its inputs are computed, a vote is ignored exactly in three cases, all from Gloas. -/
theorem validatePayloadAttestationMessage_ignored
    -- The clock gives `current`: whether it is in the slot of the vote, up to the disparity.
    (clock : store.isCurrentSlot config message.data.slot currentTimeMs = .ok current)
    -- The store holds `block` for the block root of the vote.
    (known : store.blocks[message.data.beaconBlockRoot]? = some block)
    -- The store holds `state` as the state after that block.
    (held : store.blockStates[message.data.beaconBlockRoot]? = some state)
    -- The validator index of the vote names `validator` in `state`.
    (found : state.validators.data[message.validatorIndex.toNat]? = some validator)
    -- The payload timeliness committee of the slot of the vote, in `state`, is `committee`.
    (seated : getPtc config state gloas message.data.slot = .ok committee)
    -- The check of the vote signature by `validator`, under the committee domain, gives `valid`.
    (signature : isValidSignatureAtSlot config checks state DOMAIN_PTC_ATTESTER message.data.slot
      message.data validator.pubkey message.signature = .ok valid) :
    -- The vote is ignored for some reason exactly when the facts below hold.
    (∃ reason, validatePayloadAttestationMessage config checks seen store gloas message
        currentTimeMs = .ok (.ignore reason)) ↔
      -- The epoch of its slot is at least the Gloas fork epoch, else the vote is rejected first.
      config.GLOAS_FORK_EPOCH ≤ computeEpochAtSlot preset message.data.slot ∧
        -- And either a valid vote of its member at its slot was already seen.
        ((message.data.slot, message.validatorIndex) ∈ seen.payloadAttestationValidators ∨
          -- Or the clock is not in its slot.
          current = false ∨
          -- Or the block is not at the slot of the vote.
          block.slot ≠ message.data.slot) := by
  rw [validatePayloadAttestationMessage_eq clock known held found seated signature]
  simp only [Except.ok.injEq, ignoreUnless_andThen, rejectUnless_andThen]
  repeat' split
  all_goals simp_all
  all_goals intros
  all_goals simp_all [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]
  all_goals omega

/-- Once its inputs are computed, a vote is valid exactly when every check passes. -/
theorem validatePayloadAttestationMessage_eq_accept
    -- The clock gives `current`: whether it is in the slot of the vote, up to the disparity.
    (clock : store.isCurrentSlot config message.data.slot currentTimeMs = .ok current)
    -- The store holds `block` for the block root of the vote.
    (known : store.blocks[message.data.beaconBlockRoot]? = some block)
    -- The store holds `state` as the state after that block.
    (held : store.blockStates[message.data.beaconBlockRoot]? = some state)
    -- The validator index of the vote names `validator` in `state`.
    (found : state.validators.data[message.validatorIndex.toNat]? = some validator)
    -- The payload timeliness committee of the slot of the vote, in `state`, is `committee`.
    (seated : getPtc config state gloas message.data.slot = .ok committee)
    -- The check of the vote signature by `validator`, under the committee domain, gives `valid`.
    (signature : isValidSignatureAtSlot config checks state DOMAIN_PTC_ATTESTER message.data.slot
      message.data validator.pubkey message.signature = .ok valid) :
    -- The vote is accepted exactly when all the facts below hold.
    validatePayloadAttestationMessage config checks seen store gloas message currentTimeMs =
        .ok accept ↔
      -- The epoch of its slot is at least the Gloas fork epoch.
      config.GLOAS_FORK_EPOCH ≤ computeEpochAtSlot preset message.data.slot ∧
        -- No valid vote of its member at its slot was seen yet.
        (message.data.slot, message.validatorIndex) ∉ seen.payloadAttestationValidators ∧
        -- The clock is in its slot.
        current = true ∧
        -- The block is at the slot of the vote.
        block.slot = message.data.slot ∧
        -- Its validator index is in `committee`.
        message.validatorIndex ∈ committee.toList ∧
        -- The signature is valid.
        valid = true := by
  rw [validatePayloadAttestationMessage_eq clock known held found seated signature]
  simp only [Except.ok.injEq, ignoreUnless_andThen, rejectUnless_andThen]
  repeat' split
  all_goals simp_all
  all_goals intros
  all_goals simp_all [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]
  all_goals omega

/-- An accepted vote names a member of the payload timeliness committee of a state.

That state is the state of the block that the vote names. -/
theorem exists_mem_ptc_of_validatePayloadAttestationMessage_eq_accept
    -- The vote is accepted.
    (accepted : validatePayloadAttestationMessage config checks seen store gloas message
      currentTimeMs = .ok accept) :
    -- There are a block, its state, a validator and a committee with the facts below.
    ∃ block state validator committee,
      -- The store holds `block` for the block root of the vote.
      store.blocks[message.data.beaconBlockRoot]? = some block ∧
      -- The block is at the slot of the vote.
      block.slot = message.data.slot ∧
      -- The store holds `state` as the state after that block.
      store.blockStates[message.data.beaconBlockRoot]? = some state ∧
      -- The validator index of the vote names `validator` in `state`.
      state.validators.data[message.validatorIndex.toNat]? = some validator ∧
      -- The payload timeliness committee of the slot of the vote, in `state`, is `committee`.
      getPtc config state gloas message.data.slot = .ok committee ∧
      -- The validator index of the vote is in `committee`.
      message.validatorIndex ∈ committee.toList ∧
      -- The checks accept the signature of `validator` in the committee domain of the vote's epoch.
      isValidSignatureAtSlot config checks state DOMAIN_PTC_ATTESTER message.data.slot
        message.data validator.pubkey message.signature = .ok true := by
  unfold validatePayloadAttestationMessage at accepted
  -- An accepted vote passed the fork, seen-key and clock checks before the block lookup.
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  -- An unknown block is ignored, so the block is known.
  obtain ⟨block, known⟩ :
      ∃ block, store.blocks[message.data.beaconBlockRoot]? = some block := by
    cases h : store.blocks[message.data.beaconBlockRoot]? <;> simp_all [pure, Except.pure]
  simp only [known] at accepted
  -- A block without a state is rejected, so the block has a state.
  obtain ⟨state, held⟩ :
      ∃ state, store.blockStates[message.data.beaconBlockRoot]? = some state := by
    cases h : store.blockStates[message.data.beaconBlockRoot]? <;> simp_all [pure, Except.pure]
  simp only [held] at accepted
  -- The block-slot check passed, so the block is at the vote's slot.
  obtain ⟨atSlot, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  -- An index out of range is rejected, so the index names a validator.
  obtain ⟨validator, found⟩ :
      ∃ validator, state.validators.data[message.validatorIndex.toNat]? = some validator := by
    cases h : state.validators.data[message.validatorIndex.toNat]? <;>
      simp_all [pure, Except.pure]
  simp only [found] at accepted
  obtain ⟨committee, mapped, accepted⟩ := bind_ok_iff.mp accepted
  -- Mapping the accessor's error leaves a successful committee read intact.
  have seated := mapError_ok_iff.mp mapped
  -- Acceptance of the membership check makes the list test true.
  obtain ⟨member, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  -- Acceptance of the last check makes the signature valid.
  obtain ⟨valid, signed, accepted⟩ := bind_ok_iff.mp accepted
  obtain rfl : valid = true := by cases valid <;> simp_all [pure, Except.pure, rejectUnless]
  exact ⟨block, state, validator, committee, known, by simpa using atSlot, held, found, seated,
    List.contains_iff_mem.mp (rejectUnless_eq_accept.mp member), signed⟩

end PayloadAttestation

end EthLib.Consensus
