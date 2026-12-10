module

public import EthLib.Consensus.HonestBuilder
public import EthLib.Base.Proofs.MapM
public import EthLib.Consensus.Proofs.Containers.Block
public import EthLib.Consensus.Proofs.Transition.PayloadInputs
public import EthLib.Cryptography.Proofs.Bls.SignaturesCorrect

/-!
# Proofs: the bid, the envelope and the signatures of an honest builder

It states what a bid and an envelope hold when they are built.

From Gloas, the envelope of a bid passes most checks against the state after the block of that bid.

A bid or an envelope signed with the key of its signer passes its check.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Serialization.Ssz

variable {preset : Preset} {fork : Base.Fork} {state : BeaconState preset fork}

/-! ## The bid and the envelope -/

section Build

variable {payload : ExecutionPayload preset fork} {requests : ExecutionRequests preset fork}
  {blobKzgCommitments : BlobKZGCommitments preset fork} {feeRecipient : ExecutionAddress}
  {inclusionListBits : Since .hegota fork (InclusionListBits preset)}

/-- A bid is built exactly when its fields are those of its payload, its state and its inputs.

Its parent root is the root of the latest block header of the state.

Its root of the requests is the root of the requests of the payload.

Its parent hash, block hash, RANDAO mix and gas limit are those of the payload.

It asks for no payment on the execution layer, and its other fields are the inputs. -/
theorem getExecutionPayloadBid_eq_ok_iff {slot : Slot} {builderIndex : BuilderIndex}
    {value : Gwei} {bid : ExecutionPayloadBid preset fork} :
    getExecutionPayloadBid state payload requests blobKzgCommitments slot feeRecipient
        builderIndex value inclusionListBits = .ok bid ↔
      SszType.hashTreeRoot state.latestBlockHeader = .ok bid.parentBlockRoot ∧
      SszType.hashTreeRoot requests = .ok bid.executionRequestsRoot ∧
      bid.parentBlockHash = payload.parentHash ∧ bid.blockHash = payload.blockHash ∧
      bid.prevRandao = payload.prevRandao ∧ bid.gasLimit = payload.gasLimit ∧
      bid.feeRecipient = feeRecipient ∧ bid.builderIndex = builderIndex ∧ bid.slot = slot ∧
      bid.value = value ∧ bid.executionPayment = 0 ∧
      bid.blobKzgCommitments = blobKzgCommitments ∧ bid.inclusionListBits = inclusionListBits := by
  unfold getExecutionPayloadBid
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq]
  constructor
  · rintro ⟨_, rooted, _, requested, rfl⟩
    exact ⟨rooted, requested, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · cases bid
    rintro ⟨rooted, requested, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨_, rooted, _, requested, rfl⟩

/-- A self-built bid is the bid of the reserved builder index, for the slot of the state.

It has no value, and the signature at infinity. -/
theorem getSelfBuiltExecutionPayloadBid_eq_ok_iff
    {signed : SignedExecutionPayloadBid preset fork} :
    getSelfBuiltExecutionPayloadBid state payload requests blobKzgCommitments feeRecipient
        inclusionListBits = .ok signed ↔
      getExecutionPayloadBid state payload requests blobKzgCommitments state.slot feeRecipient
          BUILDER_INDEX_SELF_BUILD 0 inclusionListBits = .ok signed.message ∧
        signed.signature = Signatures.G2_POINT_AT_INFINITY := by
  unfold getSelfBuiltExecutionPayloadBid
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq]
  constructor
  · rintro ⟨_, built, rfl⟩
    exact ⟨built, rfl⟩
  · cases signed
    rintro ⟨built, rfl⟩
    exact ⟨_, built, rfl⟩

/-- A self-built bid passes the checks of the builder of a bid, on every state. -/
theorem checkBidBuilder_of_getSelfBuiltExecutionPayloadBid {config : Config}
    {checks : SignatureChecks} {other : BeaconState preset fork} (gloas : .glamsterdam ≤ fork)
    {signed : SignedExecutionPayloadBid preset fork}
    (built : getSelfBuiltExecutionPayloadBid state payload requests blobKzgCommitments
      feeRecipient inclusionListBits = .ok signed) :
    checkBidBuilder config checks other gloas signed = .ok () := by
  obtain ⟨made, signature⟩ := getSelfBuiltExecutionPayloadBid_eq_ok_iff.mp built
  obtain ⟨-, -, -, -, -, -, -, builder, -, value, -⟩ := getExecutionPayloadBid_eq_ok_iff.mp made
  simp [checkBidBuilder, builder, value, signature, ensure]

/-- An envelope is built exactly when it reveals the payload and the requests.

It names the builder of the bid of the block, the root of the block and the parent of the block. -/
theorem getExecutionPayloadEnvelope_eq_ok_iff {block : BeaconBlock preset fork}
    {gloas : .glamsterdam ≤ fork} {envelope : ExecutionPayloadEnvelope preset fork} :
    getExecutionPayloadEnvelope block gloas payload requests = .ok envelope ↔
      SszType.hashTreeRoot block = .ok envelope.beaconBlockRoot ∧ envelope.payload = payload ∧
      envelope.executionRequests = requests ∧
      envelope.builderIndex = (block.body.signedExecutionPayloadBid gloas).message.builderIndex ∧
      envelope.parentBeaconBlockRoot = block.parentRoot := by
  unfold getExecutionPayloadEnvelope
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq]
  constructor
  · rintro ⟨_, rooted, rfl⟩
    exact ⟨rooted, rfl, rfl, rfl, rfl⟩
  · cases envelope
    rintro ⟨rooted, rfl, rfl, rfl, rfl⟩
    exact ⟨_, rooted, rfl⟩

/-- The envelope of a payload passes most checks against the state after the block of its bid.

The block carries a bid that a builder built from the payload and its requests.

The block passes its steps, and commits to the root of the state after it. -/
theorem getExecutionPayloadEnvelope_checks {config : Config} {checks : SignatureChecks}
    {engine : ExecutionEngine preset fork} {pre post : BeaconState preset fork}
    (gloas : .glamsterdam ≤ fork) {block : BeaconBlock preset fork} {slot : Slot}
    {builderIndex : BuilderIndex} {value : Gwei}
    {envelope : ExecutionPayloadEnvelope preset fork}
    (built : getExecutionPayloadBid state payload requests blobKzgCommitments slot feeRecipient
      builderIndex value inclusionListBits =
        .ok (block.body.signedExecutionPayloadBid gloas).message)
    (processed : processBlock config checks engine pre block = .ok post)
    (committed : SszType.hashTreeRoot post = .ok block.stateRoot)
    (enveloped : getExecutionPayloadEnvelope block gloas payload requests = .ok envelope) :
    let bid := post.latestExecutionPayloadBid gloas
    -- The envelope then names that block, by the root that the check computes, and its parent.
    (∃ stateRoot, SszType.hashTreeRoot post = .ok stateRoot ∧
      SszType.hashTreeRoot { post.latestBlockHeader with stateRoot } =
        .ok envelope.beaconBlockRoot) ∧
    envelope.parentBeaconBlockRoot = post.latestBlockHeader.parentRoot ∧
    -- It agrees with the state's bid on the builder, the mix, the gas limit and the block hash.
    envelope.builderIndex = bid.builderIndex ∧ envelope.payload.prevRandao = bid.prevRandao ∧
    envelope.payload.gasLimit = bid.gasLimit ∧ envelope.payload.blockHash = bid.blockHash ∧
    -- It also agrees with that bid on the root of the requests.
    SszType.hashTreeRoot envelope.executionRequests = .ok bid.executionRequestsRoot ∧
    -- The slot of the bid is the slot of the state.
    --
    -- So a payload for that slot passes the slot check.
    slot = post.slot ∧
    -- The payload also builds on the latest block hash of the state.
    envelope.payload.parentHash = post.latestBlockHash gloas := by
  obtain ⟨blockRoot, rfl, rfl, builder, parentRoot⟩ :=
    getExecutionPayloadEnvelope_eq_ok_iff.mp enveloped
  obtain ⟨-, requestsRoot, parentHash, blockHash, randao, gasLimit, -, -, bidSlot, -⟩ :=
    getExecutionPayloadBid_eq_ok_iff.mp built
  have kept := latestExecutionPayloadBid_processBlock gloas processed
  obtain ⟨bodyRoot, bodyRooted, header⟩ := latestBlockHeader_processBlock processed
  obtain ⟨_, _, withdrawn, _, _, _, _, _, bidOk, slotKept, -, -, -⟩ :=
    processBlock_steps gloas processed
  obtain ⟨-, -, checkedSlot, -⟩ :=
    checkExecutionPayloadBid_ok_iff.mp (processExecutionPayloadBid_ok bidOk).1
  simp only [kept, header]
  refine ⟨⟨block.stateRoot, committed, ?_⟩, parentRoot, builder, randao.symm, gasLimit.symm,
    blockHash.symm, requestsRoot, ?_, ?_⟩
  · rw [← blockRoot]
    exact BeaconBlock.hashTreeRoot_header bodyRooted
  · rw [← bidSlot, checkedSlot, slotKept]
    exact ((payloadInputs_processExecutionPayloadBid bidOk).slot).symm
  · rw [latestBlockHash_processBlock gloas processed, kept, parentHash]

end Build

/-- The root that a builder signs for a bid is the root of its check in a scheduled state.

The checking state must give its current epoch the version that the schedule gives the bid. -/
theorem builderSigningRoot_bid {config : Config} {signerFork : Base.Fork}
    {signer : BeaconState preset signerFork} {bid : ExecutionPayloadBid preset fork} {root : Root}
    (chain : signer.genesisValidatorsRoot = state.genesisValidatorsRoot)
    (scheduled : state.forkVersions.versionAt (getCurrentEpoch state) =
      config.computeForkVersion (computeEpochAtSlot preset bid.slot))
    (rooted : executionPayloadBidSigningRoot config signer bid = .ok root) :
    builderSigningRoot config state bid = .ok root := by
  unfold executionPayloadBidSigningRoot at rooted
  obtain ⟨domain, domained, rooted⟩ := bind_ok_iff.mp rooted
  simp [builderSigningRoot, getDomain, liftAccessor, liftSsz, scheduled, ← chain, domained,
    rooted, bind, Except.bind, Except.mapError]

/-- A signature by a secret key, of a root that has a value, verifies under its public key.

It returns that root. -/
private theorem verify_of_signed {key : Signatures.SecretKey}
    {rootResult : Except TransitionError Root} {signature : BLSSignature}
    (signedBy : (do
        let root ← rootResult.mapError BuilderSigningError.root
        (Signatures.sign key (packBytes root)).mapError .bls :
          Except BuilderSigningError BLSSignature) = .ok signature) :
    ∃ root, rootResult = .ok root ∧ Signatures.verify (Signatures.skToPk key)
      (packBytes root) signature = true := by
  -- Split the bind with lemmas, so the kernel never evaluates the signature.
  obtain ⟨root, rooted, signs⟩ := bind_ok_iff.mp signedBy
  rw [mapError_ok_iff] at rooted signs
  obtain ⟨signature', signs', verifies⟩ := Signatures.verify_sign key (packBytes root)
  rw [signs', Except.ok.injEq] at signs
  subst signs
  exact ⟨root, rooted, verifies⟩

/-- A bid signed with the key of its builder passes the check of its signature.

The builder may sign from a state of any fork on the chain, such as the last state before Gloas.

The checking state must give its current epoch the version that the schedule gives the bid. -/
theorem verifyExecutionPayloadBidSignature_of_sign {config : Config}
    (gloas : .glamsterdam ≤ fork) {signerFork : Base.Fork} {signer : BeaconState preset signerFork}
    {signed : SignedExecutionPayloadBid preset fork} {key : Signatures.SecretKey}
    {builder : Builder}
    (registered : getBuilder state gloas signed.message.builderIndex = .ok builder)
    (owned : builder.pubkey = Signatures.skToPk key)
    (chain : signer.genesisValidatorsRoot = state.genesisValidatorsRoot)
    (scheduled : state.forkVersions.versionAt (getCurrentEpoch state) =
      config.computeForkVersion (computeEpochAtSlot preset signed.message.slot))
    (signedBy : getExecutionPayloadBidSignature config signer signed.message key =
      .ok signed.signature) :
    verifyExecutionPayloadBidSignature config .bls state gloas signed = .ok true := by
  unfold getExecutionPayloadBidSignature at signedBy
  obtain ⟨root, rooted, verifies⟩ := verify_of_signed signedBy
  -- The bid is signed under the scheduled version, and checked under the version of the state.
  have checked := builderSigningRoot_bid chain scheduled (liftSsz_ok.mp rooted)
  unfold verifyExecutionPayloadBidSignature
  rw [show liftAccessor (getBuilder state gloas signed.message.builderIndex) = .ok builder by
    rw [registered]; rfl, checked]
  show Except.ok (Signatures.verify builder.pubkey (packBytes root)
    signed.signature) = .ok true
  rw [owned]
  exact congrArg Except.ok verifies

/-- For a self-build, the signer of an envelope is the proposer of the latest block. -/
theorem envelopeSignerKey_selfBuild (gloas : .glamsterdam ≤ fork) :
    envelopeSignerKey state gloas BUILDER_INDEX_SELF_BUILD =
      (fun validator => validator.pubkey) <$>
        liftAccessor (getValidator state state.latestBlockHeader.proposerIndex) := by
  simp only [envelopeSignerKey, ↓reduceIte]
  cases liftAccessor (getValidator state state.latestBlockHeader.proposerIndex) <;> rfl

/-- Otherwise the signer of an envelope is its builder. -/
theorem envelopeSignerKey_builder (gloas : .glamsterdam ≤ fork) {index : BuilderIndex}
    (notSelf : index ≠ BUILDER_INDEX_SELF_BUILD) :
    envelopeSignerKey state gloas index =
      (fun builder => builder.pubkey) <$> liftAccessor (getBuilder state gloas index) := by
  simp only [envelopeSignerKey, notSelf, ↓reduceIte]
  cases liftAccessor (getBuilder state gloas index) <;> rfl

/-- An envelope signed with the key of its signer passes the check of its signature.

The signer is the builder of the envelope, or the proposer of the latest block for a self-build. -/
theorem verifyExecutionPayloadEnvelopeSignature_of_sign {config : Config}
    (gloas : .glamsterdam ≤ fork) {signed : SignedExecutionPayloadEnvelope preset fork}
    {key : Signatures.SecretKey}
    (owned : envelopeSignerKey state gloas signed.message.builderIndex =
      .ok (Signatures.skToPk key))
    (signedBy : getExecutionPayloadEnvelopeSignature config state signed.message key =
      .ok signed.signature) :
    verifyExecutionPayloadEnvelopeSignature config .bls state gloas signed = .ok true := by
  -- An envelope is signed and checked under the domain of the current epoch.
  unfold getExecutionPayloadEnvelopeSignature at signedBy
  obtain ⟨root, rooted, verifies⟩ := verify_of_signed signedBy
  unfold verifyExecutionPayloadEnvelopeSignature
  rw [owned, show builderSigningRoot config state signed.message = .ok root from rooted]
  show Except.ok (Signatures.verify (Signatures.skToPk key) (packBytes root)
    signed.signature) = .ok true
  exact congrArg Except.ok verifies

/-! ## The whole check of an envelope -/

/-- From Gloas: the payload that an honest execution layer builds for the slot of a state.

It carries the payload attributes of the slot: its time, its number and the expected withdrawals.

The execution layer then accepts the request of the envelope. -/
structure HonestPayloadBuild (config : Config) (engine : ExecutionEngine preset fork)
    (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (envelope : ExecutionPayloadEnvelope preset fork) : Prop where
  /-- The timestamp is the time of the slot of the state. -/
  timestamp : computeTimeAtSlot config state.genesisTime state.slot = .ok envelope.payload.timestamp
  /-- The slot number is the slot of the state. -/
  slot : envelope.payload.slotNumber gloas = state.slot
  /-- The withdrawals are those that the state expects. -/
  withdrawals : envelope.payload.withdrawals (Nat.le_trans (by decide) gloas) =
    state.payloadExpectedWithdrawals gloas
  /-- Their count fits the word of their root, as `ExecutionPayload.header_total` asks. -/
  withdrawalsSized : SszType.Sized (envelope.payload.withdrawals (Nat.le_trans (by decide) gloas))
  /-- The execution layer accepts the request with the commitments of the bid of the state. -/
  accepted : ∀ bound, engine.verifyAndNotifyNewPayload (envelope.newPayloadRequest
    (state.latestExecutionPayloadBid gloas).blobKzgCommitments.data bound) = .ok true

/-- From Gloas: the signed envelope of an honest builder passes every check of an envelope.

The bid and the envelope are built from one payload and its requests.

The block of its bid passes its steps and commits to the root of the state after it.

The execution layer builds the payload honestly for that state. -/
theorem verifyExecutionPayloadEnvelope_of_honestPayloadBuild {config : Config}
    {checks : SignatureChecks} {engine : ExecutionEngine preset fork}
    {pre post : BeaconState preset fork} (gloas : .glamsterdam ≤ fork)
    {block : BeaconBlock preset fork} {payload : ExecutionPayload preset fork}
    {requests : ExecutionRequests preset fork}
    {blobKzgCommitments : BlobKZGCommitments preset fork} {slot : Slot}
    {feeRecipient : ExecutionAddress} {builderIndex : BuilderIndex} {value : Gwei}
    {inclusionListBits : Since .hegota fork (InclusionListBits preset)}
    {envelope : ExecutionPayloadEnvelope preset fork} {key : Signatures.SecretKey}
    {signature : BLSSignature}
    (built : getExecutionPayloadBid state payload requests blobKzgCommitments slot feeRecipient
      builderIndex value inclusionListBits =
        .ok (block.body.signedExecutionPayloadBid gloas).message)
    (processed : processBlock config checks engine pre block = .ok post)
    (committed : SszType.hashTreeRoot post = .ok block.stateRoot)
    (enveloped : getExecutionPayloadEnvelope block gloas payload requests = .ok envelope)
    (honest : HonestPayloadBuild config engine post gloas envelope)
    -- The blob schedule allows at most the commitments that a request holds.
    --
    -- `getBlobParameters_le_of_blobScheduleValid` gives this for a valid schedule.
    (fits : (config.getBlobParameters (getCurrentEpoch post)).maxBlobsPerBlock ≤
      preset.MAX_BLOB_COMMITMENTS_PER_BLOCK)
    -- The builder signs with the key of the signer of the envelope.
    (owned : envelopeSignerKey post gloas envelope.builderIndex = .ok (Signatures.skToPk key))
    (signedBy : getExecutionPayloadEnvelopeSignature config post envelope key = .ok signature) :
    verifyExecutionPayloadEnvelope config .bls engine post gloas ⟨envelope, signature⟩ =
      .ok () := by
  obtain ⟨⟨stateRoot, stateRooted, blockRooted⟩, parentRoot, builder, randao, gasLimit, blockHash,
    requestsRoot, -, parentHash⟩ :=
    getExecutionPayloadEnvelope_checks gloas built processed committed enveloped
  have signatureOk := verifyExecutionPayloadEnvelopeSignature_of_sign (state := post) gloas
    (signed := ⟨envelope, signature⟩) owned signedBy
  -- The bid passed its blob limit in a state of the slot of the state after the block.
  obtain ⟨_, _, _, _, _, _, _, _, bidOk, slotKept, -, -, -⟩ :=
    processBlock_steps gloas processed
  obtain ⟨-, size, -⟩ := checkExecutionPayloadBid_ok_iff.mp (processExecutionPayloadBid_ok bidOk).1
  have bidSlot := (payloadInputs_processExecutionPayloadBid bidOk).slot
  have kept := latestExecutionPayloadBid_processBlock gloas processed
  have bound : (post.latestExecutionPayloadBid gloas).blobKzgCommitments.data.size ≤
      preset.MAX_BLOB_COMMITMENTS_PER_BLOCK.toNat := by
    rw [kept]
    refine Nat.le_trans size (UInt64.le_iff_toNat_le.mp ?_)
    dsimp only at bidSlot
    rwa [getCurrentEpoch, ← bidSlot, ← slotKept]
  -- The expected withdrawals have a root, which the payload's withdrawals share.
  have fieldSized := honest.withdrawalsSized
  rw [honest.withdrawals] at fieldSized
  obtain ⟨withdrawalsRoot, withdrawalsRooted⟩ := SszType.hashTreeRoot_total fieldSized
  unfold verifyExecutionPayloadEnvelope
  simp only [signatureOk, ensure, liftSsz, stateRooted, blockRooted, parentRoot, builder, randao,
    gasLimit, blockHash, requestsRoot, honest.slot, parentHash, honest.timestamp,
    honest.withdrawals, withdrawalsRooted, bound, honest.accepted bound, bind, Except.bind,
    Except.mapError, liftAccessor, liftArith, ↓reduceIte, ↓reduceDIte]

end EthLib.Consensus
