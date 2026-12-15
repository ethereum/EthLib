module

public import EthLib.Consensus.BuilderApi
public import EthLib.Consensus.BuilderApi.AuthData
public import EthLib.Consensus.BuilderApi.Bid
public import EthLib.Consensus.BuilderApi.Encoding
public import EthLib.Consensus.BuilderApi.GloasBid
public import EthLib.Consensus.BuilderApi.Registration
public import EthLib.Consensus.BuilderApi.RequestAuth
public import EthLib.Consensus.BuilderApi.Submit
public import EthLib.Consensus.Exports.BeaconApiIdentifiers
public import EthLib.Consensus.Exports.Parameters
public import EthLib.Consensus.Exports.Ssz
public import EthLib.Consensus.Exports.Transition
public import EthLib.Cryptography.Exports.Bls
public import EthLib.Serialization.Exports.Ssz

/-!
# `Exports.BuilderApi`

C-ABI exports for Builder API signature checks, registrations, bids, unblinding and bid valuation.

Two more exports write and read the JSON body of a response, which carries its version.

One more gives the default data of a Gloas request, from the builder's URL.

The value of a bid is capped by the proposer's cap on the execution payment.

From Bellatrix to Fulu, a signed registration or bid carries the key that signed it.

From Gloas, a request names the proposer's key outside the signed authentication.

The configuration names the chain, whose genesis fork version enters the domain.

For a signature check, an unknown name, an unsigned container or a fork out of range has code 0.

Bytes that do not decode, or a root that fails, keep the code of their SSZ error.

A failed step of the transition keeps its code, and its printed form on one line.

From PQ a validator has a leanXMSS key and no BLS key.

The Builder API gives the requests that a proposer signs no PQ form.

EthLib's choice: from PQ an export of such a request fails with code 0.

The check of a fetched bid and the submission of a full block take their checks of signatures.

Their C exports sit in the root of the exports that import leanVM, which check leanXMSS from PQ.
-/

public section

namespace EthLib.Consensus.Exports

open Base Serialization.Ssz
open EthLib.Exports (ExportError Result PyValue UnreadArgument pyExport rejectArgument toResult)

/-- Whether the signature of a signed message of the Builder API verifies. -/
def isValidBuilderSignatureOf (args : String × String × Option PyValue × String × ByteArray) :
    Result Bool := do
  let (name, fork, replacements, type, data) := args
  let preset ← presetOf name
  let fork ← forkOf fork.toUTF8 .pq
  unless HasBuilderApi fork do
    rejectArgument none s!"no Builder API messages at {fork.name}"
  let config ← configWithValue name replacements
  match type with
  | "SignedValidatorRegistrationV1" =>
    let signed ← toResult "input rejected" (SszType.deserialize SignedValidatorRegistrationV1 data)
    toResult "root rejected" (verifyRegistrationSignature config .bls signed)
  | "SignedBuilderBid" =>
    let signed ← toResult "input rejected"
      (SszType.deserialize (SignedBuilderBid preset fork) data)
    toResult "root rejected" (verifyBuilderBidSignature config .bls signed)
  | _ => rejectArgument none s!"no signed message {type} in the Builder API"

/-- Whether the signature of a signed message of the Builder API verifies.

The arguments are the name of the preset and of the configuration, the fork and replacements.

Then come the name of the container and its SSZ bytes. -/
@[export eth_consensus_is_valid_builder_signature]
def isValidBuilderSignatureExport (args : PyValue) : Result PyValue :=
  pyExport isValidBuilderSignatureOf args

/-- The root and the bytes of the signed block that a signed blinded block and a payload give.

The payload comes as the builder reveals it: alone before Deneb, with its blobs bundle from Deneb.

The bundle is decoded but not checked, since the header alone binds the payload.

None when the header of the payload is not the header of the blinded block. -/
def unblindOf (args : String × String × ByteArray × ByteArray) :
    Result (Option (Root × ByteArray)) := do
  let (name, fork, blinded, revealed) := args
  let preset ← presetOf name
  let fork ← forkOf fork.toUTF8 .pq
  if range : HasBuilderApi fork then
    let signed ← toResult "input rejected"
      (SszType.deserialize (SignedBlindedBeaconBlock preset fork) blinded)
    let payload ← (·.executionPayload) <$> toResult "payload rejected"
      (SszType.deserialize (RevealedPayload preset fork) revealed)
    match signed.unblind range payload with
    | .error (.headerMismatch ..) => return none
    | .error (.header fault) => toResult "header rejected" (.error fault)
    | .ok full =>
      let root ← toResult "root rejected" (SszType.hashTreeRoot full)
      let bytes ← toResult "value rejected" (SszType.serialize full)
      return some (root, bytes)
  else rejectArgument none s!"no Builder API messages at {fork.name}"

/-- The root and the bytes of the signed block that a signed blinded block and a payload give.

The arguments are the name of the preset, the fork, the signed blinded block and the payload.

The payload is the SSZ response of the builder, with its blobs bundle from Deneb.

None when the header of the payload is not the header of the blinded block. -/
@[export eth_consensus_unblind_signed_blinded_block]
def unblindExport (args : PyValue) : Result PyValue := pyExport unblindOf args

/-- The status of a request that submits a signed blinded block to the endpoint of a version.

The builder holds the state of the proposal and the payload of its bid.

The signatures are checked with BLS, as the source asks.

The execution layer accepts every payload. -/
def submitBlindedBlockStatusOf
    (args : String × String × ByteArray × ByteArray × ByteArray × String) : Result Nat := do
  let (name, fork, pre, blinded, payload, version) := args
  let preset ← presetOf name
  let fork ← forkOf fork.toUTF8 .pq
  let config ← configWithValue name none
  let version ← match version with
    | "v1" => pure BuilderApi.SubmitVersion.v1
    | "v2" => pure .v2
    | _ => rejectArgument none s!"no endpoint version {version}"
  if range : HasBuilderApi fork then
    let state ← toResult "state rejected" (SszType.deserialize (BeaconState preset fork) pre)
    let signed ← toResult "input rejected"
      (SszType.deserialize (SignedBlindedBeaconBlock preset fork) blinded)
    let payload ← toResult "payload rejected"
      (SszType.deserialize (ExecutionPayload preset fork) payload)
    return BuilderApi.submitBlindedBlockStatus config .bls (.constant true) state range payload
      signed version
  else rejectArgument none s!"no Builder API messages at {fork.name}"

/-- The status of a request that submits a signed blinded block: 200 or 202 when valid, else 400.

The arguments are the name of the preset, the fork and the state of the builder.

Then come the signed blinded block, the payload of the bid and the version, `v1` or `v2`. -/
@[export eth_consensus_submit_blinded_block_status]
def submitBlindedBlockStatusExport (args : PyValue) : Result PyValue :=
  pyExport submitBlindedBlockStatusOf args

/-- The status of a request that submits a full signed beacon block to the Gloas endpoint.

The builder holds the state of the proposal.

The given checks verify the signatures.

The export passes BLS checks before PQ, as the source asks, and leanXMSS ones from PQ.

The execution layer accepts every payload. -/
def submitSignedBlockStatusOf (checks : SignatureChecks)
    (args : String × String × ByteArray × ByteArray) : Result Nat := do
  let (name, fork, pre, signed) := args
  let preset ← presetOf name
  let fork ← forkOf fork.toUTF8 .pq
  let config ← configWithValue name none
  if .glamsterdam ≤ fork then
    let state ← toResult "state rejected" (SszType.deserialize (BeaconState preset fork) pre)
    let signed ← toResult "input rejected"
      (SszType.deserialize (SignedBeaconBlock preset fork) signed)
    return BuilderApi.submitSignedBlockStatus config checks (.constant true) state signed
  else rejectArgument none s!"no full block submission before Gloas, at {fork.name}"

/-- The name of the rule that refuses a registration. -/
def RegistrationError.reason : BuilderApi.RegistrationError → String
  | .unknownValidator _ => "unknown_validator"
  | .notEligible .. => "not_eligible"
  | .clockOverflow .. => "clock_overflow"
  | .tooFarInFuture .. => "too_far_in_future"
  | .olderThanPrevious .. => "older_than_previous"
  | .badSignature _ => "bad_signature"
  | .rootFailed _ => "root"

/-- None when a builder keeps a signed registration, or the rule that refuses it. -/
def processRegistrationOf
    (args : String × String × Option PyValue × ByteArray × List ByteArray × ByteArray × UInt64) :
    Result (Option String) := do
  let (name, fork, replacements, state, kept, data, now) := args
  let preset ← presetOf name
  let fork ← forkOf fork.toUTF8 .pq
  unless HasBuilderApi fork do
    rejectArgument none s!"no Builder API messages at {fork.name}"
  let config ← configWithValue name replacements
  let state ← toResult "state rejected" (SszType.deserialize (BeaconState preset fork) state)
  let entries ← kept.mapM fun bytes =>
    toResult "registry rejected" (SszType.deserialize SignedValidatorRegistrationV1 bytes)
  let signed ← toResult "input rejected" (SszType.deserialize SignedValidatorRegistrationV1 data)
  match BuilderApi.processRegistration config .bls state ⟨entries⟩ signed now with
  | .ok () => return none
  | .error (.rootFailed fault) => toResult "root rejected" (.error fault)
  | .error e => return some (RegistrationError.reason e)

/-- None when a builder keeps a signed registration, or the name of the rule that refuses it.

The arguments are the name of the preset and of the configuration, the fork and replacements.

Then come the state, the signed registrations the builder keeps, the one to check and the time.

The time is that of the builder's clock, in seconds. -/
@[export eth_consensus_process_registration]
def processRegistrationExport (args : PyValue) : Result PyValue :=
  pyExport processRegistrationOf args

/-- The value that SSZ bytes encode, with code 0 and a name for the input when they do not. -/
def decodeRejected (α : Type) [SszType α] (what : String) (bytes : ByteArray) : Result α :=
  toResult none ((SszType.deserialize α bytes).mapError fun e =>
    UnreadArgument.mk s!"{what} rejected: {reprStr e}")

/-- Whether a builder serves a request for a bid, on its state transitioned to the slot. -/
def isEligibleForBidOf
    (args : String × String × ByteArray × List ByteArray × UInt64 × Hash32 ×
      Cryptography.Bls.BLSPubkey) : Result Bool := do
  let (name, fork, state, kept, slot, parentHash, pubkey) := args
  let preset ← presetOf name
  let fork ← forkOf fork.toUTF8 .pq
  if range : HasBuilderApi fork then
    let state ← decodeRejected (BeaconState preset fork) "state" state
    let entries ← kept.mapM (decodeRejected SignedValidatorRegistrationV1 "registry")
    toResult none (liftAccessor (BuilderApi.isEligibleForBid state range ⟨entries⟩ slot
      parentHash pubkey))
  else rejectArgument none s!"no Builder API messages at {fork.name}"

/-- Whether a builder serves a request for a bid.

The arguments are the name of the preset, the fork, the state and the signed registrations kept.

Then come the slot, the parent hash and the key of the request.

The state is the builder's state, transitioned to the slot.

Bytes that do not decode have code 0, and a state with no proposer keeps the code of its error. -/
@[export eth_consensus_is_eligible_for_bid]
def isEligibleForBidExport (args : PyValue) : Result PyValue :=
  pyExport isEligibleForBidOf args

/-- The name of the rule that refuses a bid. -/
def BidError.reason : BuilderApi.BidError → String
  | .wrongParentHash .. => "wrong_parent_hash"
  | .wrongFeeRecipient .. => "wrong_fee_recipient"
  | .badSignature _ => "bad_signature"
  | .rootFailed _ => "root"

/-- None when a proposer accepts a signed bid, or the rule that refuses it. -/
def processBidOf
    (args : String × String × Option PyValue × ByteArray × ByteArray × ExecutionAddress) :
    Result (Option String) := do
  let (name, fork, replacements, state, data, feeRecipient) := args
  let preset ← presetOf name
  let fork ← forkOf fork.toUTF8 .pq
  if range : HasBuilderApi fork then
    let config ← configWithValue name replacements
    let state ← toResult "state rejected" (SszType.deserialize (BeaconState preset fork) state)
    let signed ← toResult "input rejected"
      (SszType.deserialize (SignedBuilderBid preset fork) data)
    match BuilderApi.processBid config .bls state range signed feeRecipient with
    | .ok () => return none
    | .error (.rootFailed fault) => toResult "root rejected" (.error fault)
    | .error e => return some (BidError.reason e)
  else rejectArgument none s!"no Builder API messages at {fork.name}"

/-- None when a proposer accepts a signed bid, or the name of the rule that refuses it.

The arguments are the name of the preset and of the configuration, the fork and replacements.

Then come the state of the proposal, the signed bid and the fee recipient that was registered. -/
@[export eth_consensus_process_bid]
def processBidExport (args : PyValue) : Result PyValue :=
  pyExport processBidOf args

/-- The proposer preferences that a node knows, by proposal slot and dependent root.

The first of the given preferences with that slot and root is the one found. -/
def preferencesByKey (known : List ProposerPreferences) (key : Slot × Root) :
    Option ProposerPreferences :=
  known.find? fun preferences => (preferences.proposalSlot, preferences.dependentRoot) == key

/-- From PQ a validator has a leanXMSS key and no BLS key, which signs a request to a builder.

The Builder API gives those requests no PQ form.

EthLib's choice: from PQ an export of one fails with code 0. -/
def rejectBlsRequests (fork : Fork) : Result Unit := do
  if .pq ≤ fork then
    rejectArgument none s!"{fork.name} removes the BLS keys that sign builder requests"

/-- From Gloas to Heze: whether a builder serves a request for a bid, on its store and state. -/
def isEligibleForBidGloasOf
    (args : StoreCaseArgs (ByteArray × List ByteArray × UInt64 × Hash32 × Root ×
      Cryptography.Bls.BLSPubkey)) : Result Bool := do
  let (name, fork, anchorState, anchorBlock, steps, verify, state, received, slot, parentHash,
    parentRoot, pubkey) := args
  let fork' ← forkOf fork.toUTF8 .pq
  unless .glamsterdam ≤ fork' do rejectArgument none s!"no Gloas bids at {fork'.name}"
  -- The request names the BLS key of its proposer.
  rejectBlsRequests fork'
  let ⟨preset, fork, _, store⟩ ← storeOfCase .bls (name, fork, anchorState, anchorBlock, steps,
    verify)
  if gloas : .glamsterdam ≤ fork then
    let state ← decodeRejected (BeaconState preset fork) "state" state
    let received ← received.mapM (decodeRejected ProposerPreferences "preferences")
    toResult none (BuilderApi.isEligibleForBidGloas store state gloas (preferencesByKey received)
      slot parentHash parentRoot pubkey)
  else rejectArgument none s!"no Gloas bids at {fork.name}"

/-- From Gloas to Heze: whether a builder serves a request for a bid.

The arguments start with a fork choice case, whose steps build the builder's store.

Then come the state, the preferences that the builder knows, and the slot of the request.

Then come the parent hash, the parent root and the key of the request.

Bytes that do not decode have code 0, and a value that cannot be read keeps its own code. -/
@[export eth_consensus_is_eligible_for_bid_gloas]
def isEligibleForBidGloasExport (args : PyValue) : Result PyValue :=
  pyExport isEligibleForBidGloasOf args

/-- The name of the rule that refuses a fetched bid. -/
def ValidateBidError.reason : BuilderApi.ValidateBidError → String
  | .inactiveBuilder _ => "inactive_builder"
  | .notPayloadBuilder .. => "not_payload_builder"
  | .tooManyBlobCommitments .. => "too_many_blob_commitments"
  | .wrongSlot .. => "wrong_slot"
  | .unknownPreferences .. => "unknown_preferences"
  | .wrongFeeRecipient .. => "wrong_fee_recipient"
  | .wrongParentHash .. => "wrong_parent_hash"
  | .repeatsParentHash _ => "repeats_parent_hash"
  | .wrongParentRoot .. => "wrong_parent_root"
  | .parentExitsBuilder _ => "parent_exits_builder"
  | .wrongPrevRandao .. => "wrong_prev_randao"
  | .incompatibleGasLimit .. => "incompatible_gas_limit"
  | .cannotCoverBid .. => "cannot_cover_bid"
  | .badSignature _ => "bad_signature"
  | .fault _ => "fault"

/-- From Gloas: None when a proposer accepts a fetched bid, or the rule that refuses it. -/
def validateBidOf (checks : SignatureChecks)
    (args : StoreCaseArgs (Option PyValue × ByteArray × Hash32 × List ByteArray × UInt64 ×
      ByteArray × ByteArray)) : Result (Option String) := do
  let (name, fork, anchorState, anchorBlock, steps, verify, replacements, state, parentHash,
    received, parentGasLimit, parentRequests, data) := args
  let fork' ← forkOf fork.toUTF8 .pq
  unless .glamsterdam ≤ fork' do rejectArgument none s!"no Gloas bids at {fork'.name}"
  let ⟨preset, fork, config, store⟩ ←
    storeOfCaseWith checks (name, fork, anchorState, anchorBlock, steps, verify) replacements
  if gloas : .glamsterdam ≤ fork then
    let state ← decodeRejected (BeaconState preset fork) "state" state
    let received ← received.mapM (decodeRejected ProposerPreferences "preferences")
    let parentRequests ← decodeRejected (ExecutionRequests preset fork) "requests" parentRequests
    let signed ← decodeRejected (SignedExecutionPayloadBid preset fork) "bid" data
    match BuilderApi.validateBid config checks store state gloas parentHash
        (preferencesByKey received) parentGasLimit parentRequests signed with
    | .ok () => return none
    | .error (.fault e) => toResult none (.error e)
    | .error e => return some (ValidateBidError.reason e)
  else rejectArgument none s!"no Gloas bids at {fork.name}"

/-- Whether a proposer key signed a Gloas request authentication. -/
def verifyBuilderRequestAuthSignatureOf
    (args : String × String × Option PyValue × Cryptography.Bls.BLSPubkey × ByteArray) :
    Result Bool := do
  let (name, fork, replacements, pubkey, data) := args
  let fork ← forkOf fork.toUTF8 .pq
  unless .glamsterdam ≤ fork do
    rejectArgument none s!"no builder request authentication at {fork.name}"
  rejectBlsRequests fork
  let config ← configWithValue name replacements
  let signed ← toResult "input rejected" (SszType.deserialize SignedBuilderRequestAuth data)
  toResult "root rejected" (verifyBuilderRequestAuthSignature config .bls signed pubkey)

/-- From Gloas to Heze: whether a proposer key signed a request authentication given in SSZ.

PQ fails with code 0. -/
@[export eth_consensus_verify_builder_request_auth_signature]
def verifyBuilderRequestAuthSignatureExport (args : PyValue) : Result PyValue :=
  pyExport verifyBuilderRequestAuthSignatureOf args

/-- The name of a failed check of a request to a builder. -/
def AuthFailure.reason : BuilderApi.AuthFailure → String
  | .badVersion => "bad_version"
  | .emptyData => "empty_data"
  | .dataMismatch => "data_mismatch"
  | .slotMismatch => "slot_mismatch"
  | .slotPassed => "slot_passed"
  | .notProposer => "not_proposer"
  | .badSignature => "bad_signature"

/-- From Gloas: the failed checks of a request for a bid, by name. -/
def builderRequestAuthFailuresOf
    (args : String × String × Option PyValue × ByteArray × UInt64 × Cryptography.Bls.BLSPubkey ×
      Option String × ByteArray) : Result (List String) := do
  let (name, fork, replacements, agreed, pathSlot, pubkey, header, data) := args
  let fork ← forkOf fork.toUTF8 .pq
  unless .glamsterdam ≤ fork do
    rejectArgument none s!"no builder request authentication at {fork.name}"
  rejectBlsRequests fork
  let config ← configWithValue name replacements
  let signed ← toResult "input rejected" (SszType.deserialize SignedBuilderRequestAuth data)
  let failures ← toResult "root rejected"
    (BuilderApi.authFailures config .bls agreed pathSlot pubkey header signed)
  return failures.map AuthFailure.reason

/-- From Gloas to Heze: the failed checks of a request for a bid, by name, in order.

The arguments are the name of the preset and of the configuration, the fork and replacements.

Then come the agreed data, the slot of the path, the key of the path and the version header.

Then come the SSZ bytes of the signed authentication. -/
@[export eth_consensus_builder_request_auth_failures]
def builderRequestAuthFailuresExport (args : PyValue) : Result PyValue :=
  pyExport builderRequestAuthFailuresOf args

/-- From Gloas: the failed checks of a request that submits preferences, by name. -/
def builderPreferencesFailuresOf
    (args : String × String × Option PyValue × ByteArray × UInt64 × Option ByteArray ×
      Cryptography.Bls.BLSPubkey × Option String × ByteArray) : Result (List String) := do
  let (name, fork, replacements, agreed, currentSlot, state, pubkey, header, data) := args
  let preset ← presetOf name
  let fork ← forkOf fork.toUTF8 .pq
  rejectBlsRequests fork
  if gloas : .glamsterdam ≤ fork then
    let config ← configWithValue name replacements
    let state ← state.mapM fun bytes =>
      toResult "state rejected" (SszType.deserialize (BeaconState preset fork) bytes)
    -- Without a state, the builder skips the check of the proposer.
    let proposerOf slot := state.bind (BuilderApi.lookaheadProposerKey · gloas slot)
    let request ← toResult "input rejected" (SszType.deserialize BuilderPreferencesRequest data)
    let failures ← toResult "root rejected" (BuilderApi.preferencesFailures config .bls agreed
      currentSlot proposerOf pubkey header request)
    return failures.map AuthFailure.reason
  else rejectArgument none s!"no builder request authentication at {fork.name}"

/-- From Gloas to Heze: the failed checks of a request that submits preferences, in order.

The arguments are the preset and configuration name, the fork, replacements and the agreed data.

Then come the builder's current slot and state, the key of the path, the header and the request. -/
@[export eth_consensus_builder_preferences_failures]
def builderPreferencesFailuresExport (args : PyValue) : Result PyValue :=
  pyExport builderPreferencesFailuresOf args

/-- A URL with no default data reaches Python with its code, and its message names the error. -/
instance : ExportError BuilderApi.AuthDataError where
  code := BuilderApi.AuthDataError.code
  message := reprStr

/-- From Gloas: the default data of a request to a builder, from the builder's URL. -/
@[export eth_consensus_default_auth_data]
def defaultAuthDataExport (args : PyValue) : Result PyValue :=
  pyExport (fun url => toResult none (BuilderApi.defaultAuthData url) :
    String → Result ByteArray) args

/-- The value of a builder's bid from its two payments and the proposer's execution payment cap. -/
@[export eth_consensus_builder_bid_value]
def builderBidValueExport (args : PyValue) : Result PyValue :=
  pyExport (fun (value, payment, cap) =>
    .ok (builderBidValue value payment ⟨cap⟩) : Gwei × Gwei × Gwei → Result Nat) args

/-- Whether the Builder API sends a container with its version, at a fork.

From Bellatrix to Fulu, the response to a request for a [header] carries a signed builder bid.

The response to a [blinded block] carries the payload alone before Deneb.

From Deneb to Fulu, it carries the payload with its blobs bundle.

At Gloas, the response to a request for a [bid] carries a signed bid of the execution payload.

[header]: https://github.com/ethereum/builder-specs/blob/4dc458ecd9febd1ec5b8e2f45a325aac1d493a8e/apis/builder/header.yaml
[blinded block]: https://github.com/ethereum/builder-specs/blob/4dc458ecd9febd1ec5b8e2f45a325aac1d493a8e/apis/builder/blinded_blocks.yaml
[bid]: https://github.com/ethereum/builder-specs/blob/4dc458ecd9febd1ec5b8e2f45a325aac1d493a8e/apis/builder/execution_payload_bid.yaml
-/
def isVersionedBody (fork : Fork) : String → Bool
  | "SignedBuilderBid" => .bellatrix ≤ fork && fork < .glamsterdam
  | "ExecutionPayload" => .bellatrix ≤ fork && fork < .dencun
  | "ExecutionPayloadAndBlobsBundle" => .dencun ≤ fork && fork < .glamsterdam
  | "SignedExecutionPayloadBid" => .glamsterdam ≤ fork && fork < .hegota
  | _ => false

/-- The version of a versioned body of the Builder API, at a fork. -/
def versionedBodyOf (fork : Fork) (type : String) : Result ConsensusVersion := do
  let some version := BuilderApi.builderVersion? fork
    | rejectArgument none s!"no Builder API version at {fork.name}"
  unless isVersionedBody fork type do
    rejectArgument none s!"no versioned body {type} at {fork.name}"
  return version

/-- The JSON body of a response of the Builder API, for the value that the bytes encode. -/
def builderApiJsonOf (args : String × String × String × ByteArray) : Result PyValue := do
  let (name, fork, type, data) := args
  let preset ← presetOf name
  let fork ← forkOf fork.toUTF8 .pq
  let version ← versionedBodyOf fork type
  let some container := containerOf preset fork type
    | rejectArgument none s!"no container {type} at {fork.name}"
  let value ← toResult "input rejected" (SszType.deserialize container.type data)
  let data ← toResult "value rejected" (BeaconApi.toApiJson value)
  return PyValue.ofJson (BeaconApi.ApiEnvelope.toJson { version := some version, data })

/-- The JSON body of a response of the Builder API: the version of the fork and the data.

The arguments are the name of the preset, the fork, the container and its SSZ bytes.

An unknown preset or fork, or a container that the API does not version at the fork, has code 0.

Bytes that do not decode keep the code of their SSZ error. -/
@[export eth_consensus_builder_api_json]
def builderApiJsonExport (args : PyValue) : Result PyValue := pyExport builderApiJsonOf args

/-- A JSON body that is not a value in the envelope of a version reaches Python with a code.

A fault of the data keeps the code of its SSZ error, and a fault of the envelope has code 0. -/
instance : ExportError BeaconApi.EnvelopeError where
  code
    | .data fault => fault.code
    | _ => 0
  message
    | .data fault => s!"document rejected: {reprStr fault}"
    | .notAnObject => "body rejected: not an object"
    | .missingData => "body rejected: no data"
    | .badField key => s!"body rejected: malformed {key}"
    | .wrongVersion expected found =>
      s!"body rejected: version {(found.map (·.name)).getD "absent"}, expected {expected.name}"

/-- The SSZ bytes of the value that a JSON body of the Builder API holds, at the fork's version. -/
def builderApiSszOf (args : String × String × String × PyValue) : Result ByteArray := do
  let (name, fork, type, document) := args
  let preset ← presetOf name
  let fork ← forkOf fork.toUTF8 .pq
  let version ← versionedBodyOf fork type
  let some container := containerOf preset fork type
    | rejectArgument none s!"no container {type} at {fork.name}"
  match BeaconApi.readVersioned container.type version document.toJson with
  | .ok value => toResult "value rejected" (SszType.serialize value)
  | .error fault => toResult none (.error fault)

/-- The SSZ bytes of the value that a JSON body of the Builder API holds.

The arguments are the name of the preset, the fork, the container and the body.

The body must name the version of the fork, and its data must hold the container.

Every other key is ignored, except the metadata keys of the Beacon API, which must hold their form.

An unknown preset or fork, or a container that the API does not version at the fork, has code 0.

So does a body that is not an object, lacks data, has a malformed key, or lacks the version.

Data that the container does not read keeps the code of its SSZ error. -/
@[export eth_consensus_builder_api_ssz]
def builderApiSszExport (args : PyValue) : Result PyValue := pyExport builderApiSszOf args

end EthLib.Consensus.Exports
