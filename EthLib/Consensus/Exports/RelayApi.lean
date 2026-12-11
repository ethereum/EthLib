module

public import EthLib.Consensus.Exports.Ssz
public import EthLib.Consensus.RelayApi
public import EthLib.Cryptography.Exports.Bls

/-!
# `Exports.RelayApi`

C-ABI exports for the Relay API: the bid that a relay serves from a block submission.

At Fulu they also give the list of validators that a relay serves to builders.

An unknown preset or fork, or a malformed key, has code 0.

So does a fork outside Bellatrix to Fulu for the bid, and a fork other than Fulu for the list.

The check of the value of a bid exists from Deneb to Fulu.

The data API exports read and write the JSON of delivered payloads and received bids.

They also say whether a filter keeps an entry, and sort delivered payloads by value.

One more answers a request for the registration of a key.

An unknown order has code 0.

A submission, a state, a registration or a document that does not decode keeps its SSZ code.
-/

public section

namespace EthLib.Consensus.Exports

open Base Serialization.Ssz
open EthLib.Exports (Result PyValue pyExport rejectArgument toResult)

/-- The SSZ bytes of the bid that a relay serves from a submission, under a key. -/
def relaySubmissionBidOf (args : String × String × ByteArray × Cryptography.Bls.BLSPubkey) :
    Result ByteArray := do
  let (name, fork, data, pubkey) := args
  let preset ← presetOf name
  let fork ← forkOf fork.toUTF8 .pq
  if range : HasBuilderApi fork then
    let request ← toResult "input rejected"
      (SszType.deserialize (SubmitBlockRequest preset fork) data)
    let bid ← toResult "header rejected" (request.bid range pubkey)
    toResult "value rejected" (SszType.serialize bid)
  else rejectArgument none s!"no Relay API submissions at {fork.name}"

/-- The SSZ bytes of the bid that a relay serves from a submission, under a key.

The arguments are the name of the preset, the fork, the SSZ bytes of the submission and the key. -/
@[export eth_consensus_relay_submission_bid]
def relaySubmissionBidExport (args : PyValue) : Result PyValue := pyExport relaySubmissionBidOf args

/-- From Deneb to Fulu: whether the value of a bid is the payment of its builder. -/
def relayVerifyBidValueOf (args : String × String × ByteArray × ExecutionAddress × U256 × U256) :
    Result Bool := do
  let (name, fork, data, feeRecipient, bidValue, balanceDifference) := args
  let preset ← presetOf name
  let fork ← forkOf fork.toUTF8 .pq
  if deneb : .dencun ≤ fork ∧ fork < .glamsterdam then
    let payload ← toResult "input rejected"
      (SszType.deserialize (ExecutionPayload preset fork) data)
    return RelayApi.verifyBidValue payload deneb.1 feeRecipient bidValue balanceDifference
  else rejectArgument none s!"no Relay API bid value check at {fork.name}"

/-- From Deneb to Fulu: whether the value of a bid is the payment of its builder.

The arguments are the preset, the fork, the SSZ bytes of the payload and the fee recipient.

Then come the value of the bid and the change of the recipient's balance, both in Wei. -/
@[export eth_consensus_relay_verify_bid_value]
def relayVerifyBidValueExport (args : PyValue) : Result PyValue :=
  pyExport relayVerifyBidValueOf args

/-- At Fulu only: the list of validators that a relay serves, as a `list` of `dict`. -/
def relayValidatorsOf (args : String × String × ByteArray × List ByteArray) :
    Result PyValue := do
  let (name, fork, state, kept) := args
  let preset ← presetOf name
  let fork ← forkOf fork.toUTF8 .pq
  if fulu : .fusaka ≤ fork ∧ fork < .glamsterdam then
    let state ← toResult "state rejected" (SszType.deserialize (BeaconState preset fork) state)
    let entries ← kept.mapM fun bytes =>
      toResult "registry rejected" (SszType.deserialize SignedValidatorRegistrationV1 bytes)
    let response := RelayApi.validatorsResponse state fulu.1 ⟨entries⟩
    let documents ← response.mapM fun entry =>
      toResult "value rejected" (BeaconApi.toApiJson entry)
    return PyValue.ofJson (Lean.Json.arr documents.toArray)
  else rejectArgument none s!"no Relay API list of validators at {fork.name}"

/-- At Fulu only: the list of validators that a relay serves, as a `list` of `dict`.

The arguments are the name of the preset, the fork, the state and the signed registrations kept.

When two registrations share a key, the first one counts.

The list covers the current and next epoch of the state, by its lookahead of proposers.

So the state must first be advanced to the current slot of the relay. -/
@[export eth_consensus_relay_validators]
def relayValidatorsExport (args : PyValue) : Result PyValue := pyExport relayValidatorsOf args

/-! ## The data API -/

/-- A delivered payload, read from its JSON and written back. -/
def relayDeliveredPayloadOf (document : PyValue) : Result PyValue := do
  let entry ← toResult "document rejected"
    (BeaconApi.ofApiJson RelayApi.BidTraceV2 document.toJson)
  return PyValue.ofJson (← toResult "value rejected" (BeaconApi.toApiJson entry))

/-- A delivered payload, read from its JSON and written back as a `dict`.

The argument is the JSON object, as a `dict`. -/
@[export eth_consensus_relay_delivered_payload]
def relayDeliveredPayloadExport (args : PyValue) : Result PyValue :=
  pyExport relayDeliveredPayloadOf args

/-- A received bid, read from its JSON and written back. -/
def relayReceivedBidOf (document : PyValue) : Result PyValue := do
  let entry ← toResult "document rejected" (RelayApi.BidTraceV2WithTimestamp.ofJson document.toJson)
  return PyValue.ofJson (← toResult "value rejected" entry.toJson)

/-- A received bid, read from its JSON and written back as a `dict`.

The argument is the JSON object, as a `dict`. -/
@[export eth_consensus_relay_received_bid]
def relayReceivedBidExport (args : PyValue) : Result PyValue := pyExport relayReceivedBidOf args

/-- Whether the filters of a query of delivered payloads keep the payload of a JSON object. -/
def relayDeliveredKeepsOf (args : PyValue × Option Slot × Option Hash32 × Option UInt64 ×
    Option Cryptography.Bls.BLSPubkey × Option Cryptography.Bls.BLSPubkey) : Result Bool := do
  let (document, slot, blockHash, blockNumber, proposerPubkey, builderPubkey) := args
  let entry ← toResult "document rejected"
    (BeaconApi.ofApiJson RelayApi.BidTraceV2 document.toJson)
  return RelayApi.DeliveredFilter.keeps
    { slot, blockHash, blockNumber, proposerPubkey, builderPubkey } entry

/-- Whether the filters of a query of delivered payloads keep the payload of a JSON object.

The arguments are the object, then the slot, the block hash and the block number.

The keys of the proposer and of the builder follow; each filter is `None` when absent. -/
@[export eth_consensus_relay_delivered_keeps]
def relayDeliveredKeepsExport (args : PyValue) : Result PyValue :=
  pyExport relayDeliveredKeepsOf args

/-- Whether the filters of a query of received bids keep the bid of a JSON object. -/
def relayReceivedKeepsOf (args : PyValue × Option Slot × Option Hash32 × Option UInt64 ×
    Option Cryptography.Bls.BLSPubkey) : Result Bool := do
  let (document, slot, blockHash, blockNumber, builderPubkey) := args
  let entry ← toResult "document rejected"
    (RelayApi.BidTraceV2WithTimestamp.ofJson document.toJson)
  return RelayApi.ReceivedFilter.keeps { slot, blockHash, blockNumber, builderPubkey } entry

/-- Whether the filters of a query of received bids keep the bid of a JSON object.

The arguments are the object, then the slot, the block hash, the block number and the builder key.

Each filter is `None` when absent. -/
@[export eth_consensus_relay_received_keeps]
def relayReceivedKeepsExport (args : PyValue) : Result PyValue := pyExport relayReceivedKeepsOf args

/-- Delivered payloads, read from their JSON, sorted by value in an order and written back. -/
def relaySortDeliveredOf (args : String × List PyValue) : Result PyValue := do
  let (name, documents) := args
  let some order := RelayApi.OrderBy.ofName? name | rejectArgument none s!"unknown order {name}"
  let entries ← documents.mapM fun document =>
    toResult "document rejected" (BeaconApi.ofApiJson RelayApi.BidTraceV2 document.toJson)
  let written ← (RelayApi.sortBy order entries).mapM fun entry =>
    toResult "value rejected" (BeaconApi.toApiJson entry)
  return PyValue.ofJson (Lean.Json.arr written.toArray)

/-- Delivered payloads sorted by value in the given order, as a `list` of `dict`.

The arguments are the order, `value` or `-value`, and the JSON objects of the payloads. -/
@[export eth_consensus_relay_sort_delivered]
def relaySortDeliveredExport (args : PyValue) : Result PyValue := pyExport relaySortDeliveredOf args

/-- The answer of a relay to a request for the registration of a key, with its status and body.

The relay keeps the given registrations in turn, a later one for a key replacing an earlier one.

None when the relay holds no registration for the key, since the source gives no answer then. -/
def relayValidatorRegistrationOf (args : List ByteArray × Option String) :
    Result (Option (Nat × PyValue)) := do
  let (kept, pubkey) := args
  let signed ← kept.mapM fun bytes =>
    toResult "registration rejected" (SszType.deserialize SignedValidatorRegistrationV1 bytes)
  let registry := signed.foldl BuilderApi.Registry.insert {}
  match RelayApi.getValidatorRegistration registry pubkey with
  | .found entry =>
    return some (200, PyValue.ofJson (← toResult "value rejected" (BeaconApi.toApiJson entry)))
  | .badRequest error => return some (400, PyValue.ofJson error.toJson)
  | .notHeld => return none

/-- The answer of a relay to a request for the registration of a key, with its status and body.

The arguments are the SSZ registrations that the relay kept, in turn, and the key as text.

None when the relay holds no registration for the key. -/
@[export eth_consensus_relay_validator_registration]
def relayValidatorRegistrationExport (args : PyValue) : Result PyValue :=
  pyExport relayValidatorRegistrationOf args

end EthLib.Consensus.Exports
