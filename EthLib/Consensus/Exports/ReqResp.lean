module

public import EthLib.Base.Exports
public import EthLib.Consensus.Exports.Parameters
public import EthLib.Consensus.Exports.Ssz
public import EthLib.Consensus.ReqResp.Chunk
public import EthLib.Consensus.ReqResp.Concurrency
public import EthLib.Consensus.ReqResp.Messages
public import EthLib.Consensus.ReqResp.ResponseBounds
public import EthLib.Consensus.ReqResp.Stream
public import EthLib.Consensus.ReqResp.Validity
public import EthLib.Networking.Exports.ReqResp

/-!
# `Exports.ReqResp`

C-ABI exports of the request and response protocols of the consensus layer.

The protocol IDs, the parsed ID, the messages and the bounds take and return typed values.

A message comes back as the pair of its root and its bytes encoded again.

An unknown name, a fork with no rules yet, or an ID that names no protocol has code 0.

A protocol that the fork does not define, or one without a request, has the code of its error.

A preset and a configuration are named together, by `mainnet`, `minimal`, `sepolia` or `hoodi`.

A response check takes the request as SSZ bytes, and each item as the tuple of what the check reads.
-/

public section

namespace EthLib.Consensus.Exports

open Lean Base Serialization.Ssz
open EthLib.Exports (ExportError Result PyValue UnreadArgument pyExport forkUpTo rejectArgument
  toResult)

/-- The protocol IDs of a fork. -/
def reqRespProtocolIdsOf (fork : String) : Result (List String) := do
  let fork ← forkUpTo .glamsterdam fork.toUTF8
  return (protocolIds fork).map ProtocolId.toString

/-- The protocol IDs of a fork, as a list of strings.

The argument is the name of the fork. -/
@[export eth_consensus_reqresp_protocol_ids]
def reqRespProtocolIdsExport (args : PyValue) : Result PyValue :=
  pyExport reqRespProtocolIdsOf args

/-- The protocol that an ID names, or code 0 when it names none. -/
def parseProtocolId (text : String) : Result ProtocolId := do
  let some id := ProtocolId.parse? text | rejectArgument none s!"{text} names no protocol"
  return id

/-- The protocol name and the version that an ID names. -/
def reqRespParseProtocolIdOf (text : String) : Result (String × Nat) := do
  let id ← parseProtocolId text
  return (id.protocol.name, id.version)

/-- The protocol name and the version that an ID names, as a pair.

The argument is the protocol ID. -/
@[export eth_consensus_reqresp_parse_protocol_id]
def reqRespParseProtocolIdExport (args : PyValue) : Result PyValue :=
  pyExport reqRespParseProtocolIdOf args

/-- Whether a requester may open one more stream for a protocol ID, given its open streams. -/
def reqRespMayOpenStreamOf (args : List String × String) : Result Bool := do
  let (openStreams, protocol) := args
  return mayOpenStream (← openStreams.mapM parseProtocolId) (← parseProtocolId protocol)

/-- Whether a requester may open one more stream for a protocol ID, given its open streams.

The arguments are the protocol IDs of the open streams, one per stream, and the protocol ID. -/
@[export eth_consensus_reqresp_may_open_stream]
def reqRespMayOpenStreamExport (args : PyValue) : Result PyValue :=
  pyExport reqRespMayOpenStreamOf args

/-- The request and response message of a name at a preset, a configuration and a fork.

A request of a protocol that the fork does not define has no message. -/
def reqRespMessageOf (preset : Preset) (config : Config) (fork : Fork) :
    String → Option Container
  | "Status" => some ⟨Status fork⟩
  | "Goodbye" | "Ping" => some ⟨UInt64⟩
  | "MetaData" => some ⟨MetaData config fork⟩
  | "BeaconBlocksByRangeRequest" => some ⟨BeaconBlocksByRangeRequest⟩
  | "BeaconBlocksByRootRequest" => some ⟨BeaconBlocksByRootRequest config fork⟩
  | "ErrorMessage" => some ⟨ErrorMessage⟩
  | "LightClientUpdatesByRangeRequest" =>
    if .altair ≤ fork then some ⟨LightClientUpdatesByRangeRequest⟩ else none
  | "BlobSidecarsByRangeRequest" =>
    if .dencun ≤ fork then some ⟨BlobSidecarsByRangeRequest⟩ else none
  | "BlobSidecarsByRootRequest" =>
    if .dencun ≤ fork then some ⟨BlobSidecarsByRootRequest config fork⟩ else none
  | "DataColumnSidecarsByRangeRequest" =>
    if .fusaka ≤ fork then some ⟨DataColumnSidecarsByRangeRequest preset⟩ else none
  | "DataColumnSidecarsByRootRequest" =>
    if .fusaka ≤ fork then some ⟨DataColumnSidecarsByRootRequest preset config⟩ else none
  | "BeaconBlocksByHeadRequest" =>
    if .fusaka ≤ fork then some ⟨BeaconBlocksByHeadRequest⟩ else none
  | "ExecutionPayloadEnvelopesByRangeRequest" =>
    if .glamsterdam ≤ fork then some ⟨ExecutionPayloadEnvelopesByRangeRequest⟩ else none
  | "ExecutionPayloadEnvelopesByRootRequest" =>
    if .glamsterdam ≤ fork then some ⟨ExecutionPayloadEnvelopesByRootRequest config⟩ else none
  | _ => none

/-- The root of the message that the bytes encode, and the bytes of that message. -/
def reqRespMessageOfBytes (args : String × String × String × ByteArray) :
    Result (Root × ByteArray) := do
  let (name, fork, type, data) := args
  let preset ← presetOf name
  let config ← configOf name
  let fork ← forkUpTo .glamsterdam fork.toUTF8
  let some message := reqRespMessageOf preset config fork type
    | rejectArgument none s!"no message {type} at {fork.name}"
  let value ← toResult "input rejected" (SszType.deserialize message.type data)
  let root ← toResult "root rejected" (SszType.hashTreeRoot value)
  let bytes ← toResult "value rejected" (SszType.serialize value)
  return (root, bytes)

/-- The root of the message that the bytes encode, and the bytes of that message, as a pair.

The arguments are the name of the preset and the configuration, the fork, the message and its bytes.
-/
@[export eth_consensus_reqresp_message]
def reqRespMessageExport (args : PyValue) : Result PyValue := pyExport reqRespMessageOfBytes args

/-- The fewest epochs back from the current one over which a node must serve blocks, at a fork. -/
def minEpochsForBlockRequestsOf (args : String × String) : Result Nat := do
  let (name, fork) := args
  let config ← configOf name
  let fork ← forkUpTo .glamsterdam fork.toUTF8
  -- The named configurations never fail, but a failure would reach Python with code 0.
  let epochs ← toResult none ((config.computeMinEpochsForBlockRequests fork).mapError fun e =>
    UnreadArgument.mk s!"configuration rejected: {reprStr e}")
  return epochs.toNat

/-- The fewest epochs back from the current one over which a node must serve blocks, at a fork.

The arguments are the name of the configuration and the name of the fork. -/
@[export eth_consensus_compute_min_epochs_for_block_requests]
def computeMinEpochsForBlockRequestsExport (args : PyValue) : Result PyValue :=
  pyExport minEpochsForBlockRequestsOf args

/-- A protocol ID that the fork defines, or the code of the error that says it does not. -/
def protocolAtFork (fork : Fork) (text : String) : Result ProtocolId := do
  let id ← parseProtocolId text
  unless (protocolIds fork).contains id do
    throw (BoundsError.notAtFork text fork).codeAndMessage
  return id

/-- The smallest and the largest length of a request payload. -/
def reqRespRequestBoundsOf (args : String × String × String) : Result (Nat × Nat) := do
  let (name, fork, protocol) := args
  let preset ← presetOf name
  let config ← configOf name
  let fork ← forkUpTo .glamsterdam fork.toUTF8
  let id ← protocolAtFork fork protocol
  let some bounds := requestBounds preset config fork id
    | throw (BoundsError.noRequest id.toString).codeAndMessage
  return (bounds.minLength.toNat, bounds.maxLength.toNat)

/-- The smallest and the largest length of a request payload, as a pair.

The arguments are the name of the preset and the configuration, the fork and the protocol ID. -/
@[export eth_consensus_reqresp_request_bounds]
def reqRespRequestBoundsExport (args : PyValue) : Result PyValue :=
  pyExport reqRespRequestBoundsOf args

/-- The smallest and the largest length of the payload of a successful response chunk.

The fork is the one that the context bytes of the chunk name, and it must define the protocol. -/
def reqRespResponseBoundsOf (args : String × String × String) : Result (Nat × Nat) := do
  let (name, chunkFork, protocol) := args
  let preset ← presetOf name
  let config ← configOf name
  let fork ← forkUpTo .glamsterdam chunkFork.toUTF8
  let id ← protocolAtFork fork protocol
  -- Every version that a fork defines has a response type, so this case is unreachable.
  let some bounds := responseBounds preset config fork id
    | throw (BoundsError.notAtFork id.toString fork).codeAndMessage
  return (bounds.minLength.toNat, bounds.maxLength.toNat)

/-- The smallest and the largest length of the payload of a successful response chunk, as a pair.

The arguments are the name of the preset and the configuration, the fork of the chunk and the ID.

That fork is the one that the context bytes of the chunk name, and it must define the protocol. -/
@[export eth_consensus_reqresp_response_bounds]
def reqRespResponseBoundsExport (args : PyValue) : Result PyValue :=
  pyExport reqRespResponseBoundsOf args

/-- The code and the message of an error of a chunk.

An error of bounds keeps its code, from 301, and an error of the chunk its own, below 301. -/
instance : ExportError ResponseChunkError where
  code
    | .bounds error => error.code
    | .chunk error => ExportError.code error
  message
    | .bounds error => toString error
    | .chunk error => ExportError.message error

/-- One response chunk at the bounds of its fork, with that fork, the code, context and payload. -/
def reqRespDecodeChunkOf (args : String × Option PyValue × Root × String × String × ByteArray) :
    Result (String × UInt8 × ByteArray × ByteArray) := do
  -- The name of the preset and the configuration, its replacements and the genesis validators root.
  --
  -- Then the fork of the exchange, the protocol ID and the chunk.
  let (name, replacements, genesisValidatorsRoot, fork, protocol, bs) := args
  let preset ← presetOf name
  let config ← configWithValue name replacements
  let fork ← forkUpTo .glamsterdam fork.toUTF8
  let id ← parseProtocolId protocol
  let (chunkFork, chunk) ←
    toResult none (decodeChunkAtFork preset config genesisValidatorsRoot fork id bs)
  return (chunkFork.name, chunk.code.toByte, chunk.context, chunk.payload)

/-- One response chunk at the bounds of its fork, with that fork, the code, context and payload.

The configuration of the name holds, with the replacements that a `dict` gives. -/
@[export eth_consensus_reqresp_decode_chunk]
def reqRespDecodeChunkExport (args : PyValue) : Result PyValue :=
  pyExport reqRespDecodeChunkOf args

/-- The successful chunks of a response stream, each with its fork, and why reading stopped. -/
def reqRespReadStreamOf
    (args : String × Option PyValue × Root × String × String × Nat × ByteArray) :
    Result (List (String × UInt8 × ByteArray × ByteArray) × PyValue) := do
  -- The name of the preset and the configuration, its replacements and the genesis validators root.
  --
  -- Then the fork of the exchange, the protocol ID, the most chunks requested and the stream.
  let (name, replacements, genesisValidatorsRoot, fork, protocol, maxChunks, bs) := args
  let preset ← presetOf name
  let config ← configWithValue name replacements
  let fork ← forkUpTo .glamsterdam fork.toUTF8
  let id ← parseProtocolId protocol
  let read ← toResult none
    (readResponseStreamAtFork preset config genesisValidatorsRoot fork id maxChunks bs)
  let chunks ← read.chunks.mapM fun chunk => do
    -- The reader found the fork of each chunk it returns, so this does not fail.
    let chunkFork ← toResult none (contextFork config genesisValidatorsRoot fork id chunk.context)
    return (chunkFork.name, chunk.code.toByte, chunk.context, chunk.payload)
  return (chunks, Networking.ReqResp.Exports.streamEndOf read.stop)

/-- The successful chunks of a response stream, each with its fork, and why reading stopped.

Each chunk is read at the bounds of the fork that its context bytes name.

The configuration of the name holds, with the replacements that a `dict` gives.

The reason is a name, the error of an invalid chunk, or an error code with its message.
-/
@[export eth_consensus_reqresp_read_stream]
def reqRespReadStreamExport (args : PyValue) : Result PyValue :=
  pyExport reqRespReadStreamOf args

/-- The code and the message of an error of a request at a fork.

An error of bounds keeps its code, from 301, an error of the payload its own, and an SSZ error 401.
-/
instance instExportErrorReqRespRequestError : ExportError RequestError where
  code := RequestError.code
  message
    | .bounds error => toString error
    | .payload error => ExportError.message error
    | .ssz error => s!"request rejected: {ExportError.message error}"

/-- The SSZ bytes of a request at a fork, or its error and the error chunk of the response. -/
def reqRespHandleRequestOf (args : String × String × String × ByteArray) :
    Result (Result ByteArray × Option (UInt8 × ByteArray × ByteArray)) := do
  let (name, fork, protocol, bs) := args
  let preset ← presetOf name
  let config ← configOf name
  let fork ← forkUpTo .glamsterdam fork.toUTF8
  let id ← parseProtocolId protocol
  match handleRequestAtFork preset config fork id bs with
  | .ok request =>
    -- The value of the request, encoded again, or no bytes for a protocol without request content.
    let bytes ← match request, requestDesc preset config fork id with
      | some value, some desc => toResult "value rejected" (serialize desc value)
      | _, _ => pure ByteArray.empty
    return (pure bytes, none)
  -- An invalid request is answered with the error chunk of code 1, InvalidRequest.
  | .error e =>
    return (toResult none (.error e : Except RequestError ByteArray),
      some (Networking.ReqResp.Exports.chunkTuple Networking.ReqResp.invalidRequestChunk))

/-- The SSZ bytes of a request at a fork, or its error and the error chunk of the response.

The arguments are the name of the preset and the configuration, the fork, the ID and the request.

The fork must define the protocol, and the payload must deserialize as its request type.

A protocol without request content takes no bytes, and gives empty bytes.
-/
@[export eth_consensus_reqresp_handle_request]
def reqRespHandleRequestExport (args : PyValue) : Result PyValue :=
  pyExport reqRespHandleRequestOf args

/-- Decode the SSZ bytes of a request, or fail with the code of its SSZ error. -/
def decodeRequest (α : Type) [SszType α] (data : ByteArray) : Result α :=
  toResult "request rejected" (SszType.deserialize α data)

/-- Decode each item of a response from its tuple, or fail with code 0. -/
def decodeItems {β : Type} (α : Type) [EthLib.Exports.FromPy α] (make : α → β)
    (items : List PyValue) : Result (List β) :=
  items.mapM fun item => do
    return make (← toResult none
      ((EthLib.Exports.FromPy.fromPy item).mapError UnreadArgument.mk))

/-- The root of the genesis validators, which the light client checks need, or code 0. -/
def lightClientRoot : Option Root → Result Root
  | some root => .ok root
  | none => rejectArgument none "the light client checks need the root of the genesis validators"

/-- Whether a response is valid for its request, under the protocol that an ID names.

The fork is the one in effect when the request is served, and it must define the protocol. -/
def reqRespResponseValidOf
    (args : String × Option PyValue × String × String × ByteArray × List PyValue × Option Root) :
    Result Bool := do
  let (name, replacements, fork, protocol, request, items, genesisValidatorsRoot) := args
  let preset ← presetOf name
  let config ← configWithValue name replacements
  let fork ← forkUpTo .glamsterdam fork.toUTF8
  let id ← protocolAtFork fork protocol
  let block := decodeItems (Slot × Root × Root) fun (slot, parentRoot, root) =>
    ResponseBlock.mk slot parentRoot root
  let sidecar := decodeItems (Slot × Root × UInt64) fun (slot, blockRoot, index) =>
    ResponseSidecar.mk slot blockRoot index
  let envelope := decodeItems (Slot × Root × Hash32 × Hash32)
    fun (slot, beaconBlockRoot, parentHash, blockHash) =>
      ResponseEnvelope.mk slot beaconBlockRoot parentHash blockHash
  match id.protocol with
  | .beaconBlocksByRange =>
    return isValidBlocksByRangeResponse config fork
      (← decodeRequest BeaconBlocksByRangeRequest request) (← block items)
  | .beaconBlocksByRoot =>
    return isValidBlocksByRootResponse
      (← decodeRequest (BeaconBlocksByRootRequest config fork) request) (← block items)
  | .beaconBlocksByHead =>
    return isValidBlocksByHeadResponse config
      (← decodeRequest BeaconBlocksByHeadRequest request) (← block items)
  | .lightClientUpdatesByRange =>
    let request ← decodeRequest LightClientUpdatesByRangeRequest request
    let updates ← decodeItems (Slot × ForkDigest)
      (fun (attestedSlot, digest) => ResponseUpdate.mk attestedSlot digest) items
    return isValidLightClientUpdatesByRangeResponse preset config
      (← lightClientRoot genesisValidatorsRoot) request updates
  | .lightClientBootstrap =>
    let request ← decodeRequest Root request
    let bootstraps ← decodeItems (Slot × Root × ForkDigest)
      (fun (slot, root, digest) => ResponseBootstrap.mk slot root digest) items
    return isValidLightClientBootstrapResponse preset config
      (← lightClientRoot genesisValidatorsRoot) request bootstraps
  | .blobSidecarsByRange =>
    return isValidBlobSidecarsByRangeResponse config fork
      (← decodeRequest BlobSidecarsByRangeRequest request) (← sidecar items)
  | .blobSidecarsByRoot =>
    return isValidBlobSidecarsByRootResponse
      (← decodeRequest (BlobSidecarsByRootRequest config fork) request) (← sidecar items)
  | .dataColumnSidecarsByRange =>
    return isValidDataColumnSidecarsByRangeResponse preset config
      (← decodeRequest (DataColumnSidecarsByRangeRequest preset) request) (← sidecar items)
  | .dataColumnSidecarsByRoot =>
    return isValidDataColumnSidecarsByRootResponse
      (← decodeRequest (DataColumnSidecarsByRootRequest preset config) request)
      (← sidecar items)
  | .executionPayloadEnvelopesByRange =>
    return isValidExecutionPayloadEnvelopesByRangeResponse config fork
      (← decodeRequest ExecutionPayloadEnvelopesByRangeRequest request) (← envelope items)
  | .executionPayloadEnvelopesByRoot =>
    return isValidExecutionPayloadEnvelopesByRootResponse
      (← decodeRequest (ExecutionPayloadEnvelopesByRootRequest config) request)
      (← envelope items)
  | _ => rejectArgument none s!"{id.toString} has no response check"

/-- Whether a response is valid for its request, as a Boolean.

The arguments are the name of the preset and the configuration, the replacements and the fork.

Then come the protocol ID, the request as SSZ bytes and the items of the response.

The configuration of the name holds, with the replacements that a `dict` gives.

Each item is the tuple of what the check reads, in the order of the fields of its form.

A block is its slot, parent root and root; a sidecar its slot, block root and index.

An envelope is its slot, block root, parent hash and block hash.

A light client update is the slot of its attested header and the fork digest of its chunk.

A light client bootstrap is the slot and root of its beacon header and the fork digest of its chunk.

The root of the genesis validators is read only for light clients, and must then be given.

A protocol without a check of its response, such as status, has code 0. -/
@[export eth_consensus_reqresp_response_valid]
def reqRespResponseValidExport (args : PyValue) : Result PyValue :=
  pyExport reqRespResponseValidOf args

end EthLib.Consensus.Exports
