module

public import EthLib.Consensus.ReqResp.Chunk
public import EthLib.Networking.ReqResp.Stream

/-!
# `Consensus.ReqResp.Stream`

The response stream of a request and response protocol, read at the bounds of each chunk's fork.

From Altair, the fork digest in the context bytes of a successful chunk names its fork.

So that fork sets the bounds that the reader checks before it reads the payload.

The source is the Altair networking specification, section Req-Resp interaction.

The reader does not check that a digest is the one of the epoch of its item's slot.

So a digest of a later scheduled fork is read at that fork's bounds, and the caller checks it.

A responder checks a request at the fork of the exchange: the protocol, the payload, then its type.

Any of those checks that fails makes the responder answer in error, with InvalidRequest.

The responder's steps are in the phase 0 networking specification, section Req/Resp interaction.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Networking.ReqResp Serialization.Ssz

/-- The bounds of the payload of a successful chunk with these context bytes.

They are the bounds of the type of the fork that the context bytes name. -/
def successBounds (preset : Preset) (config : Config) (genesisValidatorsRoot : Root) (fork : Fork)
    (id : ProtocolId) (context : ByteArray) : Except ResponseChunkError (UInt64 × UInt64) := do
  forkChunkBounds preset config id (← contextFork config genesisValidatorsRoot fork id context)

/-- The successful chunks of a response stream, each at its fork's bounds, and why reading stopped.

The caller passes the fork of the exchange, which must define the protocol version.

At most the requested number of chunks are read, an error chunk included. -/
def readResponseStreamAtFork (preset : Preset) (config : Config) (genesisValidatorsRoot : Root)
    (fork : Fork) (id : ProtocolId) (maxChunks : Nat) (bs : ByteArray) :
    Except ResponseChunkError (StreamRead ResponseChunkError) := do
  -- The fork of the exchange defines the protocol version.
  unless (protocolIds fork).contains id do throw (.bounds (.notAtFork id.toString fork))
  -- The context bytes of each success select the bounds of its payload.
  return readResponseStream .chunk config.MAX_PAYLOAD_SIZE id.contextBytes
    (successBounds preset config genesisValidatorsRoot fork id) maxChunks bs

/-- Why a responder answers a request in error, at the fork of the exchange. -/
inductive RequestError where
  /-- The fork does not define the protocol version. -/
  | bounds (error : BoundsError)
  /-- The bytes are not one payload within the bounds of the request type. -/
  | payload (error : ReqRespError)
  /-- The SSZ bytes of the payload are not a value of the request type. -/
  | ssz (error : Err)
  deriving Repr

/-- The stable code of an error, or the code of the error of bounds or of the payload it wraps.

An error of bounds keeps its code, from 301, and an error of the payload its own, below 301.

An SSZ error has code 401, which no other error of the request takes. -/
def RequestError.code : RequestError → UInt32
  | .bounds error => error.code
  | .payload error => error.code
  | .ssz _ => 401

/-- The request that a responder reads from its bytes, at the fork of the exchange.

It is the value of the request type, or none for a protocol without request content.

An error means that the responder answers in error, with InvalidRequest. -/
def handleRequestAtFork (preset : Preset) (config : Config) (fork : Fork) (id : ProtocolId)
    (bs : ByteArray) : Except RequestError (Option Value) := do
  -- The fork of the exchange must define the protocol version.
  unless (protocolIds fork).contains id do throw (.bounds (.notAtFork id.toString fork))
  -- The responder, steps 1 and 2: the header, exactly the declared length, then the end.
  match handleRequest config.MAX_PAYLOAD_SIZE (requestBounds preset config fork id) bs with
  | .respondInError error => throw (.payload error)
  | .payload ssz =>
    -- Step 3: the SSZ bytes deserialize as the request type, if the protocol has one.
    match requestDesc preset config fork id with
    | none => return none
    | some desc => return some (← (deserialize desc ssz).mapError .ssz)

end EthLib.Consensus
