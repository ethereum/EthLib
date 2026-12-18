module

public import EthLib.Consensus.ReqResp.ResponseBounds

/-!
# `Consensus.ReqResp.Chunk`

One response chunk of a request and response protocol, decoded at the bounds of its own fork.

From Altair, some protocols put a fork digest in the context bytes of a successful chunk.

The digest names the fork of the payload, and so its type.

A protocol that a fork removes has no type at that fork, so a digest from then on names none.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Networking.ReqResp

/-- Whether a protocol version sends a fork digest as the context bytes of a successful chunk. -/
def ProtocolId.sendsDigest (id : ProtocolId) : Bool :=
  match id.protocol with
  -- Status, goodbye, ping and metadata have one type at each fork, or one per version.
  | .status | .goodbye | .ping | .metadata => false
  -- Version 2, which Altair adds, sends a digest, and version 1 sends none.
  | .beaconBlocksByRange | .beaconBlocksByRoot => id.version ≠ 1
  -- Each protocol added from Altair on sends a digest.
  | .beaconBlocksByHead | .lightClientBootstrap | .lightClientUpdatesByRange
  | .lightClientFinalityUpdate | .lightClientOptimisticUpdate
  | .blobSidecarsByRange | .blobSidecarsByRoot
  | .dataColumnSidecarsByRange | .dataColumnSidecarsByRoot
  | .executionPayloadEnvelopesByRange | .executionPayloadEnvelopesByRoot => true

/-- The number of context bytes in a successful chunk of a protocol version: 4 or 0. -/
def ProtocolId.contextBytes (id : ProtocolId) : Nat :=
  if id.sendsDigest then 4 else 0

/-- The first fork whose digest a successful chunk of a protocol may carry.

The payload of the protocol has a type from that fork on, and none before it. -/
def ReqRespProtocol.firstChunkFork : ReqRespProtocol → Fork
  -- The three block protocols serve the blocks of every fork, from Phase 0.
  | .beaconBlocksByRange | .beaconBlocksByRoot | .beaconBlocksByHead => .phase0
  -- These protocols send no digest, so their chunks keep the fork of the exchange.
  | .status | .goodbye | .ping | .metadata => .phase0
  -- The light client messages have no type at Phase 0.
  | .lightClientBootstrap | .lightClientUpdatesByRange | .lightClientFinalityUpdate
  | .lightClientOptimisticUpdate => .altair
  -- Each other protocol has types from the fork that adds it.
  | .blobSidecarsByRange | .blobSidecarsByRoot => .dencun
  | .dataColumnSidecarsByRange | .dataColumnSidecarsByRoot => .fusaka
  | .executionPayloadEnvelopesByRange | .executionPayloadEnvelopesByRoot => .glamsterdam

/-- Whether a successful chunk of a protocol may carry the digest of a fork.

The fork is at or after the first one of the protocol, and before the fork that removes it. -/
def ReqRespProtocol.typedAt (protocol : ReqRespProtocol) (chunkFork : Fork) : Bool :=
  decide (protocol.firstChunkFork ≤ chunkFork) && protocol.removedAt?.all (decide <| chunkFork < ·)

/-- Why a response chunk does not decode. -/
inductive ResponseChunkError where
  /-- The exchange lacks the protocol, or the digest names no scheduled fork with a type. -/
  | bounds (error : BoundsError)
  /-- The bytes are not a chunk with a payload within the bounds of its fork. -/
  | chunk (error : ReqRespError)
  deriving Repr, DecidableEq

/-- The fork that the digest in these context bytes names, or else the fork of the exchange.

It fails when no epoch, or only the far future epoch, has the digest. -/
def contextFork (config : Config) (genesisValidatorsRoot : Root) (fork : Fork) (id : ProtocolId)
    (context : ByteArray) : Except ResponseChunkError Fork :=
  match context.data.toList with
  -- The digest is the four context bytes of a protocol that sends one.
  | d0 :: d1 :: d2 :: d3 :: _ =>
    if id.sendsDigest then
      -- The fork of the first epoch with the digest, below the far future epoch.
      (forkOfScheduledDigest config genesisValidatorsRoot #v[d0, d1, d2, d3]).mapError .bounds
    else pure fork
  -- Context bytes too short to hold a digest keep the fork of the exchange.
  --
  -- The chunk decoder then rejects a success of a protocol that sends a digest.
  | _ => pure fork

/-- The fork of a chunk, from its bytes and the fork of the exchange.

A successful chunk of a protocol that sends a digest has the fork of the first epoch with it.

It fails when no epoch, or only the far future epoch, has the digest.

Any other chunk has the fork of the exchange. -/
def responseChunkFork (config : Config) (genesisValidatorsRoot : Root) (fork : Fork)
    (id : ProtocolId) (bs : ByteArray) : Except ResponseChunkError Fork :=
  match bs.data.toList with
  -- The code is one byte, and the context bytes of the protocol follow it on a success.
  | b :: rest =>
    if ResponseCode.ofByte b = .success then
      contextFork config genesisValidatorsRoot fork id ⟨(rest.take id.contextBytes).toArray⟩
    -- An error chunk sends no context bytes.
    else pure fork
  | [] => pure fork

/-- The bounds of the payload of a successful chunk at its fork.

That fork must be at or after the first fork of the protocol.

It must also be before any fork that removes the protocol. -/
def forkChunkBounds (preset : Preset) (config : Config) (id : ProtocolId) (chunkFork : Fork) :
    Except ResponseChunkError LengthBounds := do
  -- A digest of a fork before the first one of the protocol names no type.
  --
  -- Nor does a digest of the fork that removes the protocol, or of a later fork.
  unless id.protocol.typedAt chunkFork do
    throw (.bounds (.notAtFork id.toString chunkFork))
  -- Each version that a fork defines has a response type, so this case does not occur.
  let some bounds := responseBounds preset config chunkFork id
    | throw (.bounds (.notAtFork id.toString chunkFork))
  return bounds

/-- One response chunk of a protocol version, with the fork that selects the type of its payload.

The caller passes the fork of the exchange, and no bounds.

It does not deserialize the payload, so it does not check that the payload is of the digest's epoch.
-/
def decodeChunkAtFork (preset : Preset) (config : Config) (genesisValidatorsRoot : Root)
    (fork : Fork) (id : ProtocolId) (bs : ByteArray) :
    Except ResponseChunkError (Fork × ResponseChunk) := do
  -- The fork of the exchange defines the protocol version.
  unless (protocolIds fork).contains id do throw (.bounds (.notAtFork id.toString fork))
  let chunkFork ← responseChunkFork config genesisValidatorsRoot fork id bs
  -- The bounds of the type of that fork.
  let bounds ← forkChunkBounds preset config id chunkFork
  -- The code, the context bytes of the protocol, then a payload within the bounds of the fork.
  let chunk ← (decodeResponseChunk config.MAX_PAYLOAD_SIZE id.contextBytes bounds.minLength
    bounds.maxLength bs).mapError .chunk
  return (chunkFork, chunk)

end EthLib.Consensus
