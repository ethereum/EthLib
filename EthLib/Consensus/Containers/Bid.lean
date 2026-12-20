module

public import EthLib.Consensus.Containers.Requests
public import EthLib.Cryptography.Kzg.Core
public import EthLib.Cryptography.Xmss.Types
public import EthLib.Serialization.Ssz.Typed.Since

/-!
# `Consensus.Containers.Bid`

From Gloas: the bid of a builder, and the envelope that reveals its execution payload.

A proposer puts the bid of one builder in its block, in place of a payload.

The bid commits to the hash of the payload, to its blobs and to its requests.

The builder later reveals the payload and its requests in a signed envelope.

[EIP-7732] adds these containers; on 2026-11-03 the EIP was in Last Call.

[EIP-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#new-containers
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Cryptography.Kzg Serialization.Ssz Cryptography.Xmss

/-- From Deneb: the commitments to the blobs of a block.

From Gloas the list is progressive, as EIP-7688 specifies, and it keeps its limit. -/
abbrev BlobKZGCommitments (preset : Preset) (fork : Fork) :=
  ForkList .glamsterdam fork KZGCommitment preset.MAX_BLOB_COMMITMENTS_PER_BLOCK.toNat
    (some preset.MAX_BLOB_COMMITMENTS_PER_BLOCK.toNat)

/-- The offer of a builder to give the payload of a slot for a value. -/
structure ExecutionPayloadBid (preset : Preset) (fork : Fork) where
  /-- The hash of the parent execution block. -/
  parentBlockHash : Hash32
  /-- The root of the parent beacon block. -/
  parentBlockRoot : Root
  /-- The hash of the execution block that the builder will reveal. -/
  blockHash : Hash32
  /-- The RANDAO mix that the execution block reads. -/
  prevRandao : Bytes32
  /-- The address that receives the priority fees. -/
  feeRecipient : ExecutionAddress
  /-- The gas limit of the execution block. -/
  gasLimit : UInt64
  /-- The builder. -/
  builderIndex : BuilderIndex
  /-- The slot of the bid. -/
  slot : Slot
  /-- The value that the builder pays the proposer on the beacon chain. -/
  value : Gwei
  /-- The value that the builder pays the proposer on the execution layer. -/
  executionPayment : Gwei
  /-- The commitments to the blobs of the payload. -/
  blobKzgCommitments : BlobKZGCommitments preset fork
  /-- The root of the requests of the payload. -/
  executionRequestsRoot : Root

namespace ExecutionPayloadBid

/-- The names of the fields of a bid, in their order. -/
def names : List String :=
  ["parent_block_hash", "parent_block_root", "block_hash", "prev_randao", "fee_recipient",
    "gas_limit", "builder_index", "slot", "value", "execution_payment", "blob_kzg_commitments",
    "execution_requests_root"]

/-- The layout of a bid: twelve fields. -/
def activeFields : List Bool :=
  List.replicate 12 true

instance {preset : Preset} {fork : Fork} : SszType (ExecutionPayloadBid preset fork) :=
  .progressiveContainer activeFields names
    (fun b => (b.parentBlockHash, b.parentBlockRoot, b.blockHash, b.prevRandao, b.feeRecipient,
      b.gasLimit, b.builderIndex, b.slot, b.value, b.executionPayment, b.blobKzgCommitments,
      b.executionRequestsRoot))
    (fun (parentBlockHash, parentBlockRoot, blockHash, prevRandao, feeRecipient, gasLimit,
        builderIndex, slot, value, executionPayment, blobKzgCommitments,
        executionRequestsRoot) =>
      { parentBlockHash
        parentBlockRoot
        blockHash
        prevRandao
        feeRecipient
        gasLimit
        builderIndex
        slot
        value
        executionPayment
        blobKzgCommitments
        executionRequestsRoot })

end ExecutionPayloadBid

/-- A bid with the signature of its builder. -/
structure SignedExecutionPayloadBid (preset : Preset) (fork : Fork) where
  /-- The bid. -/
  message : ExecutionPayloadBid preset fork
  /-- Before PQ: the BLS signature of the bid by the builder. -/
  signature : Until .pq fork BLSSignature
  /-- From PQ: the leanXMSS signature of the bid by the builder. -/
  xmssSignature : Since .pq fork XMSSSignature

instance {preset : Preset} {fork : Fork} : SszType (SignedExecutionPayloadBid preset fork) :=
  .container ["message", "signature"] (fun s => (s.message, s.signature, s.xmssSignature))
    (fun (message, signature, xmssSignature) => { message, signature, xmssSignature })

/-- The payload of a beacon block, with its requests, as its builder reveals them. -/
structure ExecutionPayloadEnvelope (preset : Preset) (fork : Fork) where
  /-- The payload. -/
  payload : ExecutionPayload preset fork
  /-- The requests of the payload. -/
  executionRequests : ExecutionRequests preset fork
  /-- The builder. -/
  builderIndex : BuilderIndex
  /-- The root of the beacon block whose bid the payload fulfils. -/
  beaconBlockRoot : Root
  /-- The root of the parent of that beacon block. -/
  parentBeaconBlockRoot : Root

namespace ExecutionPayloadEnvelope

/-- The names of the fields of an envelope, in their order. -/
def names : List String :=
  ["payload", "execution_requests", "builder_index", "beacon_block_root",
    "parent_beacon_block_root"]

/-- The layout of an envelope, its five fields in their order. -/
def activeFields : List Bool := [true, true, true, true, true]

instance {preset : Preset} {fork : Fork} : SszType (ExecutionPayloadEnvelope preset fork) :=
  .progressiveContainer activeFields names
    (fun e => (e.payload, e.executionRequests, e.builderIndex, e.beaconBlockRoot,
      e.parentBeaconBlockRoot))
    (fun (payload, executionRequests, builderIndex, beaconBlockRoot, parentBeaconBlockRoot) =>
      { payload, executionRequests, builderIndex, beaconBlockRoot, parentBeaconBlockRoot })

end ExecutionPayloadEnvelope

/-- An envelope with the signature of its builder. -/
structure SignedExecutionPayloadEnvelope (preset : Preset) (fork : Fork) where
  /-- The envelope. -/
  message : ExecutionPayloadEnvelope preset fork
  /-- Before PQ: the BLS signature of the envelope by the builder. -/
  signature : Until .pq fork BLSSignature
  /-- From PQ: the leanXMSS signature of the envelope by the builder. -/
  xmssSignature : Since .pq fork XMSSSignature

instance {preset : Preset} {fork : Fork} :
    SszType (SignedExecutionPayloadEnvelope preset fork) :=
  .container ["message", "signature"] (fun s => (s.message, s.signature, s.xmssSignature))
    (fun (message, signature, xmssSignature) => { message, signature, xmssSignature })

end EthLib.Consensus
