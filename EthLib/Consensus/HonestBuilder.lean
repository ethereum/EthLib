module

public import EthLib.Consensus.Transition.Payload

/-!
# `Consensus.HonestBuilder`

From Gloas: the bid and the envelope of an honest builder, and the signatures on them.

From PQ a builder signs with leanXMSS, at a leaf that it chooses.

An honest builder never signs two messages at one leaf.

The payload comes from the execution layer, and the choices of the builder read the fork choice.

So both are inputs here, and the gossip of the bid and of the envelope is in other modules.

[EIP-7732] describes the honest builder.

[EIP-7732]: https://eips.ethereum.org/EIPS/eip-7732#honest-validator-and-builder-changes
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Serialization.Ssz Cryptography.Xmss

variable {preset : Preset} {fork : Base.Fork}

/-- From Gloas: the bid of a builder for a payload that it built on a state.

The slot, the fee recipient, the builder and the value are given.

It fails when the root of the header or of the requests fails. -/
def getExecutionPayloadBid (state : BeaconState preset fork)
    (payload : ExecutionPayload preset fork) (requests : ExecutionRequests preset fork)
    (blobKzgCommitments : BlobKZGCommitments preset fork) (slot : Slot)
    (feeRecipient : ExecutionAddress) (builderIndex : BuilderIndex) (value : Gwei) :
    Except Err (ExecutionPayloadBid preset fork) := do
  -- The parent root is the root of the latest block header of the state.
  let parentBlockRoot ← SszType.hashTreeRoot state.latestBlockHeader
  -- The root of the requests of the payload.
  let executionRequestsRoot ← SszType.hashTreeRoot requests
  return {
    -- It builds on the parent hash of the payload.
    parentBlockHash := payload.parentHash
    parentBlockRoot := parentBlockRoot
    -- It commits to the block hash, the RANDAO mix and the gas limit of the payload.
    blockHash := payload.blockHash
    prevRandao := payload.prevRandao
    feeRecipient := feeRecipient
    gasLimit := payload.gasLimit
    builderIndex := builderIndex
    slot := slot
    value := value
    -- It asks for no payment on the execution layer.
    executionPayment := 0
    -- It commits to the commitments of the blobs of the payload, and to the root of its requests.
    blobKzgCommitments := blobKzgCommitments
    executionRequestsRoot := executionRequestsRoot }

/-- From Gloas: the signed bid of a proposer that builds its own payload.

It fails when the bid fails. -/
def getSelfBuiltExecutionPayloadBid (state : BeaconState preset fork)
    (payload : ExecutionPayload preset fork) (requests : ExecutionRequests preset fork)
    (blobKzgCommitments : BlobKZGCommitments preset fork) (feeRecipient : ExecutionAddress) :
    Except Err (SignedExecutionPayloadBid preset fork) := do
  -- The bid is for the slot of the state.
  --
  -- Its builder index is `BUILDER_INDEX_SELF_BUILD` and its value 0, as EIP-7732 specifies.
  let bid ← getExecutionPayloadBid state payload requests blobKzgCommitments state.slot
    feeRecipient BUILDER_INDEX_SELF_BUILD 0
  -- Its signature is empty: before PQ the point at infinity, as EIP-7732 specifies.
  --
  -- From PQ the leanXMSS signature of zero bytes only.
  return ⟨bid, fun _ => Signatures.G2_POINT_AT_INFINITY, fun _ => Vector.replicate _ 0⟩

/-- From Gloas: the envelope that reveals a payload and its requests, after the block of its bid.

It fails when the root of the block fails. -/
def getExecutionPayloadEnvelope (block : BeaconBlock preset fork) (gloas : .glamsterdam ≤ fork)
    (payload : ExecutionPayload preset fork) (requests : ExecutionRequests preset fork) :
    Except Err (ExecutionPayloadEnvelope preset fork) := do
  let beaconBlockRoot ← SszType.hashTreeRoot block
  return {
    payload := payload
    executionRequests := requests
    -- It names the builder of the bid of the block.
    builderIndex := (block.body.signedExecutionPayloadBid gloas).message.builderIndex
    -- It names the root of the block, and the parent root of the block.
    beaconBlockRoot := beaconBlockRoot
    parentBeaconBlockRoot := block.parentRoot }

/-- An error of a builder that signs a message.

A leanXMSS signature fails only when its root does. -/
inductive BuilderSigningError where
  /-- The domain or the root of the message has no value. -/
  | root (error : TransitionError)
  /-- The BLS signature fails. -/
  | bls (error : BlsError)

/-- The root that a builder signs for its bid, on the chain of a state of any fork. -/
def executionPayloadBidSigningRoot {stateFork : Base.Fork} (config : Config)
    (state : BeaconState preset stateFork) (bid : ExecutionPayloadBid preset fork) :
    Except Err Root := do
  -- The fork version that the fork schedule gives the epoch of the slot of the bid.
  let version := config.computeForkVersion (computeEpochAtSlot preset bid.slot)
  -- The domain `DOMAIN_BEACON_BUILDER` at that version, for the genesis validators root.
  let domain ← computeDomain config DOMAIN_BEACON_BUILDER version state.genesisValidatorsRoot
  -- The signing root of the bid under that domain.
  computeSigningRoot bid domain

/-- Before PQ: the signature of a bid by a builder with a BLS secret key, on the chain of a state.

From PQ the bid carries a leanXMSS signature, which a BLS key does not make. -/
def getExecutionPayloadBidSignature {stateFork : Base.Fork} (config : Config)
    (state : BeaconState preset stateFork) (bid : ExecutionPayloadBid preset fork)
    (key : Signatures.SecretKey) : Except BuilderSigningError BLSSignature := do
  -- The signing root of the bid.
  let root ← (liftSsz (executionPayloadBidSigningRoot config state bid)).mapError .root
  -- The BLS signature of that root with the key.
  (Signatures.sign key (bytesOfVector root)).mapError .bls

/-- Before PQ: the signature of an envelope by a builder with a BLS secret key.

From PQ the envelope carries a leanXMSS signature, which a BLS key does not make. -/
def getExecutionPayloadEnvelopeSignature (config : Config) (state : BeaconState preset fork)
    (envelope : ExecutionPayloadEnvelope preset fork) (key : Signatures.SecretKey) :
    Except BuilderSigningError BLSSignature := do
  -- The signing root under `DOMAIN_BEACON_BUILDER`, at the current epoch of the state.
  let root ← (builderSigningRoot config state envelope).mapError .root
  -- The BLS signature of that root with the key.
  (Signatures.sign key (bytesOfVector root)).mapError .bls

/-- From PQ: the leanXMSS signature of a bid by a builder, on the chain of a state.

It signs at the given leaf. -/
def getExecutionPayloadBidXmssSignature {stateFork : Base.Fork} (config : Config)
    (state : BeaconState preset stateFork) (prover : XMSSProver)
    (bid : ExecutionPayloadBid preset fork) (key : Bytes32) (leafIndex : UInt64) :
    Except BuilderSigningError XMSSSignature := do
  -- The signing root of the bid.
  let root ← (liftSsz (executionPayloadBidSigningRoot config state bid)).mapError .root
  -- The leanXMSS signature of that root with the key, at the leaf.
  return prover.sign key leafIndex (padToMessage root)

/-- From PQ: the leanXMSS signature of an envelope by a builder.

It signs at the given leaf. -/
def getExecutionPayloadEnvelopeXmssSignature (config : Config) (state : BeaconState preset fork)
    (prover : XMSSProver) (envelope : ExecutionPayloadEnvelope preset fork) (key : Bytes32)
    (leafIndex : UInt64) : Except BuilderSigningError XMSSSignature := do
  -- The signing root under `DOMAIN_BEACON_BUILDER`, at the current epoch of the state.
  let root ← (builderSigningRoot config state envelope).mapError .root
  -- The leanXMSS signature of that root with the key, at the leaf.
  return prover.sign key leafIndex (padToMessage root)

end EthLib.Consensus
