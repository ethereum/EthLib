module

public import EthLib.Consensus.ForkSchedule
public import EthLib.Consensus.Transition.Payload

/-!
# `Consensus.ReqResp.EnvelopeBackfill`

From Gloas: how a node checks the payload envelopes that it backfills below its checkpoint.

A node that starts from a weak subjectivity checkpoint fetches the envelopes of earlier blocks.

It checks each one against its block and against the block after it.

The child must build on the payload, so its bid names the block hash of the payload as its parent.

The envelope must match its block and the bid of that block, and its block hash must be right.

A node cannot always check the signature of a backfilled envelope.

Builder indices are reused, and the node lacks the states of the past.

So it checks the signature only when a later state still holds the key that signed.

That is the proposer of the block for a self-build, or a builder that held its index at that slot.

From PQ, the envelopes before the PQ fork carry BLS signatures, and the state holds no BLS keys.

So a node at PQ does not check their signatures.

The node stores and serves every other envelope as it received it.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Cryptography.Xmss Serialization.Ssz

variable {preset : Preset} {fork : Base.Fork}

/-- Why a backfilled envelope is rejected. -/
inductive EnvelopeBackfillError where
  /-- A root or the request lists cannot be computed. -/
  | ssz (error : Err)
  /-- The proposer of a self-built block is not a validator of the state. -/
  | accessor (error : AccessorError)
  /-- The block after the block of the envelope does not build on its payload.

  The error gives the block hash of the payload, then the parent hash that the next bid names. -/
  | notParentOfNext (blockHash nextParent : Hash32)
  /-- The envelope does not match its block, its parent or its bid. -/
  | mismatch (error : TransitionError)
  /-- The block hash of the payload with this hash is not the hash of its block. -/
  | invalidBlockHash (blockHash : Hash32)
  /-- The signature of the envelope does not verify.

  The error gives the index of its builder and the root of its block. -/
  | invalidSignature (builderIndex : BuilderIndex) (beaconBlockRoot : Root)
  deriving Repr

/-- From Gloas: check a backfilled envelope against its block and the next block of the chain.

The next block builds on the payload: its bid names the block hash of the payload as its parent.

The envelope matches its block, the parent of the block, and the bid of the block.

Its payload extends the parent hash that the bid of its block names.

The execution layer finds the block hash of the payload right. -/
def verifyBackfilledEnvelope {blockFork nextFork : Base.Fork} (gloas : .glamsterdam ≤ blockFork)
    (nextGloas : .glamsterdam ≤ nextFork) (block : BeaconBlock preset blockFork)
    (nextBlock : BeaconBlock preset nextFork) (envelope : ExecutionPayloadEnvelope preset blockFork)
    (engine : ExecutionEngine preset blockFork) : Except EnvelopeBackfillError Unit := do
  -- The bid of the next block names the block hash of the payload as its parent.
  let nextBid := (nextBlock.body.signedExecutionPayloadBid nextGloas).message
  unless nextBid.parentBlockHash = envelope.payload.blockHash do
    throw (.notParentOfNext envelope.payload.blockHash nextBid.parentBlockHash)
  -- The envelope matches the block, its parent, and its bid.
  let bid := (block.body.signedExecutionPayloadBid gloas).message
  let blockRoot ← (SszType.hashTreeRoot block).mapError .ssz
  (checkEnvelopeMatchesBlock gloas envelope blockRoot block.slot block.parentRoot
    bid.parentBlockHash bid).mapError .mismatch
  -- The execution layer finds the block hash right, with the parent root and the request lists.
  let lists ← (getExecutionRequestsList envelope.executionRequests).mapError .ssz
  unless engine.isValidBlockHash envelope.payload (fun _ => envelope.parentBeaconBlockRoot)
      (fun _ => lists) do
    throw (.invalidBlockHash envelope.payload.blockHash)

/-- From Gloas: whether a builder of a state already held its index at a slot.

It does when the index is in the registry and the builder made its first deposit before that epoch.

An index can pass to a new builder, so a later builder at the index did not sign at that slot. -/
def isOriginalBuilder (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (builderIndex : BuilderIndex) (slot : Slot) : Bool :=
  match (state.builders gloas).data[builderIndex.toNat]? with
  -- The builder at the index made its first deposit in an epoch before that of the slot.
  | some builder => builder.depositEpoch < computeEpochAtSlot preset slot
  -- An index outside the registry has no builder.
  | none => false

/-- The keys that signed a backfilled envelope, when a state still holds them: BLS, then leanXMSS.

For a self-build, the keys of the proposer of the block.

For a builder that held its index at the slot of the block, the keys of that builder.

Else none: the node cannot know the key. -/
def backfilledEnvelopeSignerKey {blockFork : Base.Fork} (state : BeaconState preset fork)
    (gloas : .glamsterdam ≤ fork) (block : BeaconBlock preset blockFork)
    (builderIndex : BuilderIndex) :
    Except EnvelopeBackfillError (Option (BLSPubkey × XMSSPubkey)) :=
  -- For a self-build, the keys of the proposer of the block.
  if builderIndex = BUILDER_INDEX_SELF_BUILD then do
    let proposer ← (getValidator state block.proposerIndex).mapError .accessor
    return some (proposer.pubkey, proposer.xmssPubkey)
  -- For a builder that held its index at the slot, the keys that the state holds for it.
  else if isOriginalBuilder state gloas builderIndex block.slot then
    match (state.builders gloas).data[builderIndex.toNat]? with
    | some builder => return some (builder.pubkey, builder.xmssPubkey)
    | none => return none
  -- Else the key is unknown.
  else return none

/-- From Gloas: check the signature of a backfilled envelope, when a state knows its signer.

The state is any state at or after the block.

The signature is under the builder domain, at the fork version of the epoch of the block.

Before PQ it is a BLS signature, and from PQ a leanXMSS signature.

The fork of the envelope chooses the scheme.

The caller passes an envelope of the fork of the epoch of its block, and a state at or after it.

From PQ, an envelope of a block before the PQ fork is not checked.

Its BLS signature has no key in the state, and the PQ variant of this check returns at once.

A signer whose key the state does not hold is not checked either. -/
def verifyBackfilledEnvelopeSignature {blockFork : Base.Fork} (config : Config)
    (checks : SignatureChecks) (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (block : BeaconBlock preset blockFork)
    (signed : SignedExecutionPayloadEnvelope preset blockFork) :
    Except EnvelopeBackfillError Unit := do
  let epoch := computeEpochAtSlot preset block.slot
  -- From PQ: a block before the PQ fork has no key in the state.
  if .pq ≤ fork ∧ epoch < config.PQ_FORK_EPOCH then return
  let envelope := signed.message
  -- The keys of the signer, when the state holds them.
  match ← backfilledEnvelopeSignerKey state gloas block envelope.builderIndex with
  | none => return
  | some (pubkey, xmssPubkey) =>
    -- The domain of builders, at the fork version of the epoch of the block.
    let version := config.computeForkVersion epoch
    let domain ← (computeDomain config DOMAIN_BEACON_BUILDER version
      state.genesisValidatorsRoot).mapError .ssz
    let signingRoot ← (computeSigningRoot envelope domain).mapError .ssz
    -- The signature is BLS before PQ, and leanXMSS from PQ.
    unless checks.verifyAt pubkey xmssPubkey signingRoot signed.signature signed.xmssSignature do
      throw (.invalidSignature envelope.builderIndex envelope.beaconBlockRoot)

end EthLib.Consensus
