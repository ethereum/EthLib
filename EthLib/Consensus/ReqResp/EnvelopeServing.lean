module

public import EthLib.Consensus.ForkChoice.Store
public import EthLib.Consensus.ReqResp.Serving

/-!
# `Consensus.ReqResp.EnvelopeServing`

What a node serves to a request for payload envelopes by range or by root, from Gloas.

A block carries only a bid, and its payload comes later, in an envelope.

The block fixes what a response check reads from the envelope: a slot, a root and two hashes.

By range, a node serves the payloads that its chain builds on and that of a full head.

It serves none that the chain skipped.

By root, a node serves any envelope it holds at a requested root, on its chain or not.

[EIP-7732] adds the payload envelopes.

The Gloas networking specification gives these rules in two sections.

They are §ExecutionPayloadEnvelopesByRange v1 and §ExecutionPayloadEnvelopesByRoot v1.

[EIP-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#p2p-changes
-/

@[expose] public section

namespace EthLib.Consensus

open Base

/-- The chain of a node from Gloas, as the node serves payload envelopes from it.

The theorems assume that the slots of the blocks increase, and that their bids link.

A bid links when it builds on the payload of the block before it, or on what that block builds on.
-/
structure EnvelopeHistory where
  /-- The slot from which the node holds the envelope of every payload of its chain.

  It may lie before Gloas, since no block before Gloas has an envelope. -/
  earliestAvailableSlot : Slot
  /-- What a response check reads from the envelope of each block, from the oldest to the head.

  A block before Gloas has no envelope, so it is not in the list. -/
  committed : List ResponseEnvelope
  /-- The status that the fork choice gives the payload of the head.

  A pending head counts as not full; the fork choice never gives one as its head. -/
  headStatus : PayloadStatus
  deriving DecidableEq, Repr

/-- The payloads that are part of a chain, among those of all its blocks.

The list goes from the oldest block to the head, whose payload has the given status. -/
def chainPayloads (headStatus : PayloadStatus) : List ResponseEnvelope → List ResponseEnvelope
  | [] => []
  -- The payload of the head is part of the chain when the head is full.
  | [head] => if headStatus = .full then [head] else []
  | payload :: next :: rest =>
    -- Another payload is part of the chain when the bid of the next block builds on it.
    if next.parentHash = payload.blockHash then payload :: chainPayloads headStatus (next :: rest)
    -- Else the chain skipped it.
    else chainPayloads headStatus (next :: rest)

/-- The answer of a node to a request for payload envelopes by range. -/
inductive EnvelopesByRangeAnswer where
  /-- The envelopes of the response. -/
  | envelopes (envelopes : List ResponseEnvelope)
  /-- The error ResourceUnavailable: the node does not hold the start of the range. -/
  | resourceUnavailable
  deriving DecidableEq, Repr

/-- The answer of a node to a request for payload envelopes by range, at a fork.

A range that starts below the earliest available slot gets ResourceUnavailable.

Otherwise the answer is the payloads of the chain in the range, in chain order, up to the limits. -/
def serveEnvelopesByRange (config : Config) (fork : Base.Fork) (history : EnvelopeHistory)
    (request : ExecutionPayloadEnvelopesByRangeRequest) : EnvelopesByRangeAnswer :=
  -- The node does not hold the envelopes before its earliest available slot.
  if request.startSlot < history.earliestAvailableSlot then .resourceUnavailable
  else
    -- This reads the whole chain, since the block after the range decides the last payload in it.
    let payloads := chainPayloads history.headStatus history.committed
    -- At most the request limit of blocks at the fork, as the rule of blocks says.
    --
    -- At most `MAX_REQUEST_PAYLOADS` too, the limit of the list of the response.
    let limit := min (config.maxRequestBlocks fork).toNat config.MAX_REQUEST_PAYLOADS.toNat
    .envelopes (itemsInRange ResponseEnvelope.slot request.startSlot request.count limit payloads)

/-- The payload envelopes that a node serves by beacon block root, at most one per requested root.

It serves every match; a node may send fewer, but at least one if it holds one.

The list held must contain every envelope that the node has to keep, as the retention rule says.

A root that the node does not hold gets no envelope; the node never answers ResourceUnavailable. -/
def serveEnvelopesByRoot {config : Config} (held : List ResponseEnvelope)
    (request : ExecutionPayloadEnvelopesByRootRequest config) : List ResponseEnvelope :=
  -- Read the requested roots in order, with a separate lookup for each occurrence.
  request.data.toList.filterMap fun root =>
    -- Serve the first held envelope at this root, if any.
    held.find? fun envelope => envelope.beaconBlockRoot == root

end EthLib.Consensus
