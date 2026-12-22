module

public import EthLib.Base.Nat
public import EthLib.Networking.Gossip.Cache
public import EthLib.Networking.Gossip.Parameters
public import EthLib.Networking.Gossip.Validation

/-!
# `Networking.Gossip.Router`

What a gossipsub router does with one RPC that it receives from a peer.

It also joins and leaves topics, publishes the messages of this node, and runs the heartbeat.

Each step names the events of the peer score that it saw, for the score to count.

The sources are these sections of gossipsub v1.0 to v1.3, and of the pubsub interface.

- v1.0: [The gossiping mesh router][meshrouter] and [Message Processing][proc].
- v1.0: [Topic Membership][member] and [Heartbeat][heartbeat].
- v1.1: [Extended Validators][ext] and [Explicit Peering Agreements][explicit].
- v1.1: [PRUNE Backoff and Peer Exchange][backoff] and [Outbound Mesh Quotas][quota].
- v1.1: [Spam Protection Measures][spam], [Score Thresholds][thr] and [Flood Publishing][flood].
- v1.1: [Heartbeat Maintenance][hbm] and [Adaptive Gossip Dissemination][adaptive].
- v1.2: [Basic scenario][idontwant] of the IDONTWANT message.
- v1.3: [The Extensions Control Message][extensions].
- v1.3: [Peer Scoring on Protocol Violations][violations].
- Partial messages: [the subscription options][subopts] and [the parts metadata][metadata].
- Partial messages: [Partial Message Gossip][pgossip] and [the application interface][app].
- Partial messages: [Fanout and Gossip messages][fanout].
- pubsub: [The RPC][rpc], for the subscriptions of a peer.

The rules of v1.1 apply on top of those of v1.0.

Each step comment names the section that it follows, or one of its subsections.

Where the sources leave a case open, the comment says how EthLib reads it.

[meshrouter]: https://github.com/libp2p/specs/blob/5f432e114507f910297e3c1093c0b9e0eed9a1f6/pubsub/gossipsub/gossipsub-v1.0.md#gossipsub-the-gossiping-mesh-router
[proc]: https://github.com/libp2p/specs/blob/5f432e114507f910297e3c1093c0b9e0eed9a1f6/pubsub/gossipsub/gossipsub-v1.0.md#message-processing
[ext]: https://github.com/libp2p/specs/blob/5f432e114507f910297e3c1093c0b9e0eed9a1f6/pubsub/gossipsub/gossipsub-v1.1.md#extended-validators
[explicit]: https://github.com/libp2p/specs/blob/5f432e114507f910297e3c1093c0b9e0eed9a1f6/pubsub/gossipsub/gossipsub-v1.1.md#explicit-peering-agreements
[backoff]: https://github.com/libp2p/specs/blob/5f432e114507f910297e3c1093c0b9e0eed9a1f6/pubsub/gossipsub/gossipsub-v1.1.md#prune-backoff-and-peer-exchange
[quota]: https://github.com/libp2p/specs/blob/5f432e114507f910297e3c1093c0b9e0eed9a1f6/pubsub/gossipsub/gossipsub-v1.1.md#outbound-mesh-quotas
[spam]: https://github.com/libp2p/specs/blob/5f432e114507f910297e3c1093c0b9e0eed9a1f6/pubsub/gossipsub/gossipsub-v1.1.md#spam-protection-measures
[thr]: https://github.com/libp2p/specs/blob/5f432e114507f910297e3c1093c0b9e0eed9a1f6/pubsub/gossipsub/gossipsub-v1.1.md#score-thresholds
[member]: https://github.com/libp2p/specs/blob/5f432e114507f910297e3c1093c0b9e0eed9a1f6/pubsub/gossipsub/gossipsub-v1.0.md#topic-membership
[flood]: https://github.com/libp2p/specs/blob/5f432e114507f910297e3c1093c0b9e0eed9a1f6/pubsub/gossipsub/gossipsub-v1.1.md#flood-publishing
[heartbeat]: https://github.com/libp2p/specs/blob/5f432e114507f910297e3c1093c0b9e0eed9a1f6/pubsub/gossipsub/gossipsub-v1.0.md#heartbeat
[hbm]: https://github.com/libp2p/specs/blob/5f432e114507f910297e3c1093c0b9e0eed9a1f6/pubsub/gossipsub/gossipsub-v1.1.md#heartbeat-maintenance
[adaptive]: https://github.com/libp2p/specs/blob/5f432e114507f910297e3c1093c0b9e0eed9a1f6/pubsub/gossipsub/gossipsub-v1.1.md#adaptive-gossip-dissemination
[rpc]: https://github.com/libp2p/specs/blob/5f432e114507f910297e3c1093c0b9e0eed9a1f6/pubsub/README.md#the-rpc
[idontwant]: https://github.com/libp2p/specs/blob/5f432e114507f910297e3c1093c0b9e0eed9a1f6/pubsub/gossipsub/gossipsub-v1.2.md#basic-scenario
[extensions]: https://github.com/libp2p/specs/blob/5f432e114507f910297e3c1093c0b9e0eed9a1f6/pubsub/gossipsub/gossipsub-v1.3.md#the-extensions-control-message
[violations]: https://github.com/libp2p/specs/blob/5f432e114507f910297e3c1093c0b9e0eed9a1f6/pubsub/gossipsub/gossipsub-v1.3.md#peer-scoring-on-protocol-violations
[subopts]: https://github.com/libp2p/specs/blob/5f432e114507f910297e3c1093c0b9e0eed9a1f6/pubsub/gossipsub/partial-messages.md#changes-to-subopts-and-interaction-with-the-existing-gossipsub-mesh
[metadata]: https://github.com/libp2p/specs/blob/5f432e114507f910297e3c1093c0b9e0eed9a1f6/pubsub/gossipsub/partial-messages.md#partsmetadata
[pgossip]: https://github.com/libp2p/specs/blob/5f432e114507f910297e3c1093c0b9e0eed9a1f6/pubsub/gossipsub/partial-messages.md#partial-message-gossip
[app]: https://github.com/libp2p/specs/blob/5f432e114507f910297e3c1093c0b9e0eed9a1f6/pubsub/gossipsub/partial-messages.md#application-library-interface
[fanout]: https://github.com/libp2p/specs/blob/5f432e114507f910297e3c1093c0b9e0eed9a1f6/pubsub/gossipsub/partial-messages.md#fanout-and-gossip-messages
-/

@[expose] public section

namespace EthLib.Networking.Gossip

/-- The ID of a peer: the bytes of its libp2p peer ID. -/
abbrev PeerId := ByteArray

/-- What the router reads of the score of a peer: four flags, for four thresholds of gossipsub v1.1.

A client without scoring passes every flag false.

The router of one RPC reads the graylist, negative and gossip flags.

Joins read the negative flag, and publishing reads the publish flag.

The heartbeat reads the negative, gossip and publish flags. -/
structure Standing where
  /-- The score is below zero. -/
  negative : Bool := false
  /-- The score is below the gossip threshold. -/
  belowGossip : Bool := false
  /-- The score is below the publish threshold. -/
  belowPublish : Bool := false
  /-- The score is below the graylist threshold. -/
  belowGraylist : Bool := false
  deriving DecidableEq, Repr

/-- The count of a key in a map from keys to counts; zero if the key is absent. -/
def countOf {α : Type} [BEq α] (counts : List (α × Nat)) (key : α) : Nat :=
  (counts.lookup key).getD 0

/-- The map with the count of a key replaced. -/
def setCount {α : Type} [BEq α] (counts : List (α × Nat)) (key : α) (n : Nat) :
    List (α × Nat) :=
  (key, n) :: counts.filter (·.1 != key)

/-- What the router counts of the gossip of each peer, for the spam limits of gossipsub v1.1. -/
structure GossipCounts where
  /-- For each peer, the IHAVEs it sent since the last heartbeat. -/
  ihaves : List (PeerId × Nat) := []
  /-- For each peer, the message IDs that this node asked it for since the last heartbeat. -/
  requested : List (PeerId × Nat) := []
  /-- For each peer and message ID, the times this node sent the message in answer to an IWANT. -/
  answered : List ((PeerId × MessageId) × Nat) := []
  /-- For each peer, the IDONTWANT messages of it that the router read since the last heartbeat. -/
  idontwants : List (PeerId × Nat) := []
  deriving DecidableEq

/-- What a peer said of partial messages on a topic, in its latest subscription to it. -/
inductive PartialMode where
  /-- The peer neither asked for partial messages nor can send them. -/
  | neither
  /-- The peer can send partial messages, and did not ask for them. -/
  | sends
  /-- The peer asked for partial messages, so it can send them too. -/
  | requests
  deriving DecidableEq, Repr

/-- The state of a gossipsub router.

The router is a pure function of its state, the time, and its inputs. -/
structure RouterState where
  /-- The topics this node joined. -/
  topics : List String := []
  /-- The topics of each peer, from the subscriptions that the peer sent. -/
  peerTopics : List (PeerId × List String) := []
  /-- The mesh peers of each topic. -/
  mesh : List (String × List PeerId) := []
  /-- The peers of each topic that this node publishes to without joining it. -/
  fanout : List (String × List PeerId) := []
  /-- For each topic of the fanout, the time in milliseconds when this node last published to it. -/
  lastPublish : List (String × Nat) := []
  /-- For each topic and peer, the time in milliseconds when its backoff ends. -/
  backoff : List ((String × PeerId) × Nat) := []
  /-- The peers on an outbound connection. -/
  outbound : List PeerId := []
  /-- The explicit peers. -/
  explicit : List PeerId := []
  /-- The message cache. -/
  mcache : MessageCache := {}
  /-- The seen cache. -/
  seen : SeenCache := {}
  /-- The counts of the gossip of each peer. -/
  counts : GossipCounts := {}
  /-- For each peer, the IDs it does not want, each with the latest time of an IDONTWANT for it. -/
  dontSend : List (PeerId × SeenCache) := []
  /-- For each peer whose first RPC arrived, read or ignored, the extensions of that RPC, if any. -/
  peerExtensions : List (PeerId × Option ControlExtensions) := []
  -- A peer and topic with nothing to say have no entry.
  /-- For each peer and topic, what the latest subscription change of the peer said of them. -/
  peerPartial : List ((PeerId × String) × PartialMode) := []
  deriving DecidableEq

/-- What the router saw a peer do that the score of gossipsub v1.1 and v1.3 counts.

The router names each event, and the counters of the score follow from them. -/
inductive ScoreEvent where
  /-- The peer joined the mesh of the topic. -/
  | graft (topic : String)
  /-- The peer left the mesh of the topic. -/
  | prune (topic : String)
  /-- The peer delivered the first message of an ID on a joined topic, with its validation. -/
  | firstDelivery (topic : String) (id : MessageId) (result : ValidationResult)
  /-- The peer delivered a message on a joined topic whose ID the seen cache holds. -/
  | duplicate (topic : String) (id : MessageId)
  /-- The peer sent a GRAFT for a joined topic within its backoff. -/
  | graftInBackoff (topic : String)
  /-- The peer sent the extensions it supports in an RPC after its first one. -/
  | extensionsAfterFirst
  /-- The peer sent partial message data on a topic where this node did not ask for it. -/
  | unrequestedPartial
  /-- The peer sent parts of a topic that the application validated, as novel data or not. -/
  | partialDelivery (topic : String) (result : ValidationResult)
  deriving DecidableEq, Repr

/-- What the router sends, delivers and names for the score on one step, each list in order.

Floodsub peers are not modelled, so the router never sends to them. -/
structure RouterOutput where
  /-- The valid new messages, each with a peer it is forwarded to. -/
  forward : List (PeerId × Message) := []
  /-- The messages sent in answer to an IWANT, each with the peer that asked. -/
  answers : List (PeerId × Message) := []
  /-- The control messages, each with the peer it goes to. -/
  control : List (PeerId × Control) := []
  /-- The messages delivered to the application. -/
  delivered : List Message := []
  /-- The events of the score, each with the peer it concerns. -/
  events : List (PeerId × ScoreEvent) := []
  /-- The partial messages, each with the peer it goes to. -/
  partials : List (PeerId × PartialMessagesExtension) := []
  /-- The partial messages delivered to the application, each with the peer that sent it. -/
  deliveredPartials : List (PeerId × PartialMessagesExtension) := []
  -- The application chooses what to send them, and drops a peer when it has nothing to announce.
  /-- The peers that get partial messages in place of an IHAVE, each with its topic of gossip. -/
  partialGossip : List (PeerId × String) := []
  -- The application sends them the parts of the message, as it chooses.
  /-- The peers that a full message skipped because they get partial messages, with its topic. -/
  partialForward : List (PeerId × String) := []
  deriving DecidableEq

/-- The RPCs to send, one per message, control message and partial message, in field order. -/
def RouterOutput.rpcs (out : RouterOutput) : List (PeerId × Rpc) :=
  (out.forward ++ out.answers).map (fun (q, m) => (q, { publish := [m] })) ++
    out.control.map (fun (q, c) => (q, { control := c })) ++
    out.partials.map fun (q, x) => (q, { partialMessage := some x })

/-- The values that gossipsub v1.1 and the partial message extension leave to the client.

The consensus layer does not fix them, and they are an argument of the router.

Backoffs are in seconds, as a PRUNE carries them. -/
structure ClientChoices where
  /-- The number of best-scoring peers that a mesh keeps when it is pruned. -/
  dScore : Nat
  /-- The number of outbound peers that a mesh keeps when it can. -/
  dOut : Nat
  /-- The share of the peers that get gossip, as a numerator and a denominator. -/
  gossipFactor : Nat × Nat
  /-- Whether the share of the peers that get gossip is rounded up, rather than down. -/
  gossipRoundUp : Bool
  /-- Whether this node sends its own messages to every peer of the topic. -/
  floodPublish : Bool
  /-- The backoff that a PRUNE carries when a mesh is pruned.

  A PRUNE that refuses a GRAFT because the score of its sender is negative carries it too.

  So does a PRUNE that refuses a GRAFT under the outbound quota. -/
  pruneBackoffS : UInt64
  /-- The backoff that a PRUNE carries when this node leaves a topic. -/
  unsubscribeBackoffS : UInt64
  /-- The number of IHAVEs of a peer that the router reads in one heartbeat. -/
  maxIHaveMessages : Nat
  /-- The number of message IDs that the router asks a peer for in one heartbeat. -/
  maxIHaveLength : Nat
  /-- The number of times the router sends one message to one peer in answer to an IWANT. -/
  gossipRetransmission : Nat
  /-- The number of IDONTWANT messages of a peer that the router reads in one heartbeat. -/
  maxIDontWantMessages : Nat
  -- The caller advertises the extension, and sets its subscription flags to match these two lists.
  /-- The topics on which this node asks for partial messages. -/
  partialRequests : List String := []
  /-- The topics on which this node can send partial messages, without asking for them. -/
  partialSupports : List String := []
  -- The caller moves a topic here from the requests when this node stops asking there or leaves it.
  --
  -- Valid choices hold no topic both here and in the requests.
  --
  -- Only the score event reads them: partial message data there names no event.
  /-- The topics on which this node no longer asks, while a peer may not have read that yet. -/
  partialGrace : List String := []
  deriving DecidableEq, Repr

/-- The bounds on the client choices: those of gossipsub v1.1, and one on partial messages.

The number of outbound peers is below the low bound, and at most half of the target.

The gossip factor is a fraction between zero and one, with a denominator that is not zero.

Both backoffs are positive, since a PRUNE with no backoff asks its receiver for the default.

No topic on which this node keeps a grace is one on which it asks for partial messages. -/
def ClientChoices.Valid (p : GossipsubParameters) (c : ClientChoices) : Prop :=
  c.dOut < p.D_low ∧ 2 * c.dOut ≤ p.D ∧ 0 < c.gossipFactor.2 ∧
    c.gossipFactor.1 ≤ c.gossipFactor.2 ∧ 0 < c.pruneBackoffS ∧ 0 < c.unsubscribeBackoffS ∧
    ∀ t ∈ c.partialGrace, t ∉ c.partialRequests

/-- Whether this node supports partial messages on a topic. -/
def ClientChoices.supportsPartial (c : ClientChoices) (t : String) : Bool :=
  -- The schema of the extension: a node that asks for partial messages is assumed to send them.
  t ∈ c.partialRequests || t ∈ c.partialSupports

/-- The peers of a topic in a map from topics to peers; none if the topic is absent. -/
def peersOf (map : List (String × List PeerId)) (topic : String) : List PeerId :=
  (map.lookup topic).getD []

/-- The map with the peers of a topic replaced. -/
def setPeers (map : List (String × List PeerId)) (topic : String) (peers : List PeerId) :
    List (String × List PeerId) :=
  (topic, peers) :: map.filter (·.1 != topic)

/-- The time when the backoff of a peer on a topic ends; zero if there is none. -/
def backoffEnd (backoff : List ((String × PeerId) × Nat)) (topic : String) (peer : PeerId) :
    Nat :=
  (backoff.lookup (topic, peer)).getD 0

/-- The backoffs with the end for a peer on a topic replaced. -/
def setBackoff (backoff : List ((String × PeerId) × Nat)) (topic : String) (peer : PeerId)
    (ends : Nat) : List ((String × PeerId) × Nat) :=
  ((topic, peer), ends) :: backoff.filter (·.1 != (topic, peer))

/-- The backoffs, with the end for one peer on one topic raised to at least a given time. -/
def extendBackoff (backoff : List ((String × PeerId) × Nat)) (topic : String) (peer : PeerId)
    (ends : Nat) : List ((String × PeerId) × Nat) :=
  setBackoff backoff topic peer (max (backoffEnd backoff topic peer) ends)

/-- The topics of each peer, after one subscription change from a peer. -/
def applySubscription (src : PeerId) (peerTopics : List (PeerId × List String))
    (sub : SubOpts) : List (PeerId × List String) :=
  let old := (peerTopics.lookup src).getD []
  let new :=
    -- The RPC: subscribe true subscribes to the topic; EthLib lists a topic once.
    if sub.subscribe then
      if sub.topicId ∈ old then old else old ++ [sub.topicId]
    -- Subscribe false, or absent, unsubscribes from it.
    else old.filter (· != sub.topicId)
  (src, new) :: peerTopics.filter (·.1 != src)

/-- What a subscription change says of partial messages. -/
def SubOpts.partialMode (sub : SubOpts) : PartialMode :=
  -- Partial messages: the flags are ignored when the peer unsubscribes.
  --
  -- A peer that asks for partial messages can send them, whatever its other flag.
  if sub.asksPartial then .requests else if sub.sendsPartial then .sends else .neither

/-- What each peer said of partial messages on each topic, after one subscription change. -/
def applyPartial (src : PeerId) (modes : List ((PeerId × String) × PartialMode))
    (sub : SubOpts) : List ((PeerId × String) × PartialMode) :=
  -- The latest subscription change of the peer for the topic replaces what it said before.
  let rest := modes.filter (·.1 != (src, sub.topicId))
  -- EthLib keeps no entry when the peer says nothing of partial messages.
  if sub.partialMode = .neither then rest else ((src, sub.topicId), sub.partialMode) :: rest

/-- Whether the first RPC of a peer advertised the partial message extension. -/
def advertisesPartial (known : List (PeerId × Option ControlExtensions)) (q : PeerId) : Bool :=
  match known.lookup q with
  | some (some e) => e.partialMessages
  -- No RPC of the peer yet, or a first RPC without the Extensions control message.
  | _ => false

/-- What a peer said of partial messages on a topic, as this node reads it. -/
def partialOf (s : RouterState) (q : PeerId) (t : String) : PartialMode :=
  -- v1.3: the specification of an extension describes how each peer combines the two sets.
  --
  -- EIP-8136: the optimization only takes effect when both nodes support this extension.
  --
  -- The partial columns of Fulu say that peers negotiate it with the Extensions control message.
  --
  -- So EthLib reads the flags of a peer only when its first RPC advertised the extension.
  --
  -- The caller of the router makes this node advertise the extension too.
  match advertisesPartial s.peerExtensions q, s.peerPartial.lookup (q, t) with
  | true, some m => m
  | _, _ => .neither

/-- Whether this node sends a peer partial messages on a topic, in place of full ones. -/
def getsPartial (c : ClientChoices) (s : RouterState) (q : PeerId) (t : String) : Bool :=
  -- The behaviour table: a peer that asked gets partial messages, if this node supports them.
  --
  -- Every other peer gets full messages.
  c.supportsPartial t && partialOf s q t == .requests

/-- Whether this node may send a peer its parts metadata on a topic. -/
def takesMetadata (c : ClientChoices) (s : RouterState) (q : PeerId) (t : String) : Bool :=
  -- Partial messages: the flag of a peer that says it can send partial messages allows metadata.
  c.supportsPartial t && partialOf s q t != .neither

/-- What a peer gets of a partial message that the application sends it, if anything. -/
def partialFor (c : ClientChoices) (s : RouterState) (q : PeerId) (x : PartialMessagesExtension) :
    Option PartialMessagesExtension :=
  match x.topic? with
  -- A topic that is not UTF-8 is the topic of no subscription, so no peer asked for it.
  | none => none
  | some t =>
    -- Partial messages: a peer that did not ask on the topic must get no partial message data.
    --
    -- So the router omits that field for such a peer.
    let y := if getsPartial c s q t then x else { x with partialMessage := none }
    -- EthLib sends nothing to a peer that may not get parts metadata, and no empty message.
    if takesMetadata c s q t && (y.partialMessage.isSome || y.partsMetadata.isSome) then some y
    else none

/-- What the router sends of partial messages that the application sends, each to its peer. -/
def sendPartials (c : ClientChoices) (s : RouterState)
    (msgs : List (PeerId × PartialMessagesExtension)) : RouterOutput :=
  -- The router sends each one that its peer may get, without the data that it did not ask for.
  --
  -- Application-Library Interface: the application sends partial messages to mesh and other peers.
  --
  -- Those other peers include the peers of gossip and fanout.
  --
  -- Parts metadata: the application chooses the parts, such as only those the peer lacks.
  { partials := msgs.filterMap fun (q, x) => (partialFor c s q x).map (q, ·) }

/-- The IDs that a peer does not want, as a seen cache; empty for a peer that sent none. -/
def dontSendOf (dontSend : List (PeerId × SeenCache)) (peer : PeerId) : SeenCache :=
  (dontSend.lookup peer).getD {}

/-- Whether the router may relay a message to a peer: the peer did not ask, recently, to skip it.

The IDONTWANT of a peer counts for as long as the seen cache keeps an ID. -/
def relaysTo (p : GossipsubParameters) (now : Nat) (s : RouterState) (id : MessageId)
    (peer : PeerId) : Bool :=
  !(dontSendOf s.dontSend peer).contains now (p.seen_ttl * 1000) id

/-- The router after one published message of an RPC: what it records, delivers and forwards. -/
def receiveMessage (p : GossipsubParameters) (c : ClientChoices) (msgId : Message → MessageId)
    (validate : Message → ValidationResult) (now : Nat) (src : PeerId)
    (acc : RouterState × RouterOutput)
    (m : Message) : RouterState × RouterOutput :=
  let (s, out) := acc
  let id := msgId m
  -- Message Processing: a message in the seen cache was processed before, and is skipped.
  --
  -- So is a message of this node, which EthLib knows only by the seen cache that publishing fills.
  --
  -- EthLib drops a message on a topic that this node has not joined, before the seen cache.
  if m.topic ∉ s.topics ∨ s.seen.contains now (p.seen_ttl * 1000) id then
    -- P₃: the score reads a delivery on a joined topic, which may be near-first.
    (s, { out with
      events := out.events ++ if m.topic ∈ s.topics then [(src, .duplicate m.topic id)] else [] })
  else
    -- EthLib inserts the ID before validation, so the ID of an invalid message stays there.
    let s := { s with seen := s.seen.insert now id }
    -- P₂ and P₄: the score reads the first delivery and its validation.
    let out := { out with events := out.events ++ [(src, .firstDelivery m.topic id (validate m))] }
    -- Extended Validators: the application accepts, rejects or ignores the message.
    match validate m with
    -- Accept: the message goes into the current window of the message cache, and is delivered.
    --
    -- It is forwarded to every peer of `mesh[topic]`, as v1.0 says.
    --
    -- It is never forwarded back to its source or to the peer that forwarded it.
    --
    -- Under `StrictNoSign` a message names no source, so EthLib skips the peer that sent it.
    --
    -- Then to every explicit peer, as v1.1 asks; explicit peers are never in a mesh, so none twice.
    --
    -- v1.2, Basic scenario: a peer that sent an IDONTWANT for the ID is skipped.
    --
    -- v1.2 leaves the sending of IDONTWANT optional, and EthLib sends none.
    --
    -- EthLib skips it among the explicit peers too, since it said that it has the message.
    --
    -- Partial messages: a peer that gets partial messages on the topic gets no full message.
    --
    -- EthLib lists such a peer with the topic, so the application can send it the parts.
    | .accept =>
      ({ s with mcache := s.mcache.put id m },
        { out with
          forward := out.forward ++
            ((peersOf s.mesh m.topic ++ s.explicit).filter fun q =>
              q != src && relaysTo p now s id q && !getsPartial c s q m.topic).map (·, m)
          delivered := out.delivered ++ [m]
          partialForward := out.partialForward ++
            ((peersOf s.mesh m.topic ++ s.explicit).filter fun q =>
              q != src && relaysTo p now s id q && getsPartial c s q m.topic).map (·, m.topic) })
    -- Reject or ignore: neither delivered nor forwarded; the score reads the penalty of a reject.
    | _ => (s, out)

/-- The PRUNE of a topic with a backoff in seconds, and no peers. -/
def pruneOf (topic : String) (backoff : UInt64) : Control :=
  { prune := [{ topicId := topic, backoff := backoff }] }

/-- The whole seconds from now to the end of a backoff, both in milliseconds, rounded up.

A count beyond the range of 64 bits gives the largest such count. -/
def remainingSeconds (now ends : Nat) : UInt64 :=
  .ofNat (min ((ends - now).ceilDiv 1000) (2 ^ 64 - 1))

/-- The router after one GRAFT of an RPC, from the peer that sent it, and its answer if any.

The caller passes the pruning backoff in seconds, and the extension of a backoff in milliseconds.

It also passes whether the score of the sender is negative. -/
def receiveGraft (p : GossipsubParameters) (pruneBackoffS : UInt64) (backoffMs now : Nat)
    (src : PeerId) (negative : Bool) (acc : RouterState × RouterOutput) (g : Graft) :
    RouterState × RouterOutput :=
  let (s, out) := acc
  let t := g.topicId
  let mesh := peersOf s.mesh t
  let ends := backoffEnd s.backoff t src
  -- The first case that applies decides.
  --
  -- Explicit Peering Agreements: a GRAFT from an explicit peer should be rejected with a PRUNE.
  --
  -- EthLib checks it before the topic, and its PRUNE carries no backoff and offers no peers.
  if src ∈ s.explicit then (s, { out with control := out.control ++ [(src, pruneOf t 0)] })
  -- Spam Protection Measures: a GRAFT for an unknown topic is ignored, with no PRUNE.
  --
  -- EthLib reads an unknown topic as one that this node has not joined.
  else if t ∉ s.topics then (s, out)
  -- PRUNE Backoff: a GRAFT within the backoff is pruned at once, and the backoff is extended.
  --
  -- EthLib extends it by the duration that the caller passes, and takes the peer out of the mesh.
  --
  -- The PRUNE carries what remains of the backoff, in seconds, and offers no peers.
  --
  -- PRUNE Backoff: the router may penalize the peer through `P₇`, so it names the event.
  else if now < ends then
    ({ s with
        mesh := setPeers s.mesh t (mesh.filter (· != src))
        backoff := setBackoff s.backoff t src (ends + backoffMs) },
      { out with
        control := out.control ++ [(src, pruneOf t (remainingSeconds now (ends + backoffMs)))]
        events := out.events ++ (src, .graftInBackoff t) ::
          if src ∈ mesh then [(src, .prune t)] else [] })
  -- A peer already in `mesh[topic]` stays there.
  else if src ∈ mesh then (s, out)
  -- Score Thresholds: the heartbeat prunes a peer with a negative score from the mesh.
  --
  -- It also ignores such a peer when it looks for peers to graft.
  --
  -- EthLib's choice: such a peer does not join `mesh[topic]`, since the heartbeat would prune it.
  --
  -- EthLib's choice: a PRUNE answers the GRAFT, with the pruning backoff and no peers.
  --
  -- Score Thresholds also emits no peer exchange towards such a peer.
  --
  -- EthLib's choice: the backoff of the peer on the topic ends at now plus that backoff, or later.
  --
  -- Outbound Mesh Quotas: with a mesh degree at `D_hi` or higher, only an outbound peer joins.
  --
  -- v1.1 does not say how to answer a GRAFT that the quota declines.
  --
  -- v1.0, The gossiping mesh router: mesh links are bidirectional.
  --
  -- v1.0, Message Processing: a router that left the topic answers a GRAFT with a PRUNE.
  --
  -- The sender then removes its mesh link.
  --
  -- EthLib's choice: a GRAFT that the quota declines gets the PRUNE and backoff above.
  --
  -- PRUNE Backoff: such a PRUNE may offer peers; EthLib's choice is to offer none.
  else if negative ∨ (p.D_high ≤ mesh.length ∧ src ∉ s.outbound) then
    ({ s with backoff := extendBackoff s.backoff t src (now + pruneBackoffS.toNat * 1000) },
      { out with control := out.control ++ [(src, pruneOf t pruneBackoffS)] })
  -- Message Processing: the router adds the sender to `mesh[topic]`, here at its end.
  else
    ({ s with mesh := setPeers s.mesh t (mesh ++ [src]) },
      { out with events := out.events ++ [(src, .graft t)] })

/-- The router after one PRUNE of an RPC, from the peer that sent it, and the events so far.

The caller passes the default backoff, in milliseconds. -/
def receivePrune (pruneBackoffMs now : Nat) (src : PeerId)
    (acc : RouterState × List (PeerId × ScoreEvent)) (q : Prune) :
    RouterState × List (PeerId × ScoreEvent) :=
  let (s, events) := acc
  let t := q.topicId
  -- PRUNE Backoff: the backoff that the PRUNE carries, in seconds.
  --
  -- EthLib reads a backoff of zero, written or absent, as none, and takes the caller's default.
  let duration := if q.backoff = 0 then pruneBackoffMs else q.backoff.toNat * 1000
  -- EthLib ignores a PRUNE for a topic that this node has not joined.
  if t ∉ s.topics then (s, events) else
  -- Message Processing: the router removes the sender from `mesh[topic]`.
  --
  -- PRUNE Backoff: the pruned peer adds a backoff, which ends at now plus the duration.
  --
  -- EthLib never shortens a backoff, and does not record the peers that the PRUNE offers.
  ({ s with
      mesh := setPeers s.mesh t ((peersOf s.mesh t).filter (· != src))
      backoff := setBackoff s.backoff t src (max (backoffEnd s.backoff t src) (now + duration)) },
    -- The score reads the departure of a mesh peer.
    events ++ if src ∈ peersOf s.mesh t then [(src, .prune t)] else [])

/-- The IDs of an IHAVE that the router asks for: those of 20 bytes that it has not seen.

Each appears once in the IWANT for that IHAVE. -/
def wantedIds (seen : SeenCache) (now ttlMs : Nat) (ids : List ByteArray) : List ByteArray :=
  (ids.filter fun b =>
    match MessageId.ofBytes? b with
    -- Message Processing: the router requests the IDs that its seen cache does not hold.
    | some id => !seen.contains now ttlMs id
    -- EthLib never requests an ID that is not 20 bytes, the size of every message ID here.
    | none => false).eraseDups

/-- The counts and output after one IHAVE of an RPC: an IWANT for unseen IDs, if there are some.

The router reads the state before the IHAVEs and IWANTs of the RPC. -/
def receiveIHave (p : GossipsubParameters) (c : ClientChoices) (now : Nat) (src : PeerId)
    (s : RouterState) (acc : GossipCounts × RouterOutput) (h : IHave) :
    GossipCounts × RouterOutput :=
  let (k, out) := acc
  let n := countOf k.ihaves src
  -- Spam Protection Measures: the IHAVEs of a peer are capped per heartbeat, and others ignored.
  --
  -- The client sets the cap; EthLib counts every IHAVE of the peer, whatever its topic.
  if c.maxIHaveMessages ≤ n then (k, out) else
  let k := { k with ihaves := setCount k.ihaves src (n + 1) }
  -- EthLib ignores an IHAVE for a topic that this node has not joined.
  if h.topicId ∉ s.topics then (k, out) else
  -- Spam Protection Measures: so are the message IDs that a peer advertises per heartbeat.
  --
  -- EthLib caps the IDs that it asks the peer for, and the client sets the cap.
  --
  -- So an IHAVE past the cap asks for nothing, and one that reaches it asks for its first IDs.
  let asked := countOf k.requested src
  -- Message Processing: an IWANT for the IDs not seen, and none when every ID was seen.
  match (wantedIds s.seen now (p.seen_ttl * 1000) h.messageIds).take
      (c.maxIHaveLength - asked) with
  | [] => (k, out)
  | ids =>
    ({ k with requested := setCount k.requested src (asked + ids.length) },
      { out with control := out.control ++ [(src, { iwant := [{ messageIds := ids }] })] })

/-- The counts and output after the router reads one ID of an IWANT, from the peer that sent it.

The router answers with the message of the ID, if the cache holds it. -/
def answerId (c : ClientChoices) (src : PeerId) (s : RouterState)
    (acc : GossipCounts × RouterOutput)
    (id : MessageId) : GossipCounts × RouterOutput :=
  let (k, out) := acc
  -- Message Processing: each requested message present in the message cache.
  match s.mcache.get id with
  | none => (k, out)
  | some m =>
    -- Spam Protection Measures: the router answers a limited number of times to each peer.
    --
    -- EthLib counts the answers of each message to each peer, and the client sets the limit.
    let n := countOf k.answered (src, id)
    if c.gossipRetransmission ≤ n then (k, out)
    else
      ({ k with answered := setCount k.answered (src, id) (n + 1) },
        { out with answers := out.answers ++ [(src, m)] })

/-- The counts and output after one IWANT of an RPC: the messages it names that the cache holds.

The router reads the state before the IHAVEs and IWANTs of the RPC. -/
def receiveIWant (c : ClientChoices) (src : PeerId) (s : RouterState)
    (acc : GossipCounts × RouterOutput)
    (w : IWant) : GossipCounts × RouterOutput :=
  -- Message Processing: the messages go to the peer that sent the IWANT.
  --
  -- EthLib answers in the order asked, each ID once, and never an ID that is not 20 bytes.
  (w.messageIds.filterMap MessageId.ofBytes?).eraseDups.foldl (answerId c src s) acc

/-- The router after the IDONTWANT messages of an RPC, from the peer that sent them.

It records each ID they name for that peer, with the time of the RPC. -/
def receiveIDontWants (c : ClientChoices) (now : Nat) (src : PeerId) (ds : List IDontWant)
    (s : RouterState) : RouterState :=
  let n := countOf s.counts.idontwants src
  -- v1.2, Basic scenario: the router reads IDONTWANTs of a peer up to a cap per heartbeat.
  --
  -- It ignores the others; the client sets the cap, and a cap of zero ignores every IDONTWANT.
  --
  -- v1.2 allows a receiver to ignore IDONTWANT.
  --
  -- The downscoring of a peer past the cap is not modelled.
  match ds.take (c.maxIDontWantMessages - n) with
  | [] => s
  | read =>
    -- Each ID joins the set of IDs that the peer does not want.
    --
    -- EthLib keeps the latest time of an IDONTWANT for each ID.
    --
    -- It never reads an ID that is not 20 bytes, the size of every message ID here.
    let ids := (read.flatMap (·.messageIds)).filterMap MessageId.ofBytes?
    { s with
      counts := { s.counts with idontwants := setCount s.counts.idontwants src (n + read.length) }
      dontSend := (src, ids.foldl (fun cache id => cache.insert now id)
        (dontSendOf s.dontSend src)) :: s.dontSend.filter (·.1 != src) }

/-- The extensions of each peer after one RPC from a peer, and the event of a late Extensions.

The router records the extensions of the first RPC of a peer.

It keeps them until the peer disconnects. -/
def receiveExtensions (src : PeerId) (ext : Option ControlExtensions)
    (known : List (PeerId × Option ControlExtensions)) :
    List (PeerId × Option ControlExtensions) × List (PeerId × ScoreEvent) :=
  match known.lookup src with
  -- v1.3: a peer that supports extensions sends them in the first message on the stream.
  --
  -- EthLib reads the first RPC that arrives from a peer, read or ignored, as that first message.
  --
  -- The decoder already skips the unknown extensions, which v1.3 says to ignore.
  | none => ((src, ext) :: known, [])
  -- Extensions in a later RPC break a rule: the first RPC lacked them, or they come twice.
  --
  -- v1.3, Peer Scoring: the receiver should downscore the peer through `P₇`.
  --
  -- EthLib names one event for each such RPC, and keeps the extensions of the first RPC.
  | some _ => (known, if ext.isSome then [(src, .extensionsAfterFirst)] else [])

/-- The event of the partial message of an RPC from a peer, if its data is unrequested. -/
def partialEvents (c : ClientChoices) (advertised : Bool) (src : PeerId) :
    Option PartialMessagesExtension → List (PeerId × ScoreEvent)
  -- The flag says whether the first RPC of the peer advertised the extension.
  --
  -- Partial messages: data on a topic where this node did not ask for it should be downscored.
  --
  -- v1.3: the receiver downscores through `P₇` a violation of an extension the peer advertises.
  --
  -- EIP-8136: the extension takes effect only when both nodes support it.
  --
  -- So, as for its flags, a peer that did not advertise it names no event.
  --
  -- v1.3: the receiver must not downscore a message sent before the peer read its subscription.
  --
  -- So a topic on which this node stopped asking names no event while it is in the grace list.
  | some x =>
    if advertised && x.partialMessage.isSome &&
        !(x.topic?.any fun t => t ∈ c.partialRequests || t ∈ c.partialGrace) then
      [(src, .unrequestedPartial)]
    else []
  | none => []

/-- What the router does with one RPC from a peer, at a time in milliseconds.

The router reads the spam limits, the pruning backoff and the partial message topics of the choices.

It also passes two durations in milliseconds.

They are the extension of a backoff, and the backoff of a PRUNE that carries none.

It also passes the standing of each peer, the message ID and the validation.

So every result holds for every choice that a client makes for them.

The RPC also records the extensions of its sender, when it is the first RPC of the sender. -/
def receiveRpc (p : GossipsubParameters) (c : ClientChoices) (backoffMs pruneBackoffMs : Nat)
    (standing : PeerId → Standing)
    (msgId : Message → MessageId) (validate : Message → ValidationResult) (now : Nat)
    (src : PeerId) (rpc : Rpc) (s : RouterState) : RouterState × RouterOutput :=
  -- v1.3: the extensions of the first RPC of the sender, or the event of a late Extensions.
  let (peerExtensions, late) := receiveExtensions src rpc.control.extensions s.peerExtensions
  -- Score Thresholds: below the graylist threshold, the peer is graylisted and its RPCs ignored.
  --
  -- Explicit Peering Agreements: the RPCs of an explicit peer are always accepted.
  --
  -- A peer sends its extensions once, so EthLib records them even from an ignored RPC.
  --
  -- The ignored RPC names no event, a late Extensions included.
  if (standing src).belowGraylist ∧ src ∉ s.explicit then ({ s with peerExtensions }, {})
  else
    -- The RPC of pubsub: each subscription change updates the topics of the peer, in order.
    --
    -- Partial messages: each one also sets what the peer says of partial messages on its topic.
    let s := { s with
      peerTopics := rpc.subscriptions.foldl (applySubscription src) s.peerTopics
      peerPartial := rpc.subscriptions.foldl (applyPartial src) s.peerPartial }
    -- Message Processing: first the message payloads, in order.
    let acc := rpc.publish.foldl (receiveMessage p c msgId validate now src) (s, {})
    -- Then the control messages; EthLib takes them in the order of the source's list.
    --
    -- First the GRAFTs, then the PRUNEs.
    --
    -- A GRAFT reads the pruning backoff of the choices, and whether the sender scores below zero.
    let (s, out) := rpc.control.graft.foldl
      (receiveGraft p c.pruneBackoffS backoffMs now src (standing src).negative) acc
    let (s, pruned) := rpc.control.prune.foldl (receivePrune pruneBackoffMs now src) (s, [])
    -- Score Thresholds: the gossip of a peer below the gossip threshold is ignored.
    --
    -- EthLib counts both IHAVE and IWANT as gossip, and an explicit peer is never ignored.
    let (counts, out) :=
      if (standing src).belowGossip ∧ src ∉ s.explicit then (s.counts, out)
      -- Then the IHAVEs, then the IWANTs; they update the counts of the gossip of the peer.
      else
        rpc.control.iwant.foldl (receiveIWant c src s)
          (rpc.control.ihave.foldl (receiveIHave p c now src s) (s.counts, out))
    -- Message Processing: the control messages come after the message payload.
    --
    -- Last the IDONTWANTs, which come from the sender, whom the messages of this RPC skip anyway.
    --
    -- EthLib reads them whatever the gossip threshold.
    --
    -- v1.1 counts only IHAVE and IWANT as gossip.
    --
    -- The events of the PRUNEs follow those of the messages and GRAFTs.
    --
    -- The event of a late Extensions comes next; the sources fix no order, so EthLib chooses it.
    --
    -- Application-Library Interface: the router must forward a partial message to the application.
    --
    -- That holds whether the sender is in the mesh or not.
    --
    -- EthLib also forwards it whatever the topic, since the application checks the topic.
    --
    -- EIP-8136: the extension takes effect only when both nodes support it.
    --
    -- So the router forwards nothing from a peer whose first RPC did not advertise it.
    --
    -- The event of unrequested partial message data comes last, by EthLib's choice.
    let advertised := advertisesPartial peerExtensions src
    ({ receiveIDontWants c now src rpc.control.idontwant { s with counts } with peerExtensions },
      { out with
        events := out.events ++ pruned ++ late ++ partialEvents c advertised src rpc.partialMessage
        deliveredPartials := if advertised then rpc.partialMessage.toList.map (src, ·) else [] })

/-- The score events of the parts that the application validated, each with its sender and topic. -/
def reportPartial (s : RouterState) (reports : List (PeerId × String × ValidationResult)) :
    RouterOutput :=
  -- Partial columns of Fulu: the client reports useful novel data as a first message delivery.
  --
  -- It reports invalid data as an invalid message delivery.
  --
  -- The application validates the parts, so it gives the result of each report.
  --
  -- Like a full message, a report on a topic that this node has not joined counts for nothing.
  { events := (reports.filter fun (_, t, _) => t ∈ s.topics).map fun (q, t, r) =>
      (q, .partialDelivery t r) }

/-- The choice that a client makes among candidate peers, given how many it wants.

Gossipsub chooses at random, so the choice is an argument. -/
abbrev Select := Nat → List PeerId → List PeerId

/-- A lawful choice keeps the order of the candidates, and takes as many as it can.

That is the count, or every candidate when there are fewer.

Any choice of a set of candidates can be listed in their order, so the order loses no choice. -/
def Select.Lawful (sel : Select) : Prop :=
  ∀ n l, (sel n l).Sublist l ∧ (sel n l).length = min n l.length

/-- The choice of the first candidates, in their order: a fixed choice, for replays. -/
def Select.first : Select := fun n l => l.take n

/-- The GRAFT of a topic. -/
def graftOf (topic : String) : Control :=
  { graft := [{ topicId := topic }] }

/-- The peers that announced a topic. -/
def topicPeers (s : RouterState) (topic : String) : List PeerId :=
  (s.peerTopics.filter fun e => topic ∈ e.2).map (·.1)

/-- The peers of a fanout entry that still announce the topic, in the order of the entry.

Fanout Maintenance in v1.0 does not say when a peer that unsubscribes leaves `fanout[topic]`.

By EthLib's choice, a join, a publish to the fanout and a heartbeat check the cached peers. -/
def subscribedFanout (s : RouterState) (topic : String) (peers : List PeerId) : List PeerId :=
  let members := topicPeers s topic
  peers.filter (· ∈ members)

/-- Whether this node may GRAFT a peer on a topic.

The peer is not explicit, its score is not negative, and its backoff has ended. -/
def graftable (standing : PeerId → Standing) (now : Nat) (s : RouterState) (topic : String)
    (q : PeerId) : Bool :=
  q ∉ s.explicit && !(standing q).negative && backoffEnd s.backoff topic q ≤ now

/-- The router after this node joins a topic, and the GRAFTs it sends. -/
def join (p : GossipsubParameters) (sel : Select) (standing : PeerId → Standing) (now : Nat)
    (topic : String) (s : RouterState) : RouterState × RouterOutput :=
  -- Joining a topic already joined changes nothing.
  if topic ∈ s.topics then (s, {}) else
  -- EthLib takes only peers that this node may GRAFT: not explicit, score not negative, no backoff.
  --
  -- PRUNE Backoff asks a node to wait out the backoff of an unsubscribe before it subscribes again.
  --
  -- EthLib allows the join, and skips the peers in a backoff, so the mesh may be smaller.
  let ok := graftable standing now s topic
  -- Topic Membership, JOIN(topic): up to `D` peers, from `fanout[topic]` first.
  --
  -- By EthLib's choice, a fanout peer that does not announce the topic stays out of the mesh.
  let fromFanout := sel p.D ((subscribedFanout s topic (peersOf s.fanout topic)).filter ok)
  -- With fewer than `D` of them, the mesh is filled from the other peers of the topic.
  let fromTopic := sel (p.D - fromFanout.length)
    ((topicPeers s topic).filter fun q => ok q && q ∉ fromFanout)
  let mesh := fromFanout ++ fromTopic
  -- The peers move from `fanout[topic]` to `mesh[topic]`, and the topic leaves the fanout.
  --
  -- Each new member of `mesh[topic]` gets a GRAFT, and the score reads its arrival.
  ({ s with
      topics := s.topics ++ [topic]
      mesh := setPeers s.mesh topic mesh
      fanout := s.fanout.filter (·.1 != topic)
      lastPublish := s.lastPublish.filter (·.1 != topic) },
    { control := mesh.map (·, graftOf topic), events := mesh.map (·, .graft topic) })

/-- The router after this node leaves a topic, and the PRUNEs it sends. -/
def leave (c : ClientChoices) (now : Nat) (topic : String) (s : RouterState) :
    RouterState × RouterOutput :=
  -- Leaving a topic not joined changes nothing.
  if topic ∉ s.topics then (s, {}) else
  let mesh := peersOf s.mesh topic
  -- PRUNE Backoff: the backoff of an unsubscribe, as the client chose it.
  --
  -- Both the pruning and the pruned peer add it, so this node waits it out before it grafts again.
  let ends := now + c.unsubscribeBackoffS.toNat * 1000
  -- Topic Membership, LEAVE(topic): a PRUNE to each peer of `mesh[topic]`, with that backoff.
  --
  -- Then the router forgets `mesh[topic]`, and the score reads the departure of each peer.
  ({ s with
      topics := s.topics.filter (· != topic)
      mesh := s.mesh.filter (·.1 != topic)
      backoff := mesh.foldl (fun b q => extendBackoff b topic q ends) s.backoff },
    { control := mesh.map (·, pruneOf topic c.unsubscribeBackoffS)
      events := mesh.map (·, .prune topic) })

/-- The peers that a message this node publishes goes to, before the explicit peers.

The router keeps the fanout, and the time of this publish, only when it publishes to the fanout.

By EthLib's choice, a fanout with no peer that still announces the topic counts as empty. -/
def publishPeers (p : GossipsubParameters) (c : ClientChoices) (sel : Select)
    (standing : PeerId → Standing) (now : Nat) (topic : String) (s : RouterState) :
    RouterState × List PeerId :=
  -- Score Thresholds: no message of this node goes to a peer below the publish threshold.
  --
  -- A score equal to the threshold is not below it.
  --
  -- The explicit peers are left out here, since the publish sends to all of them after.
  --
  -- EthLib sends to them whatever their score.
  let ok (q : PeerId) : Bool := q ∉ s.explicit && !(standing q).belowPublish
  let mesh := peersOf s.mesh topic
  -- Flood Publishing: all known peers in the topic, joined or not.
  --
  -- EthLib lists the peers of `mesh[topic]` first, then the other peers that announced the topic.
  if c.floodPublish then (s, (mesh ++ (topicPeers s topic).filter (· ∉ mesh)).filter ok)
  -- Message Processing, publishing: on a joined topic, the peers of `mesh[topic]`.
  else if topic ∈ s.topics then (s, mesh.filter ok)
  -- Otherwise the peers of `fanout[topic]`.
  --
  -- By EthLib's choice, the peers that do not announce the topic leave it first.
  --
  -- When it is empty, the router first chooses up to `D` peers of the topic and adds them to it.
  --
  -- By EthLib's choice, it counts as empty when none of its peers still announces the topic.
  --
  -- A peer below the publish threshold still counts.
  --
  -- It gets no message unless it is explicit.
  else
    let fanout := match subscribedFanout s topic (peersOf s.fanout topic) with
      | [] => sel p.D ((topicPeers s topic).filter ok)
      | peers => peers
    -- Fanout Maintenance: the router keeps the time of the last publish to the topic.
    ({ s with
        fanout := setPeers s.fanout topic fanout
        lastPublish := (topic, now) :: s.lastPublish.filter (·.1 != topic) },
      fanout.filter ok)

/-- The router after this node publishes a message, and where the message goes. -/
def publish (p : GossipsubParameters) (c : ClientChoices) (sel : Select)
    (standing : PeerId → Standing) (msgId : Message → MessageId) (now : Nat) (m : Message)
    (s : RouterState) : RouterState × RouterOutput :=
  let id := msgId m
  -- EthLib does not publish again a message whose ID is in the seen cache.
  if s.seen.contains now (p.seen_ttl * 1000) id then (s, {}) else
  -- Partial messages: a peer that gets partial messages on the topic gets no full message.
  --
  -- EthLib lists such a peer with the topic, so the application can send it the parts.
  let full (q : PeerId) : Bool := !getsPartial c s q m.topic
  -- The ID joins the seen cache, so the router skips the message when a peer sends it back.
  --
  -- The message goes into the current window of the message cache, so an IWANT can get it.
  let s := { s with seen := s.seen.insert now id, mcache := s.mcache.put id m }
  let (s, peers) := publishPeers p c sel standing now m.topic s
  -- The peers chosen for publishing, then every explicit peer, whatever its score or topics.
  --
  -- EthLib reads the unconditional forwarding of Explicit Peering Agreements as covering them.
  (s, { forward := ((peers ++ s.explicit).filter full).map (·, m)
        partialForward := ((peers ++ s.explicit).filter (!full ·)).map (·, m.topic) })

/-- The router after the application publishes a partial message of a group, and where it goes. -/
def publishPartial (p : GossipsubParameters) (c : ClientChoices) (sel : Select)
    (standing : PeerId → Standing) (now : Nat) (topic : String) (group : ByteArray)
    -- For each peer, the encoded parts, then the parts metadata, each optional.
    (parts : PeerId → Option ByteArray × Option ByteArray) (s : RouterState) :
    RouterState × RouterOutput :=
  -- EthLib takes the peers of a publish: the mesh, the fanout or every peer of the topic.
  --
  -- Partial messages use the same mesh and fanout as full messages.
  let (s, peers) := publishPeers p c sel standing now topic s
  -- The explicit peers follow, as for a full message.
  --
  -- Each message names the topic and the group, then the data and the metadata of its peer.
  (s, sendPartials c s ((peers ++ s.explicit).map fun q =>
    (q, { topicId := topic.toUTF8, groupId := group
          partialMessage := (parts q).1, partsMetadata := (parts q).2 })))

/-- The client's order of the peers by score.

It says whether the first peer ranks at least as well as the second. -/
abbrev Rank := PeerId → PeerId → Bool

/-- The time in milliseconds when this node last published to a topic.

A topic with no recorded publish reads as published at time zero. -/
def lastPublished (s : RouterState) (topic : String) : Nat :=
  (s.lastPublish.lookup topic).getD 0

/-- The peers that a mesh pruned for oversubscription keeps. -/
def keepPeers (p : GossipsubParameters) (c : ClientChoices) (sel : Select) (rank : Rank)
    (outbound mesh : List PeerId) : List PeerId :=
  -- Heartbeat Maintenance: the peer keeps the best `D_score` scoring peers, here at most `D`.
  let sorted := mesh.mergeSort rank
  let best := sorted.take (min c.dScore p.D)
  -- It selects the remaining peers to keep at random, here by the choice of the client.
  --
  -- The choice takes them among the others, in the order of the mesh, up to `D` in all.
  let kept := best ++ sel (p.D - best.length) (mesh.filter (· ∉ best))
  let keptIn := kept.filter (· ∉ outbound)
  let keptOut := kept.filter (· ∈ outbound)
  -- Outbound Mesh Quotas: at least `D_out` of the survivors are outbound connections.
  --
  -- If too few are, the best-ranked outbound peers left out come in, up to that count.
  let add := ((sorted.filter (· ∈ outbound)).filter (· ∉ kept)).take
    (min (c.dOut - keptOut.length) keptIn.length)
  -- They replace the random and lower scoring peers that are not outbound.
  --
  -- EthLib replaces the last such peers kept: the random ones, then the lowest-ranked best ones.
  keptIn.take (keptIn.length - add.length) ++ keptOut ++ add

/-- The peers of a topic outside a mesh that a heartbeat may GRAFT.

They are not explicit, their score is not negative, and their backoff has ended.

Each peer appears once. -/
def graftCandidates (standing : PeerId → Standing) (now : Nat) (s : RouterState) (topic : String)
    (mesh : List PeerId) : List PeerId :=
  -- Mesh Maintenance: the peers of the topic outside `mesh[topic]`.
  --
  -- Heartbeat Maintenance: peers with a negative score are ignored.
  --
  -- EthLib also leaves out explicit peers and peers in a backoff, and counts each peer once.
  ((topicPeers s topic).filter fun q => graftable standing now s topic q && q ∉ mesh).eraseDups

/-- The mesh peers of a topic whose score is not negative, each one once. -/
def nonNegativeMesh (standing : PeerId → Standing) (s : RouterState) (topic : String) :
    List PeerId :=
  -- Heartbeat Maintenance: peers with a negative score are pruned from all meshes.
  --
  -- EthLib counts a peer listed twice in the mesh once.
  (peersOf s.mesh topic).eraseDups.filter fun q => !(standing q).negative

/-- The mesh of a joined topic after a heartbeat. -/
def meshAfter (p : GossipsubParameters) (c : ClientChoices) (sel : Select) (rank : Rank)
    (standing : PeerId → Standing) (now : Nat) (s : RouterState) (topic : String) :
    List PeerId :=
  -- EthLib runs the four steps in order: negative peers, low bound, high bound, outbound quota.
  --
  -- Heartbeat Maintenance: the peers with a negative score leave the mesh.
  let m1 := nonNegativeMesh standing s topic
  -- Mesh Maintenance: if `|mesh[topic]| < D_low`, select `D - |mesh[topic]|` peers to add.
  let m2 := if m1.length < p.D_low then
      m1 ++ sel (p.D - m1.length) (graftCandidates standing now s topic m1)
    else m1
  -- If `|mesh[topic]| > D_high`, keep `D` of them, by score, at random and under the quota.
  let m3 := if p.D_high < m2.length then keepPeers p c sel rank s.outbound m2 else m2
  let out := (m3.filter (· ∈ s.outbound)).length
  -- Outbound Mesh Quotas: a mesh of at least `D_lo` peers keeps `D_out` outbound ones.
  --
  -- When it has fewer, the router grafts as many outbound peers as the quota needs.
  --
  -- EthLib lets these grafts take the mesh past `D_hi`.
  if p.D_low ≤ m3.length ∧ out < c.dOut then
    m3 ++ sel (c.dOut - out) ((graftCandidates standing now s topic m3).filter (· ∈ s.outbound))
  else m3

/-- The fanout after a heartbeat. -/
def fanoutAfter (p : GossipsubParameters) (sel : Select) (standing : PeerId → Standing)
    (now : Nat) (s : RouterState) : List (String × List PeerId) :=
  s.fanout.filterMap fun (topic, peers) =>
    -- Fanout Maintenance: if the time since last published exceeds the lifetime, the topic leaves.
    --
    -- A topic published to exactly the lifetime ago stays.
    if lastPublished s topic + p.fanout_ttl * 1000 < now then none
    else
      -- By EthLib's choice, the peers that do not announce the topic leave the fanout here.
      --
      -- EthLib also drops the peers below the publish threshold, since a publish skips them.
      let kept := (subscribedFanout s topic peers).filter fun q => !(standing q).belowPublish
      -- If `|fanout[topic]| < D`, select `D - |fanout[topic]|` other peers of the topic to add.
      --
      -- EthLib takes neither explicit peers nor peers below the publish threshold, each once.
      if kept.length < p.D then
        let ok (q : PeerId) : Bool := q ∉ s.explicit && !(standing q).belowPublish && q ∉ kept
        some (topic, kept ++ sel (p.D - kept.length) ((topicPeers s topic).filter ok).eraseDups)
      else some (topic, kept)

/-- The number of peers that get gossip, out of a count of candidates.

It is the gossip factor of them, rounded as the client chooses, and at least the lazy degree. -/
def gossipCount (p : GossipsubParameters) (c : ClientChoices) (n : Nat) : Nat :=
  -- Adaptive Gossip Dissemination: gossip factor peers, with a minimum of `D_lazy`.
  --
  -- The source leaves the rounding open, so the client chooses it.
  let (num, den) := c.gossipFactor
  max p.D_lazy (if c.gossipRoundUp then (n * num).ceilDiv den else n * num / den)

/-- The peers that may get gossip for a topic: peers of the topic outside its mesh and fanout.

They are neither explicit nor below the gossip threshold, and each appears once. -/
def gossipCandidates (standing : PeerId → Standing) (s : RouterState) (topic : String) :
    List PeerId :=
  -- Gossip Emission: peers of the topic not in `mesh[topic]` or `fanout[topic]`.
  --
  -- Score Thresholds: no gossip is emitted to a peer below the gossip threshold.
  --
  -- EthLib also leaves out explicit peers, and counts a peer listed twice once.
  ((topicPeers s topic).filter fun q =>
    q ∉ peersOf s.mesh topic && q ∉ peersOf s.fanout topic && q ∉ s.explicit &&
      !(standing q).belowGossip).eraseDups

/-- The peers chosen for the gossip of a topic: the gossip share of its candidates. -/
def gossipPeers (p : GossipsubParameters) (c : ClientChoices) (sel : Select)
    (standing : PeerId → Standing) (s : RouterState) (topic : String) : List PeerId :=
  -- v1.0 selects peers of the topic, then emits only to those outside the mesh and fanout.
  --
  -- EthLib leaves those out first, then takes the gossip share of the rest.
  let candidates := gossipCandidates standing s topic
  sel (gossipCount p c candidates.length) candidates

/-- The IHAVEs for a topic to the peers chosen for its gossip, naming the IDs of its windows. -/
def gossipOf (p : GossipsubParameters) (c : ClientChoices) (s : RouterState) (topic : String)
    (peers : List PeerId) : List (PeerId × Control) :=
  -- Gossip Emission: the IDs of the topic in the gossip windows, and no IHAVE if there are none.
  match s.mcache.gossipIds p.mcache_gossip topic with
  | [] => []
  | ids =>
    -- Each chosen peer gets one IHAVE with every ID.
    --
    -- Partial Message Gossip: a peer that requested partial messages should get no IHAVE.
    (peers.filter fun q => !getsPartial c s q topic).map fun q =>
      (q, { ihave := [{ topicId := topic, messageIds := ids.map MessageId.toBytes }] })

/-- The peers chosen for the gossip of a topic that get partial messages in place of an IHAVE. -/
def partialGossipOf (c : ClientChoices) (s : RouterState) (topic : String)
    (peers : List PeerId) : List (PeerId × String) :=
  -- The application drops an entry when it has no group of the topic to announce.
  --
  -- By EthLib's choice, the list holds only peers that asked for partial messages.
  --
  -- Partial Message Gossip: the node should send them a partial message in place of an IHAVE.
  --
  -- Parts metadata can tell some peers outside the mesh which parts this node holds.
  --
  -- The message cache holds no parts, so EthLib lists the peers whatever the cache holds.
  (peers.filter fun q => getsPartial c s q topic).map (·, topic)

/-- The router after a peer disconnects, and the events of its departures from the meshes.

It keeps the backoffs of the peer, the counts of its gossip and its explicit peering. -/
def disconnect (q : PeerId) (s : RouterState) : RouterState × RouterOutput :=
  -- Peering State: the router tracks the known peers, its mesh and its fanout.
  --
  -- The source does not say what a disconnection does; EthLib forgets the peer in all three.
  --
  -- It also drops its outbound connection and the IDs it does not want.
  --
  -- It forgets its extensions too, since a new connection opens a new stream.
  --
  -- It forgets what the peer said of partial messages with its topics.
  ({ s with
      mesh := s.mesh.map fun (t, peers) => (t, peers.filter (· != q))
      fanout := s.fanout.map fun (t, peers) => (t, peers.filter (· != q))
      peerTopics := s.peerTopics.filter (·.1 != q)
      outbound := s.outbound.filter (· != q)
      dontSend := s.dontSend.filter (·.1 != q)
      peerExtensions := s.peerExtensions.filter (·.1 != q)
      peerPartial := s.peerPartial.filter (·.1.1 != q) },
    -- The score reads its departure from each mesh that holds it.
    { events := (s.mesh.filter fun e => q ∈ e.2).map fun e => (q, .prune e.1) })

/-- The router after one heartbeat, and the control messages it sends. -/
def heartbeat (p : GossipsubParameters) (c : ClientChoices) (sel : Select) (rank : Rank)
    (standing : PeerId → Standing) (now : Nat) (s : RouterState) : RouterState × RouterOutput :=
  -- Mesh Maintenance, for each topic that this node joined.
  --
  -- EthLib drops the meshes of topics not joined, with no PRUNE and no event of the score.
  --
  -- Opportunistic Grafting, which v1.1 allows with a count that the application sets, is left out.
  let mesh := s.topics.map fun t => (t, meshAfter p c sel rank standing now s t)
  -- For each topic, the peers added to the mesh and the peers removed from it.
  let changes := mesh.map fun (t, new) =>
    (t, new.filter (· ∉ peersOf s.mesh t), (peersOf s.mesh t).filter (· ∉ new))
  -- Emit GRAFT(topic) to each peer added.
  let grafts := changes.flatMap fun (t, added, _) => added.map (·, graftOf t)
  -- Emit PRUNE(topic) to each peer removed, with the pruning backoff; EthLib offers no peers.
  let prunes := changes.flatMap fun (t, _, removed) => removed.map (·, pruneOf t c.pruneBackoffS)
  -- PRUNE Backoff: the pruning peer also waits that backoff before it grafts the peer again.
  let ends := now + c.pruneBackoffS.toNat * 1000
  let backoff := changes.foldl
    (fun b (t, _, removed) => removed.foldl (fun b q => extendBackoff b t q ends) b) s.backoff
  -- Fanout Maintenance; a topic that leaves the fanout loses the time of its last publish.
  let fanout := fanoutAfter p sel standing now s
  let s := { s with
    mesh
    fanout
    lastPublish := s.lastPublish.filter fun e => (fanout.lookup e.1).isSome
    backoff }
  -- Gossip Emission, for each topic in mesh and fanout, after their maintenance.
  --
  -- One choice of peers per topic serves both the IHAVEs and the partial gossip.
  let chosen := (s.topics ++ s.fanout.map (·.1)).map fun t => (t, gossipPeers p c sel standing s t)
  let gossip := chosen.flatMap fun (t, peers) => gossipOf p c s t peers
  -- Partial Message Gossip: the peers that get partial messages in place of an IHAVE.
  let partialGossip := chosen.flatMap fun (t, peers) => partialGossipOf c s t peers
  -- Message Cache: the windows shift after gossip emission.
  let mcache := s.mcache.shift p.mcache_len
  -- EthLib also drops the expired entries of the seen cache here, and keeps the ended backoffs.
  --
  -- v1.2, Basic scenario: old IDs that peers do not want should be pruned here.
  --
  -- EthLib drops those whose last IDONTWANT is as old as the lifetime of the seen cache.
  --
  -- Spam Protection Measures: the counts of IHAVEs and asked IDs start again at each heartbeat.
  --
  -- So does the count of IDONTWANTs of v1.2, whose cap is per heartbeat.
  --
  -- EthLib keeps the count of the answers of a message while the message cache holds it.
  ({ s with
      mcache
      seen := s.seen.expire now (p.seen_ttl * 1000)
      dontSend := s.dontSend.map fun (q, cache) => (q, cache.expire now (p.seen_ttl * 1000))
      counts := { answered := s.counts.answered.filter fun e => (mcache.get e.1.2).isSome } },
    -- EthLib sends the GRAFTs, then the PRUNEs, then the IHAVEs.
    --
    -- The score reads each arrival in a mesh, then each departure.
    { control := grafts ++ prunes ++ gossip
      events := changes.flatMap (fun (t, added, _) => added.map (·, .graft t)) ++
        changes.flatMap fun (t, _, removed) => removed.map (·, .prune t)
      partialGossip })

end EthLib.Networking.Gossip
