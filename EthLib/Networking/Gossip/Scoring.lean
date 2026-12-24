module

public import EthLib.Networking.Gossip.Score

/-!
# `Networking.Gossip.Scoring`

The counters of the score that a gossipsub v1.1 router keeps for each peer, from its events.

It also decays them, keeps them after a disconnection, and gives the router the standing of a peer.

The sources are four sections of gossipsub v1.1.

- [Peer Scoring][scoring], [Score Thresholds][thr] and [Overview of New Parameters][params].
- [Topic Parameter Calculation and Decay][decay] and [Spam Protection Measures][spam].

Through `P₇`, v1.3 penalizes [violations][violations] of its rules.

It does the same for violations of the [partial message extension][partial].

The score counts two of them: a late Extensions message, and unrequested partial message data.

[scoring]: https://github.com/libp2p/specs/blob/5f432e114507f910297e3c1093c0b9e0eed9a1f6/pubsub/gossipsub/gossipsub-v1.1.md#peer-scoring
[thr]: https://github.com/libp2p/specs/blob/5f432e114507f910297e3c1093c0b9e0eed9a1f6/pubsub/gossipsub/gossipsub-v1.1.md#score-thresholds
[params]: https://github.com/libp2p/specs/blob/5f432e114507f910297e3c1093c0b9e0eed9a1f6/pubsub/gossipsub/gossipsub-v1.1.md#overview-of-new-parameters
[decay]: https://github.com/libp2p/specs/blob/5f432e114507f910297e3c1093c0b9e0eed9a1f6/pubsub/gossipsub/gossipsub-v1.1.md#topic-parameter-calculation-and-decay
[spam]: https://github.com/libp2p/specs/blob/5f432e114507f910297e3c1093c0b9e0eed9a1f6/pubsub/gossipsub/gossipsub-v1.1.md#spam-protection-measures
[violations]: https://github.com/libp2p/specs/blob/5f432e114507f910297e3c1093c0b9e0eed9a1f6/pubsub/gossipsub/gossipsub-v1.3.md#peer-scoring-on-protocol-violations
[partial]: https://github.com/libp2p/specs/blob/5f432e114507f910297e3c1093c0b9e0eed9a1f6/pubsub/gossipsub/partial-messages.md#peer-scoring-on-protocol-violations
-/

@[expose] public section

namespace EthLib.Networking.Gossip

/-- The values of the peer score that gossipsub v1.1 leaves to the application. -/
structure ScoringChoices where
  /-- The score parameters. -/
  scoreParams : ScoreParams
  /-- The thresholds of the score. -/
  thresholds : ScoreThresholds
  /-- `RetainScore`: how long in milliseconds the counters of a disconnected peer are kept. -/
  retainScoreMs : Nat
  /-- The time in milliseconds within which a message that an IWANT asked for must arrive. -/
  iwantFollowupMs : Nat

/-- What the score keeps of one peer. -/
structure PeerEntry where
  /-- The counters of the peer. -/
  counters : PeerCounters := {}
  /-- The IP address of the peer while it is connected, if known. -/
  ip : Option ByteArray := none
  /-- The time in milliseconds when the counters of a disconnected peer go; none while connected.
  -/
  expires : Option Nat := none

/-- What the score keeps of the first delivery of a valid message. -/
structure DeliveryRecord where
  /-- The topic of the message. -/
  topic : String
  /-- The time in milliseconds of the first delivery. -/
  time : Nat
  /-- The peers whose delivery of the message counted. -/
  peers : List PeerId

/-- The state of the score of the peers of a router. -/
structure ScoreState where
  /-- What the score keeps of each peer. -/
  peers : List (PeerId × PeerEntry) := []
  /-- The first delivery of each recent valid message. -/
  deliveries : List (MessageId × DeliveryRecord) := []
  /-- The IWANT promises: the peer, the message ID it must deliver, and the deadline. -/
  promises : List (PeerId × MessageId × Nat) := []

/-- What the score keeps of a peer; a peer that it does not list has the default entry. -/
def ScoreState.entry (st : ScoreState) (q : PeerId) : PeerEntry :=
  (st.peers.lookup q).getD {}

/-- The state with the entry of a peer replaced. -/
def ScoreState.setEntry (st : ScoreState) (q : PeerId) (e : PeerEntry) : ScoreState :=
  { st with peers := (q, e) :: st.peers.filter (·.1 != q) }

/-- The state with the counters of a peer changed by a function. -/
def ScoreState.modify (st : ScoreState) (q : PeerId) (f : PeerCounters → PeerCounters) :
    ScoreState :=
  st.setEntry q { st.entry q with counters := f (st.entry q).counters }

/-- The number of connected peers on an IP address, from the peer table of `P₆`. -/
def ScoreState.peersOnIp (st : ScoreState) (ip : ByteArray) : Nat :=
  (st.peers.filter fun e => e.2.expires.isNone && e.2.ip == some ip).length

/-- The counters of a peer, with the number of peers on its IP address from the table. -/
def ScoreState.countersWithColocation (st : ScoreState) (q : PeerId) : PeerCounters :=
  let e := st.entry q
  -- P₆: the number of peers on the IP address of the peer, the peer included.
  { e.counters with ipColocated := match e.ip with
    | some ip => st.peersOnIp ip
    | none => 0 }

/-- The counters of a peer with those of one topic changed by a function. -/
def PeerCounters.updateTopic (pc : PeerCounters) (t : String)
    (f : TopicCounters → TopicCounters) : PeerCounters :=
  pc.setTopic t (f (pc.topics t))

/-- A change of the counters of a topic by its parameters; none for a topic not configured. -/
def ScoreParams.onTopic (params : ScoreParams) (t : String)
    (f : TopicScoreParams → TopicCounters → TopicCounters) (tc : TopicCounters) :
    TopicCounters :=
  match params.topics.lookup t with
  | some tp => f tp tc
  | none => tc

/-- The window in milliseconds after a first delivery within which a delivery is near-first.

A topic that the parameters do not configure has no window. -/
def ScoreParams.meshDeliveriesWindow (params : ScoreParams) (t : String) : Option Nat :=
  (params.topics.lookup t).map (·.meshMessageDeliveriesWindow)

/-- Whether a repeated delivery of a peer counts for `P₃`: near-first, valid, and by a new peer.

The peer is in the mesh of the topic. -/
def ScoreState.nearFirst (st : ScoreState) (params : ScoreParams) (now : Nat) (q : PeerId)
    (t : String) (d : DeliveryRecord) : Bool :=
  -- P₃: a delivery within the window after the first delivery is near-first.
  --
  -- EthLib counts each peer once per message, so a peer cannot repeat a message for credit.
  d.topic == t && (params.meshDeliveriesWindow t).any (now ≤ d.time + ·) && !d.peers.contains q &&
    ((st.entry q).counters.topics t).graftedAt.isSome

/-- The score after one event of a step of the router, at a time in milliseconds. -/
def ScoreState.apply (params : ScoreParams) (now : Nat) (st : ScoreState) :
    PeerId × ScoreEvent → ScoreState
  -- P₁: the router records the time when the peer is grafted.
  | (q, .graft t) => st.modify q (·.updateTopic t (·.graft now))
  -- P₃b: a prune with an active deficit adds its square to the penalty.
  --
  -- In a topic that the parameters do not configure, the peer only leaves the mesh.
  | (q, .prune t) => st.modify q (·.updateTopic t fun tc =>
      match params.topics.lookup t with
      | some tp => tp.prune now tc
      | none => { tc with graftedAt := none })
  | (q, .firstDelivery t id r) =>
    -- Spam Protection Measures: a message received from any peer fulfils the promises of its ID.
    let st := { st with promises := st.promises.filter (·.2.1 != id) }
    match r with
    -- P₂, and P₃ for a mesh peer: the first delivery of a valid message.
    --
    -- The score records it, for the near-first deliveries of other peers.
    | .accept =>
      ({ st with deliveries := (id, { topic := t, time := now, peers := [q] }) ::
          st.deliveries.filter (·.1 != id) }).modify q
        (·.updateTopic t (params.onTopic t (·.firstDelivery)))
    -- P₄: a message that fails validation.
    | .reject _ => st.modify q (·.updateTopic t (·.invalidDelivery))
    -- Extended Validators: an ignored message counts for nothing.
    | .ignore _ => st
  | (q, .duplicate t id) =>
    match st.deliveries.lookup id with
    -- P₃: a near-first delivery by a mesh peer.
    | some d =>
      if st.nearFirst params now q t d then
        ({ st with deliveries := (id, { d with peers := q :: d.peers }) ::
            st.deliveries.filter (·.1 != id) }).modify q
          (·.updateTopic t (params.onTopic t (·.meshDelivery)))
      else st
    | none => st
  -- PRUNE Backoff: a GRAFT within the backoff is penalized through `P₇`.
  | (q, .graftInBackoff _) => st.modify q (·.penalize)
  -- v1.3, Peer Scoring: so are extensions after the first RPC.
  | (q, .extensionsAfterFirst) => st.modify q (·.penalize)
  -- Partial messages: and so is partial message data on a topic where this node did not ask.
  | (q, .unrequestedPartial) => st.modify q (·.penalize)
  -- Partial columns of Fulu: useful novel data counts as a first message delivery.
  --
  -- P₂, and P₃ for a mesh peer; the parts carry no message ID, so no promise or record changes.
  | (q, .partialDelivery t .accept) =>
    st.modify q (·.updateTopic t (params.onTopic t (·.firstDelivery)))
  -- P₄: invalid data counts as an invalid message delivery.
  | (q, .partialDelivery t (.reject _)) => st.modify q (·.updateTopic t (·.invalidDelivery))
  -- Extended Validators: ignored data counts for nothing.
  | (_, .partialDelivery _ (.ignore _)) => st

/-- The choice of the message ID of an IWANT that a promise tracks.

Gossipsub chooses one at random, so the choice is an argument. -/
abbrev PromisePick := List MessageId → Option MessageId

/-- A lawful choice takes an ID of the list, and one whenever the list has one. -/
def PromisePick.Lawful (pick : PromisePick) : Prop :=
  ∀ l, (∀ id, pick l = some id → id ∈ l) ∧ (l ≠ [] → (pick l).isSome)

/-- The score after the IWANTs of a step: one promise for each IWANT, with its deadline. -/
def ScoreState.promise (c : ScoringChoices) (pick : PromisePick) (now : Nat) (out : RouterOutput)
    (st : ScoreState) : ScoreState :=
  -- Spam Protection Measures: for each IHAVE that elicits an IWANT, the router tracks one ID.
  --
  -- The router sends one IWANT for each such IHAVE, to the peer that advertised the IDs.
  { st with promises := st.promises ++ out.control.flatMap fun (q, ctl) =>
      ctl.iwant.filterMap fun w =>
        (pick (w.messageIds.filterMap MessageId.ofBytes?)).map (q, ·, now + c.iwantFollowupMs) }

/-- The score after this node holds a message: its ID fulfils every promise of that ID. -/
def ScoreState.fulfil (id : MessageId) (st : ScoreState) : ScoreState :=
  { st with promises := st.promises.filter (·.2.1 != id) }

/-- The score after the broken promises: each one past its deadline penalizes its peer.

A message delivered at the deadline keeps its promise. -/
def ScoreState.breakPromises (now : Nat) (st : ScoreState) : ScoreState :=
  -- Spam Protection Measures: a message not received within the time penalizes through `P₇`.
  (st.promises.filter (·.2.2 < now)).foldl (fun st e => st.modify e.1 (·.penalize))
    { st with promises := st.promises.filter fun e => !(e.2.2 < now) }

/-- The score after one step of the router: its events in order, then its promises. -/
def ScoreState.afterStep (c : ScoringChoices) (pick : PromisePick) (now : Nat) (out : RouterOutput)
    (st : ScoreState) : ScoreState :=
  (out.events.foldl (·.apply c.scoreParams now) st).promise c pick now out

/-- The score after a peer connects from an IP address, at a time in milliseconds. -/
def ScoreState.connect (now : Nat) (q : PeerId) (ip : ByteArray) (st : ScoreState) :
    ScoreState :=
  let e := st.entry q
  -- Peer Scoring: the score of a peer is retained for some time after it disconnects.
  --
  -- So a peer that reconnects within `RetainScore` gets its counters back, and other peers none.
  let counters := match e.expires with
    | some t => if now < t then e.counters else {}
    | none => e.counters
  st.setEntry q { counters, ip := some ip, expires := none }

/-- The score after a peer disconnects, at a time in milliseconds.

The router has named its departure from each mesh before. -/
def ScoreState.disconnect (c : ScoringChoices) (now : Nat) (q : PeerId) (st : ScoreState) :
    ScoreState :=
  -- Overview of New Parameters: `RetainScore` is the time to remember the score of the peer.
  --
  -- EthLib keeps the counters of every peer, whatever its score, as Peer Scoring motivates.
  st.setEntry q { st.entry q with ip := none, expires := some (now + c.retainScoreMs) }

/-- The score after one decay interval, at a time in milliseconds. -/
def ScoreState.decay (c : ScoringChoices) (now : Nat) (st : ScoreState) : ScoreState :=
  -- Parameter Decay: the counters of each peer decay, those kept after a disconnection too.
  --
  -- EthLib drops the counters of a peer disconnected for `RetainScore` or longer here.
  --
  -- It drops the promises of that peer too, and the record of a delivery past its window.
  let kept (q : PeerId) : Bool := (st.entry q).expires.all (now < ·)
  { peers := (st.peers.filter fun e => kept e.1).map fun (q, e) =>
      (q, { e with counters := c.scoreParams.decay e.counters })
    deliveries := st.deliveries.filter fun e =>
      (c.scoreParams.meshDeliveriesWindow e.2.topic).any (now ≤ e.2.time + ·)
    promises := st.promises.filter fun e => kept e.1 }

/-- The score of a peer at a time in milliseconds. -/
def ScoringChoices.scoreOf (c : ScoringChoices) (now : Nat) (st : ScoreState) (q : PeerId) :
    Rat :=
  c.scoreParams.score now (st.countersWithColocation q)

/-- The standing that the router reads for each peer, from its score and the thresholds. -/
def ScoringChoices.standing (c : ScoringChoices) (now : Nat) (st : ScoreState) :
    PeerId → Standing :=
  fun q => c.thresholds.standing (c.scoreOf now st q)

/-- The order of the peers by score: a peer ranks at least as well as one with a lower score. -/
def ScoringChoices.rank (c : ScoringChoices) (now : Nat) (st : ScoreState) : Rank :=
  fun a b => decide (c.scoreOf now st b ≤ c.scoreOf now st a)

/-- A router with the score of its peers. -/
structure ScoredRouter where
  /-- The state of the router. -/
  router : RouterState := {}
  /-- The score of its peers. -/
  scoreState : ScoreState := {}

namespace ScoredRouter

/-- The router after one RPC from a peer, with the standing of each peer from its score. -/
def receiveRpc (p : GossipsubParameters) (cc : ClientChoices) (c : ScoringChoices)
    (pick : PromisePick) (backoffMs pruneBackoffMs : Nat) (msgId : Message → MessageId)
    (validate : Message → ValidationResult) (now : Nat) (src : PeerId) (rpc : Rpc)
    (r : ScoredRouter) : ScoredRouter × RouterOutput :=
  -- Score Thresholds: the router reads the standing of the peers before the RPC.
  let (router, out) := Gossip.receiveRpc p cc backoffMs pruneBackoffMs (c.standing now r.scoreState)
    msgId validate now src rpc r.router
  ({ router, scoreState := r.scoreState.afterStep c pick now out }, out)

/-- The router after this node joins a topic. -/
def join (p : GossipsubParameters) (c : ScoringChoices) (pick : PromisePick) (sel : Select)
    (now : Nat) (topic : String) (r : ScoredRouter) : ScoredRouter × RouterOutput :=
  let (router, out) := Gossip.join p sel (c.standing now r.scoreState) now topic r.router
  ({ router, scoreState := r.scoreState.afterStep c pick now out }, out)

/-- The router after this node leaves a topic. -/
def leave (cc : ClientChoices) (c : ScoringChoices) (pick : PromisePick) (now : Nat)
    (topic : String) (r : ScoredRouter) : ScoredRouter × RouterOutput :=
  let (router, out) := Gossip.leave cc now topic r.router
  ({ router, scoreState := r.scoreState.afterStep c pick now out }, out)

/-- The router after this node publishes a message.

The promises of its ID are fulfilled, since a later delivery of it is only a repeat. -/
def publish (p : GossipsubParameters) (cc : ClientChoices) (c : ScoringChoices) (sel : Select)
    (msgId : Message → MessageId) (now : Nat) (m : Message) (r : ScoredRouter) :
    ScoredRouter × RouterOutput :=
  let (router, out) := Gossip.publish p cc sel (c.standing now r.scoreState) msgId now m r.router
  -- Spam Protection Measures: a peer breaks its promise when it does not send the message in time.
  --
  -- The router reads a delivery after this publish as a repeat, which fulfils no promise.
  --
  -- So EthLib fulfils them here, or a peer that delivers in time would be penalized.
  ({ router, scoreState := r.scoreState.fulfil (msgId m) }, out)

/-- The router after one heartbeat, with the order and standing of the peers from their score.

The promises past their deadline are broken then. -/
def heartbeat (p : GossipsubParameters) (cc : ClientChoices) (c : ScoringChoices)
    (pick : PromisePick) (sel : Select) (now : Nat) (r : ScoredRouter) :
    ScoredRouter × RouterOutput :=
  let (router, out) := Gossip.heartbeat p cc sel (c.rank now r.scoreState)
    (c.standing now r.scoreState)
    now r.router
  -- Spam Protection Measures: EthLib checks the promises at each heartbeat.
  ({ router, scoreState := (r.scoreState.afterStep c pick now out).breakPromises now }, out)

/-- The router after a peer connects from an IP address. -/
def connect (now : Nat) (q : PeerId) (ip : ByteArray) (r : ScoredRouter) : ScoredRouter :=
  { r with scoreState := r.scoreState.connect now q ip }

/-- The router after a peer disconnects: it leaves every mesh, and its counters are kept. -/
def disconnect (c : ScoringChoices) (pick : PromisePick) (now : Nat) (q : PeerId)
    (r : ScoredRouter) : ScoredRouter × RouterOutput :=
  let (router, out) := Gossip.disconnect q r.router
  ({ router, scoreState := (r.scoreState.afterStep c pick now out).disconnect c now q }, out)

/-- The router after one decay interval of the score. -/
def decay (c : ScoringChoices) (now : Nat) (r : ScoredRouter) : ScoredRouter :=
  { r with scoreState := r.scoreState.decay c now }

end ScoredRouter

end EthLib.Networking.Gossip
