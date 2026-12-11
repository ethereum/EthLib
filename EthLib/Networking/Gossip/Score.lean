module

public import EthLib.Networking.Gossip.Router

/-!
# `Networking.Gossip.Score`

The score of a peer in gossipsub v1.1, from its counters, and the standing that the router reads.

The sources are four sections of gossipsub v1.1.

- [The Score Function][score] and [Topic Parameter Calculation and Decay][decay].
- [Score Thresholds][thr] and [Overview of New Parameters][params].

[score]: https://github.com/libp2p/specs/blob/5f432e114507f910297e3c1093c0b9e0eed9a1f6/pubsub/gossipsub/gossipsub-v1.1.md#the-score-function
[decay]: https://github.com/libp2p/specs/blob/5f432e114507f910297e3c1093c0b9e0eed9a1f6/pubsub/gossipsub/gossipsub-v1.1.md#topic-parameter-calculation-and-decay
[thr]: https://github.com/libp2p/specs/blob/5f432e114507f910297e3c1093c0b9e0eed9a1f6/pubsub/gossipsub/gossipsub-v1.1.md#score-thresholds
[params]: https://github.com/libp2p/specs/blob/5f432e114507f910297e3c1093c0b9e0eed9a1f6/pubsub/gossipsub/gossipsub-v1.1.md#overview-of-new-parameters
-/

@[expose] public section

namespace EthLib.Networking.Gossip

/-- The score parameters of one topic. -/
structure TopicScoreParams where
  /-- How much the topic counts in the score. -/
  topicWeight : Rat
  /-- The weight of `P₁`, the time in mesh. -/
  timeInMeshWeight : Rat
  /-- The time in milliseconds in the mesh that earns one point of `P₁`. -/
  timeInMeshQuantum : Nat
  /-- The largest value of `P₁`. -/
  timeInMeshCap : Rat
  /-- The weight of `P₂`, the first message deliveries. -/
  firstMessageDeliveriesWeight : Rat
  /-- The decay factor of the counter of `P₂`. -/
  firstMessageDeliveriesDecay : Rat
  /-- The largest value of the counter of `P₂`. -/
  firstMessageDeliveriesCap : Rat
  /-- The weight of `P₃`, the mesh message delivery rate. -/
  meshMessageDeliveriesWeight : Rat
  /-- The decay factor of the counter of `P₃`. -/
  meshMessageDeliveriesDecay : Rat
  /-- The count of mesh deliveries below which `P₃` penalizes. -/
  meshMessageDeliveriesThreshold : Rat
  /-- The largest value of the counter of `P₃`. -/
  meshMessageDeliveriesCap : Rat
  /-- The time in milliseconds that a peer is in the mesh before `P₃` applies. -/
  meshMessageDeliveriesActivation : Nat
  /-- The time in milliseconds after a first delivery within which a delivery is near-first. -/
  meshMessageDeliveriesWindow : Nat
  /-- The weight of `P₃b`, the mesh delivery failures. -/
  meshFailurePenaltyWeight : Rat
  /-- The decay factor of the counter of `P₃b`. -/
  meshFailurePenaltyDecay : Rat
  /-- The weight of `P₄`, the invalid messages. -/
  invalidMessageDeliveriesWeight : Rat
  /-- The decay factor of the counter of `P₄`. -/
  invalidMessageDeliveriesDecay : Rat
  deriving DecidableEq, Repr

/-- The score parameters that apply to every peer, whatever its topics. -/
structure ScoreParams where
  /-- The parameters of each configured topic; a topic that is not listed adds nothing. -/
  topics : List (String × TopicScoreParams)
  /-- The cap on the sum of the topics, if any. -/
  topicScoreCap : Option Rat
  /-- The weight of `P₅`, the application-specific score. -/
  appSpecificWeight : Rat
  /-- The weight of `P₆`, the IP colocation factor. -/
  ipColocationFactorWeight : Rat
  /-- The number of peers on one IP address at which `P₆` is still zero. -/
  ipColocationFactorThreshold : Nat
  /-- The weight of `P₇`, the behaviour penalty. -/
  behaviourPenaltyWeight : Rat
  /-- The decay factor of the counter of `P₇`. -/
  behaviourPenaltyDecay : Rat
  /-- The value of the counter of `P₇` up to which `P₇` is zero. -/
  behaviourPenaltyThreshold : Rat
  /-- The value below which a decayed counter is zero. -/
  decayToZero : Rat
  deriving DecidableEq, Repr

/-- The constraints of gossipsub v1.1 on the parameters of one topic.

The quantum of `P₁` is positive, and the cap of `P₃` at least its threshold.

Each decay factor is between zero and one, both excluded. -/
def TopicScoreParams.Valid (tp : TopicScoreParams) : Prop :=
  0 < tp.timeInMeshQuantum ∧ tp.meshMessageDeliveriesThreshold ≤ tp.meshMessageDeliveriesCap ∧
    0 < tp.firstMessageDeliveriesDecay ∧ tp.firstMessageDeliveriesDecay < 1 ∧
    0 < tp.meshMessageDeliveriesDecay ∧ tp.meshMessageDeliveriesDecay < 1 ∧
    0 < tp.meshFailurePenaltyDecay ∧ tp.meshFailurePenaltyDecay < 1 ∧
    0 < tp.invalidMessageDeliveriesDecay ∧ tp.invalidMessageDeliveriesDecay < 1

/-- The constraints of gossipsub v1.1 on the score parameters.

Each topic is configured once, and validly; the weights have the signs that the source requires.

The threshold of `P₇` is not negative. -/
def ScoreParams.Valid (params : ScoreParams) : Prop :=
  (params.topics.map (·.1)).Nodup ∧ (∀ e ∈ params.topics, e.2.Valid) ∧
    0 < params.appSpecificWeight ∧ params.ipColocationFactorWeight < 0 ∧
    1 ≤ params.ipColocationFactorThreshold ∧ params.behaviourPenaltyWeight < 0 ∧
    0 < params.behaviourPenaltyDecay ∧ params.behaviourPenaltyDecay < 1 ∧
    0 ≤ params.behaviourPenaltyThreshold

/-- The counters of one peer in one topic. -/
structure TopicCounters where
  /-- The time in milliseconds when the peer joined the mesh of the topic, if it is in it. -/
  graftedAt : Option Nat := none
  /-- The counter of `P₂`: the messages that the peer delivered first. -/
  firstMessageDeliveries : Rat := 0
  /-- The counter of `P₃`: the first and near-first deliveries of the peer in the mesh. -/
  meshMessageDeliveries : Rat := 0
  /-- The counter of `P₃b`: the penalties of the mesh delivery failures. -/
  meshFailurePenalty : Rat := 0
  /-- The counter of `P₄`: the invalid messages of the peer. -/
  invalidMessageDeliveries : Rat := 0
  deriving DecidableEq, Repr

/-- The counters of one peer. -/
structure PeerCounters where
  /-- The counters of each topic. -/
  topics : String → TopicCounters := fun _ => {}
  /-- `P₅`, the score that the application gives the peer. -/
  appSpecific : Rat := 0
  /-- The number of peers on the IP address of the peer, the peer included. -/
  ipColocated : Nat := 0
  /-- The counter of `P₇`, the behaviour penalty. -/
  behaviourPenalty : Rat := 0

/-- The counters of a peer with those of one topic replaced. -/
def PeerCounters.setTopic (pc : PeerCounters) (t : String) (tc : TopicCounters) : PeerCounters :=
  { pc with topics := fun s => if s = t then tc else pc.topics s }

/-- `P₁`: the whole quanta of time that the peer has been in the mesh, capped; zero outside it. -/
def TopicScoreParams.p1 (tp : TopicScoreParams) (now : Nat) (tc : TopicCounters) : Rat :=
  match tc.graftedAt with
  | none => 0
  -- P₁: the time elapsed since the GRAFT, divided by the quantum, and capped.
  --
  -- The pseudo-code divides two durations, so it counts whole quanta.
  | some t => min (((now - t) / tp.timeInMeshQuantum : Nat) : Rat) tp.timeInMeshCap

/-- `P₂`: the counter of first deliveries, which its cap bounds when it grows. -/
def TopicScoreParams.p2 (_tp : TopicScoreParams) (tc : TopicCounters) : Rat :=
  tc.firstMessageDeliveries

/-- The deficit of mesh deliveries of a peer, once it has been in the mesh past the activation.

It is zero outside the mesh, before the activation, and at or above the threshold. -/
def TopicScoreParams.deficit (tp : TopicScoreParams) (now : Nat) (tc : TopicCounters) : Rat :=
  match tc.graftedAt with
  | none => 0
  -- P₃: the time in mesh exceeds the activation, and the deliveries are below the threshold.
  | some t =>
    if tp.meshMessageDeliveriesActivation < now - t ∧
        tc.meshMessageDeliveries < tp.meshMessageDeliveriesThreshold then
      tp.meshMessageDeliveriesThreshold - tc.meshMessageDeliveries
    else 0

/-- `P₃`: the square of the deficit of mesh deliveries. -/
def TopicScoreParams.p3 (tp : TopicScoreParams) (now : Nat) (tc : TopicCounters) : Rat :=
  tp.deficit now tc * tp.deficit now tc

/-- `P₃b`: the sticky penalty of the mesh delivery failures. -/
def TopicScoreParams.p3b (_tp : TopicScoreParams) (tc : TopicCounters) : Rat :=
  tc.meshFailurePenalty

/-- `P₄`: the square of the counter of invalid messages. -/
def TopicScoreParams.p4 (_tp : TopicScoreParams) (tc : TopicCounters) : Rat :=
  tc.invalidMessageDeliveries * tc.invalidMessageDeliveries

/-- The weighted parameters of one topic, before its topic weight. -/
def TopicScoreParams.scoreBeforeTopicWeight (tp : TopicScoreParams) (now : Nat)
    (tc : TopicCounters) : Rat :=
  tp.timeInMeshWeight * tp.p1 now tc + tp.firstMessageDeliveriesWeight * tp.p2 tc +
    tp.meshMessageDeliveriesWeight * tp.p3 now tc + tp.meshFailurePenaltyWeight * tp.p3b tc +
    tp.invalidMessageDeliveriesWeight * tp.p4 tc

/-- The sum of the configured topics, each weighted by its topic weight, under the cap if any. -/
def ScoreParams.topicScore (params : ScoreParams) (now : Nat) (pc : PeerCounters) : Rat :=
  let sum := (params.topics.map fun e =>
    e.2.topicWeight * e.2.scoreBeforeTopicWeight now (pc.topics e.1)).sum
  -- The Score Function: `TopicCap` caps the contribution of all topics.
  match params.topicScoreCap with
  | none => sum
  | some cap => min sum cap

/-- `P₆`: the square of the peers on the IP address of the peer past the threshold, else zero. -/
def ScoreParams.p6 (params : ScoreParams) (pc : PeerCounters) : Rat :=
  -- P₆: if the number of peers in the same IP exceeds the threshold, the square of the surplus.
  if params.ipColocationFactorThreshold < pc.ipColocated then
    ((pc.ipColocated - params.ipColocationFactorThreshold : Nat) : Rat) ^ 2
  else 0

/-- `P₇`: the square of the counter of the behaviour penalty past the threshold, else zero. -/
def ScoreParams.p7 (params : ScoreParams) (pc : PeerCounters) : Rat :=
  -- The Score Function, P₇: the square of the amount by which the counter exceeds the threshold.
  if params.behaviourPenaltyThreshold < pc.behaviourPenalty then
    (pc.behaviourPenalty - params.behaviourPenaltyThreshold) ^ 2
  else 0

/-- The score of a peer at a time in milliseconds. -/
def ScoreParams.score (params : ScoreParams) (now : Nat) (pc : PeerCounters) : Rat :=
  -- The Score Function: the capped topics, then `w₅ P₅ + w₆ P₆ + w₇ P₇`.
  params.topicScore now pc + params.appSpecificWeight * pc.appSpecific +
    params.ipColocationFactorWeight * params.p6 pc + params.behaviourPenaltyWeight * params.p7 pc

/-- One decay of a counter: multiplied by the factor, and zero below the threshold. -/
def decayCounter (factor decayToZero value : Rat) : Rat :=
  -- Parameter Decay: multiply by the decay factor; below `DecayToZero` the value is zero.
  let decayed := value * factor
  if decayed < decayToZero then 0 else decayed

/-- The counters of one topic after one decay. -/
def TopicScoreParams.decay (tp : TopicScoreParams) (decayToZero : Rat) (tc : TopicCounters) :
    TopicCounters :=
  -- Parameter Decay: the counters of `P₂`, `P₃`, `P₃b` and `P₄` decay, each by its factor.
  --
  -- The time in mesh does not decay.
  { tc with
    firstMessageDeliveries :=
      decayCounter tp.firstMessageDeliveriesDecay decayToZero tc.firstMessageDeliveries
    meshMessageDeliveries :=
      decayCounter tp.meshMessageDeliveriesDecay decayToZero tc.meshMessageDeliveries
    meshFailurePenalty := decayCounter tp.meshFailurePenaltyDecay decayToZero tc.meshFailurePenalty
    invalidMessageDeliveries :=
      decayCounter tp.invalidMessageDeliveriesDecay decayToZero tc.invalidMessageDeliveries }

/-- The counters of a peer after one decay interval. -/
def ScoreParams.decay (params : ScoreParams) (pc : PeerCounters) : PeerCounters :=
  { pc with
    -- A configured topic decays by its own factors; EthLib keeps the counters of the others.
    topics := fun t => match params.topics.lookup t with
      | some tp => tp.decay params.decayToZero (pc.topics t)
      | none => pc.topics t
    -- The behaviour penalty decays by its factor, to zero below the same threshold.
    behaviourPenalty :=
      decayCounter params.behaviourPenaltyDecay params.decayToZero pc.behaviourPenalty }

/-- The counters of a topic after the peer joins its mesh at a time in milliseconds. -/
def TopicCounters.graft (tc : TopicCounters) (now : Nat) : TopicCounters :=
  -- P₁: the router records the time when the peer is grafted.
  { tc with graftedAt := some now }

/-- The counters of a topic after the peer leaves its mesh at a time in milliseconds. -/
def TopicScoreParams.prune (tp : TopicScoreParams) (now : Nat) (tc : TopicCounters) :
    TopicCounters :=
  -- P₃b: at prune time, an active deficit adds its square to the penalty, which has no cap.
  { tc with
    graftedAt := none
    meshFailurePenalty := tc.meshFailurePenalty + tp.p3 now tc }

/-- The counters of a topic after a mesh peer delivers a message first or near-first. -/
def TopicScoreParams.meshDelivery (tp : TopicScoreParams) (tc : TopicCounters) : TopicCounters :=
  -- P₃: the counter grows by one, under its cap at the time of the increment.
  --
  -- Whether a delivery is near-first, within the window of the first, is for the caller to say.
  { tc with
    meshMessageDeliveries := min (tc.meshMessageDeliveries + 1) tp.meshMessageDeliveriesCap }

/-- The counters of a topic after the peer delivers a message first. -/
def TopicScoreParams.firstDelivery (tp : TopicScoreParams) (tc : TopicCounters) :
    TopicCounters :=
  -- P₂: the counter grows by one, under its cap at the time of the increment.
  --
  -- The Score Function rewards the first delivery of a valid message.
  --
  -- So the caller calls this only for a message that passes validation.
  let tc := { tc with
    firstMessageDeliveries := min (tc.firstMessageDeliveries + 1) tp.firstMessageDeliveriesCap }
  -- P₃: a first delivery by a mesh peer counts too.
  if tc.graftedAt.isSome then tp.meshDelivery tc else tc

/-- The counters of a topic after the peer delivers a message that fails validation. -/
def TopicCounters.invalidDelivery (tc : TopicCounters) : TopicCounters :=
  -- P₄: the counter grows by one, with no cap.
  { tc with invalidMessageDeliveries := tc.invalidMessageDeliveries + 1 }

/-- The counters of a peer after the router applies one behaviour penalty. -/
def PeerCounters.penalize (pc : PeerCounters) : PeerCounters :=
  -- P₇: the router increments the counter on specific events.
  { pc with behaviourPenalty := pc.behaviourPenalty + 1 }

/-- The thresholds of the score. -/
structure ScoreThresholds where
  /-- Below it, no gossip goes to the peer and its gossip is ignored. -/
  gossip : Rat
  /-- Below it, the messages of this node do not go to the peer. -/
  publish : Rat
  /-- Below it, the RPCs of the peer are ignored. -/
  graylist : Rat
  /-- Below it, the peers that a PRUNE of the peer offers are ignored. -/
  acceptPX : Rat
  /-- Below it, a median score of a mesh lets the router graft better peers. -/
  opportunisticGraft : Rat
  deriving DecidableEq, Repr

/-- The constraints of gossipsub v1.1 on the thresholds. -/
def ScoreThresholds.Valid (t : ScoreThresholds) : Prop :=
  t.gossip < 0 ∧ t.publish ≤ t.gossip ∧ t.graylist < t.publish ∧ 0 ≤ t.acceptPX ∧
    0 ≤ t.opportunisticGraft

/-- The standing that the router reads, from a score. -/
def ScoreThresholds.standing (t : ScoreThresholds) (score : Rat) : Standing where
  -- Score Thresholds: the baseline threshold is zero; a score equal to a threshold is not below.
  negative := decide (score < 0)
  belowGossip := decide (score < t.gossip)
  belowPublish := decide (score < t.publish)
  belowGraylist := decide (score < t.graylist)

/-- Whether this node accepts the peers that a PRUNE offers, from the score of its sender. -/
def ScoreThresholds.acceptsPX (t : ScoreThresholds) (score : Rat) : Bool :=
  -- Score Thresholds: PX is accepted when the score is at least `AcceptPXThreshold`.
  decide (t.acceptPX ≤ score)

end EthLib.Networking.Gossip
