module

public import EthLib.Consensus.Gossip.Decode
public import EthLib.Consensus.Proofs.Gossip.Bounds
public import EthLib.Consensus.Proofs.ReqResp.Bounds
import Batteries.Data.UInt

/-!
# Proofs: the payload of a gossip message at the fork of its topic

A decoded message is one that the payload decoder accepts at the bound of the topic.

A malformed topic, a digest of no scheduled fork and a name of no topic of the fork are refused.

On a chain whose digests identify their forks, a message on an epoch's digest has the epoch's fork.

A message that a node serializes at that fork, sent on that topic, decodes and reads back.
-/

@[expose] public section

namespace EthLib.Consensus.Proofs.Gossip.Decode

open EthLib.Consensus
open EthLib.Networking.Gossip
open EthLib.Serialization.Ssz
open EthLib.Consensus.Proofs.Gossip.Topics
open EthLib.Consensus.Proofs.ReqResp.Bounds

variable {preset : Preset} {config : Config} {genesisValidatorsRoot : Root}

/-- A decoded message has a topic of the fork of its digest, and a payload within its bound. -/
theorem decodeGossipAtTopic_eq_ok {topicString : String} {data payload : ByteArray}
    -- The fork and the topic of the decoded message.
    {fork : Base.Fork} {topic : GossipTopic}
    -- The decoder returns the fork, the topic and the payload of the message.
    (h : decodeGossipAtTopic preset config genesisValidatorsRoot topicString data =
      .ok (fork, topic, payload)) :
    -- The topic string parses into a fork digest `digest` and a name `name`.
    ∃ digest name start bound, parseTopic topicString = .ok (digest, name) ∧
      -- The name is that of the topic.
      GossipTopic.ofName? name = some topic ∧
      -- The first epoch with the digest is `start`.
      firstEpochOfDigest config genesisValidatorsRoot digest = some start ∧
      -- That epoch is not the far future epoch.
      start ≠ FAR_FUTURE_EPOCH ∧
      -- The fork is the fork at that epoch.
      config.consensusForkAtEpoch start = fork ∧
      -- The fork lists the topic.
      topic ∈ config.gossipTopics fork ∧
      -- The topic has a payload bound `bound` at the fork.
      topicPayloadBound preset config fork topic = some bound ∧
      -- At that bound, the payload decoder accepts the data and returns the payload.
      decodePayload config.MAX_PAYLOAD_SIZE bound data = .ok payload := by
  unfold decodeGossipAtTopic at h
  -- Each step either fails, which contradicts `h`, or gives one fact of the statement.
  cases hp : parseTopic topicString with
  | error e => simp [hp, Except.mapError, bind, Except.bind] at h
  | ok parsed =>
    obtain ⟨digest, name⟩ := parsed
    simp only [hp, Except.mapError, bind, Except.bind] at h
    cases hf : forkOfScheduledDigest config genesisValidatorsRoot digest with
    | error e => simp [hf] at h
    | ok found =>
      simp only [hf] at h
      obtain ⟨start, hs, far, rfl⟩ := forkOfScheduledDigest_eq_ok hf
      cases ho : GossipTopic.ofName? name with
      | none => simp [ho, throw, throwThe, MonadExceptOf.throw] at h
      | some named =>
        simp only [ho] at h
        cases hb : topicPayloadBound preset config (config.consensusForkAtEpoch start) named with
        | none => simp [hb, throw, throwThe, MonadExceptOf.throw] at h
        | some bound =>
          simp only [hb] at h
          cases hd : decodePayload config.MAX_PAYLOAD_SIZE bound data with
          | error e => simp [hd] at h
          | ok decoded =>
            simp only [hd, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            refine ⟨digest, name, start, bound, rfl, ho, hs, far, rfl, ?_, hb, hd⟩
            -- Only a topic that the fork lists has a bound.
            by_contra absent
            simp [topicPayloadBound, topicMessageDesc, absent] at hb

/-- A topic string of the wrong form is refused, with the error of the parser. -/
theorem decodeGossipAtTopic_topic {topicString : String} {data : ByteArray} {error : TopicError}
    (bad : parseTopic topicString = .error error) :
    decodeGossipAtTopic preset config genesisValidatorsRoot topicString data =
      .error (.topic error) := by
  unfold decodeGossipAtTopic
  simp [bad, Except.mapError, bind, Except.bind]

/-- A topic whose digest no epoch has is refused, with the digest. -/
theorem decodeGossipAtTopic_unknown {topicString : String} {digest : ForkDigest} {name : String}
    {data : ByteArray} (parsed : parseTopic topicString = .ok (digest, name))
    (found : firstEpochOfDigest config genesisValidatorsRoot digest = none) :
    decodeGossipAtTopic preset config genesisValidatorsRoot topicString data =
      .error (.bounds (.unknownDigest digest)) := by
  unfold decodeGossipAtTopic
  simp [parsed, forkOfScheduledDigest_unknown found, Except.mapError, bind, Except.bind]

/-- A topic whose digest only the far future epoch has is refused, with the digest. -/
theorem decodeGossipAtTopic_unscheduled {topicString : String} {digest : ForkDigest} {name : String}
    {data : ByteArray} (parsed : parseTopic topicString = .ok (digest, name))
    (found : firstEpochOfDigest config genesisValidatorsRoot digest = some FAR_FUTURE_EPOCH) :
    decodeGossipAtTopic preset config genesisValidatorsRoot topicString data =
      .error (.bounds (.unscheduledDigest digest)) := by
  unfold decodeGossipAtTopic
  simp [parsed, forkOfScheduledDigest_unscheduled found, Except.mapError, bind, Except.bind]

/-- A name that is no topic of the fork of the digest is refused, with the name and the fork. -/
theorem decodeGossipAtTopic_topicNotAtFork {topicString : String} {digest : ForkDigest}
    {name : String} {data : ByteArray} {fork : Base.Fork}
    (parsed : parseTopic topicString = .ok (digest, name))
    (found : forkOfScheduledDigest config genesisValidatorsRoot digest = .ok fork)
    (absent : ∀ topic, GossipTopic.ofName? name = some topic → topic ∉ config.gossipTopics fork) :
    decodeGossipAtTopic preset config genesisValidatorsRoot topicString data =
      .error (.bounds (.topicNotAtFork name fork)) := by
  unfold decodeGossipAtTopic
  simp only [parsed, found, Except.mapError, bind, Except.bind]
  cases ho : GossipTopic.ofName? name with
  | none => simp [throw, throwThe, MonadExceptOf.throw]
  | some topic =>
    -- A topic that the fork does not list has no bound.
    have none : topicPayloadBound preset config fork topic = none := by
      simp [topicPayloadBound, topicMessageDesc, absent topic ho]
    simp [none, throw, throwThe, MonadExceptOf.throw]

/-- With digests that identify their forks, a topic of an epoch's digest has that epoch's fork.

The decoded topic is the topic of the string. -/
theorem decodeGossipAtTopic_fork_of_digest {epoch : Epoch} {digest : ForkDigest} {t : GossipTopic}
    {data payload : ByteArray} {fork : Base.Fork} {topic : GossipTopic}
    (identify : digestsIdentify config genesisValidatorsRoot = true)
    (computed : computeForkDigest config genesisValidatorsRoot epoch = .ok digest)
    (h : decodeGossipAtTopic preset config genesisValidatorsRoot (topicString digest t.name) data =
      .ok (fork, topic, payload)) :
    fork = config.consensusForkAtEpoch epoch ∧ topic = t := by
  obtain ⟨found, name, start, _, parsed, named, hf, far, rfl, -⟩ := decodeGossipAtTopic_eq_ok h
  -- The topic string carries the digest and the name that it was built from.
  rw [parseTopic_topicString_name, Except.ok.injEq, Prod.mk.injEq] at parsed
  obtain ⟨rfl, rfl⟩ := parsed
  rw [ofName?_name, Option.some.injEq] at named
  exact ⟨forkOfScheduledDigest_eq_ok_of_computed identify computed
    (forkOfScheduledDigest_of_found hf far), named.symm⟩

/-- A topic string of a scheduled digest decodes exactly when the topic has a bound at its fork.

The payload decoder must also accept the data at that bound. -/
theorem decodeGossipAtTopic_topicString_eq_ok_iff
    -- The digest, topic and compressed bytes of the message.
    {digest : ForkDigest} {t : GossipTopic} {data : ByteArray}
    -- The fork of the digest and the three values the decoder returns.
    {selected fork : Base.Fork} {topic : GossipTopic} {payload : ByteArray}
    -- The digest selects a scheduled fork.
    (found : forkOfScheduledDigest config genesisValidatorsRoot digest = .ok selected) :
    -- The decoder returns this triple exactly when all of the following hold.
    decodeGossipAtTopic preset config genesisValidatorsRoot (topicString digest t.name) data =
      .ok (fork, topic, payload) ↔
      -- The fork is the one that the digest selects, and the topic is that of the string.
      fork = selected ∧ topic = t ∧
      -- The topic has a bound at that fork, and the payload decoder accepts the data at it.
      ∃ bound, topicPayloadBound preset config selected t = some bound ∧
        decodePayload config.MAX_PAYLOAD_SIZE bound data = .ok payload := by
  unfold decodeGossipAtTopic
  simp only [parseTopic_topicString_name, found, Except.mapError, bind, Except.bind, ofName?_name]
  cases hb : topicPayloadBound preset config selected t with
  | none => simp [throw, throwThe, MonadExceptOf.throw]
  | some bound =>
    cases hd : decodePayload config.MAX_PAYLOAD_SIZE bound data <;>
      simp [hd, pure, Except.pure, eq_comm]

/-- The exact conditions for decoding a message on an attestation subnet from Electra, before PQ.

It assumes that the payload cap fits the length of one Snappy block.

Gossip validation, with the committee membership check of [EIP-7549], comes after decoding.

[EIP-7549]: https://eips.ethereum.org/EIPS/eip-7549#mutation-over-gossip -/
theorem decodeGossipAtTopic_beaconAttestation_eq_ok_iff
    -- The digest, subnet and compressed bytes of the message.
    {digest : ForkDigest} {subnet : SubnetID} {data : ByteArray}
    -- The fork of the digest and the three values the decoder returns.
    {selected fork : Base.Fork} {topic : GossipTopic} {payload : ByteArray}
    -- The digest selects a scheduled fork.
    (found : forkOfScheduledDigest config genesisValidatorsRoot digest = .ok selected)
    -- The selected fork is Electra or later, and before PQ.
    (electra : .pectra ≤ selected) (beforePq : selected < .pq)
    -- The cap is at most `2^32 - 1`, the largest length that a Snappy block declares.
    (hcap : config.MAX_PAYLOAD_SIZE.toNat ≤ Networking.Snappy.maxUncompressedLength) :
    -- The decoder returns this triple exactly when all of the following hold.
    decodeGossipAtTopic preset config genesisValidatorsRoot
        (topicString digest (GossipTopic.beaconAttestation subnet).name) data =
      .ok (fork, topic, payload) ↔
      -- The fork is the one that the digest selects.
      fork = selected ∧
      -- The returned topic names the same attestation subnet.
      topic = .beaconAttestation subnet ∧
      -- The subnet number is in range.
      subnet < config.ATTESTATION_SUBNET_COUNT ∧
      -- The compressed bytes fit the worst-case compression of the payload cap.
      data.size ≤ 32 + config.MAX_PAYLOAD_SIZE.toNat + config.MAX_PAYLOAD_SIZE.toNat / 6 ∧
      -- The payload is what these bytes decompress to.
      Networking.Snappy.decompress data = .ok payload ∧
      -- The payload has at most 240 bytes and fits the cap, even if too short to be read.
      payload.size ≤ min 240 config.MAX_PAYLOAD_SIZE.toNat := by
  rw [decodeGossipAtTopic_topicString_eq_ok_iff found,
    Bounds.topicPayloadBound_beaconAttestation_of_electra electra beforePq]
  by_cases below : subnet < config.ATTESTATION_SUBNET_COUNT
  · -- The payload decoder applies the cap again, which leaves the subnet bound unchanged.
    simp [below, Networking.Proofs.Gossip.Payload.decodePayload_eq_ok_iff hcap,
      UInt64.toNat_min]
  · simp [below]

/-- A message that a node serializes at an epoch's fork decodes from the topic of its digest. -/
theorem decodeGossipAtTopic_message {α : Type} [SszType α] [LawfulSszType α] {a : α}
    -- The epoch, its fork digest, the topic and the bytes that the node writes.
    {epoch : Epoch} {digest : ForkDigest} {t : GossipTopic} {data : ByteArray}
    -- The payload cap is at most the largest length that a Snappy block may declare.
    (hcap : config.MAX_PAYLOAD_SIZE.toNat ≤ Networking.Snappy.maxUncompressedLength)
    -- The digests of the chain identify their forks.
    (identify : digestsIdentify config genesisValidatorsRoot = true)
    -- The fork digest of the epoch is `digest`.
    (computed : computeForkDigest config genesisValidatorsRoot epoch = .ok digest)
    -- The epoch is not the far future epoch.
    (scheduled : epoch ≠ FAR_FUTURE_EPOCH)
    -- The fork of the epoch lists the topic, and its message has the SSZ type of `a`.
    (typed : topicMessageDesc preset config (config.consensusForkAtEpoch epoch) t = some
        (SszType.desc α))
    -- The node serializes the message `a` to `data`.
    (wrote : SszType.serialize a = .ok data)
    -- The serialized message is within the payload cap.
    (within : data.size ≤ config.MAX_PAYLOAD_SIZE.toNat)
    -- If the topic has a size limit at the fork of the epoch, the serialized message is within it.
    (hlimit : ∀ limit, t.sizeLimit preset config (config.consensusForkAtEpoch epoch) = some limit →
      data.size ≤ limit.toNat) :
    -- The compressed bytes on the digest's topic decode to the epoch's fork, `t` and `data`.
    decodeGossipAtTopic preset config genesisValidatorsRoot (topicString digest t.name)
        (Networking.Snappy.compress data) = .ok (config.consensusForkAtEpoch epoch, t, data) ∧
      -- The bytes deserialize back to the message `a`.
      SszType.deserialize α data = .ok a := by
  obtain ⟨bound, hb, decoded, read⟩ :=
    Proofs.Gossip.Bounds.decodePayload_message hcap typed wrote within hlimit
  refine ⟨?_, read⟩
  unfold decodeGossipAtTopic
  simp only [parseTopic_topicString_name, Except.mapError, bind, Except.bind,
    forkOfScheduledDigest_computed identify computed scheduled, ofName?_name, hb, decoded, pure,
    Except.pure]

/-- The payload of a decoded message is within the largest size of the type of its topic. -/
theorem size_le_of_decodeGossipAtTopic {topicString : String} {data payload : ByteArray}
    {fork : Base.Fork} {topic : GossipTopic} {shape : Desc}
    (hcap : config.MAX_PAYLOAD_SIZE.toNat ≤ Networking.Snappy.maxUncompressedLength)
    (h : decodeGossipAtTopic preset config genesisValidatorsRoot topicString data =
      .ok (fork, topic, payload))
    (typed : topicMessageDesc preset config fork topic = some shape) :
    ∀ largest, shape.maxSize = some largest → payload.size ≤ largest := by
  obtain ⟨_, _, _, _, -, -, -, -, -, -, hb, hd⟩ := decodeGossipAtTopic_eq_ok h
  exact Proofs.Gossip.Bounds.size_le_of_decodePayload hcap typed hb hd

end EthLib.Consensus.Proofs.Gossip.Decode
