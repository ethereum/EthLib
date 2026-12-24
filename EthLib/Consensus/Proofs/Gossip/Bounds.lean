module

public import EthLib.Consensus.Gossip.Bounds
public import EthLib.Consensus.Proofs.Gossip.Topics
public import EthLib.Networking.Proofs.Gossip.Payload
public import EthLib.Networking.Proofs.ReqResp.Bounds
public import EthLib.Serialization.Proofs.Ssz.Typed.Class
import Batteries.Data.UInt

/-!
# `Consensus.Proofs.Gossip.Bounds`

The payload of a gossip message is bounded by the largest size of its topic's type.

From Gloas, a size limit of its topic bounds it too.
-/

@[expose] public section

namespace EthLib.Consensus.Proofs.Gossip.Bounds

open EthLib.Consensus
open EthLib.Networking.ReqResp (payloadBounds)
open EthLib.Networking.Proofs.ReqResp.Bounds
open EthLib.Serialization.Ssz

variable {preset : Preset} {config : Config} {fork : Base.Fork} {topic : GossipTopic}

/-- Before Gloas, no topic has a size limit. -/
theorem sizeLimit_of_lt_gloas (early : ¬ .glamsterdam ≤ fork) :
    topic.sizeLimit preset config fork = none := by
  cases topic <;> simp [GossipTopic.sizeLimit.eq_def, early]

/-- Only the topic of data column sidecars has a size limit, from Gloas. -/
theorem sizeLimit_ne_none_iff :
    topic.sizeLimit preset config fork ≠ none ↔
      .glamsterdam ≤ fork ∧ ∃ subnet, topic = .dataColumnSidecar subnet := by
  cases topic <;> by_cases gloas : .glamsterdam ≤ fork <;>
    simp [GossipTopic.sizeLimit.eq_def, gloas]

/-- From Gloas, the size limit of a data column sidecar topic is the largest size of a sidecar. -/
theorem sizeLimit_dataColumnSidecar {subnet : Networking.Gossip.SubnetID}
    (gloas : .glamsterdam ≤ fork) :
    (GossipTopic.dataColumnSidecar subnet).sizeLimit preset config fork =
      some (computeMaxDataColumnSidecarSize preset config) := by
  simp [GossipTopic.sizeLimit.eq_def, gloas]

/-- The bound of a topic without a size limit is the bound of its type.

That is the largest payload length of the type, held to the cap. -/
theorem topicPayloadBound_eq {shape : Desc}
    (h : topicMessageDesc preset config fork topic = some shape)
    (unlimited : topic.sizeLimit preset config fork = none) :
    topicPayloadBound preset config fork topic = some
        (payloadBounds config.MAX_PAYLOAD_SIZE shape).maxLength := by
  simp [topicPayloadBound, h, unlimited]

/-- The bound of a topic with a size limit is the lower of the limit and the bound of its type. -/
theorem topicPayloadBound_eq_min {shape : Desc} {limit : UInt64}
    (h : topicMessageDesc preset config fork topic = some shape)
    (limited : topic.sizeLimit preset config fork = some limit) :
    topicPayloadBound preset config fork topic =
      some (min (payloadBounds config.MAX_PAYLOAD_SIZE shape).maxLength limit) := by
  simp [topicPayloadBound, h, limited]

/-- The bound of a topic is the payload bound of a type with the same largest size.

That holds without a size limit, or with a limit that is the largest size of the other type. -/
private theorem topicPayloadBound_of_maxSize {shape other : Desc}
    (h : topicMessageDesc preset config fork topic = some shape)
    (same : (topic.sizeLimit preset config fork).elim (shape.maxSize == other.maxSize)
      (fun limit => other.maxSize == some limit.toNat &&
        decide (limit.toNat ≤ shape.maxSize.getD limit.toNat)) = true) :
    topicPayloadBound preset config fork topic = some
        (payloadBounds config.MAX_PAYLOAD_SIZE other).maxLength := by
  have := config.MAX_PAYLOAD_SIZE.toNat_lt
  cases hl : topic.sizeLimit preset config fork with
  | none =>
    rw [hl] at same
    simp only [Option.elim, beq_iff_eq] at same
    rw [topicPayloadBound_eq h hl]
    simp [payloadBounds, same]
  | some limit =>
    rw [hl] at same
    simp only [Option.elim, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at same
    obtain ⟨hother, hle⟩ := same
    rw [topicPayloadBound_eq_min h hl, Option.some.injEq]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_min, toNat_payloadBounds_snd, toNat_payloadBounds_snd, hother,
      Option.getD_some]
    have := limit.toNat_lt
    cases hm : shape.maxSize with
    | none => simp only [Option.getD_none]; omega
    | some m => rw [hm, Option.getD_some] at hle; simp only [Option.getD_some]; omega

/-- From Electra, aggregates, attestations and attester slashings keep their bounds at Electra.

Those are the bounds of their types at Electra.

From Gloas, the size limits of aggregates and attester slashings are their largest Electra sizes.

This holds for the mainnet and minimal presets.

The fork is before PQ, whose topics differ. -/
theorem topicPayloadBound_eq_pectra (named : preset = .mainnet ∨ preset = .minimal)
    (electra : .pectra ≤ fork) (beforePq : fork < .pq)
    (attesting : topic = .beaconAggregateAndProof ∨ (∃ subnet, topic = .beaconAttestation subnet) ∨
      topic = .attesterSlashing) :
    topicPayloadBound preset config fork topic =
      (topicMessageDesc preset config .pectra topic).map fun shape =>
        (payloadBounds config.MAX_PAYLOAD_SIZE shape).maxLength := by
  -- These topics are listed at every fork, so only their types and size limits can differ.
  have notPq : ¬ (.pq ≤ fork) := Nat.not_le_of_lt beforePq
  have subnets : config.attestationSubnetCount fork = config.attestationSubnetCount .pectra := by
    simp +decide [Config.attestationSubnetCount, notPq]
  have listed : topic ∈ config.gossipTopics fork ↔ topic ∈ config.gossipTopics .pectra := by
    rcases attesting with rfl | ⟨subnet, rfl⟩ | rfl <;>
      simp [Config.gossipTopics, subnetTopics, GossipTopic.gloasTopics, subnets]
  -- Their size limits do not read the configuration.
  have sizeLimit_eq : ∀ fork, topic.sizeLimit preset config fork =
      topic.sizeLimit preset Config.mainnet fork := by
    rcases attesting with rfl | ⟨subnet, rfl⟩ | rfl <;> intro <;> rfl
  by_cases member : topic ∈ config.gossipTopics .pectra
  · have atPectra : topicMessageDesc preset config .pectra topic =
        some (topic.messageDesc preset .pectra) := by
      simp [topicMessageDesc, member]
    have atFork : topicMessageDesc preset config fork topic = some
        (topic.messageDesc preset fork) := by
      simp [topicMessageDesc, listed.mpr member]
    rw [atPectra, Option.map_some]
    -- The bound depends on the cap only through the largest sizes, which are closed terms.
    apply topicPayloadBound_of_maxSize atFork
    rw [sizeLimit_eq]
    rcases attesting with rfl | ⟨subnet, rfl⟩ | rfl
    · rcases named with rfl | rfl <;> cases fork <;>
        first | exact absurd electra (by decide) | exact absurd beforePq (by decide) |
          decide +kernel
    · -- From Electra, an attestation subnet carries a single attestation, with no size limit.
      have single : ∀ fork, .pectra ≤ fork → (GossipTopic.beaconAttestation subnet).messageDesc
          preset fork = SszType.desc (SingleAttestation fork) := fun _ later => ite_eq_left later
      -- Before PQ its signature is BLS, as at Electra.
      have sameDesc : SszType.desc (SingleAttestation fork) =
          SszType.desc (SingleAttestation .pectra) := by
        have pectraBefore : Base.Fork.pectra < .pq := by decide
        have pectraNotPq : ¬Base.Fork.pq ≤ .pectra := by decide
        simp [SszType.desc, SszFields.descs, beforePq, notPq, pectraBefore, pectraNotPq]
      rw [single fork electra, single .pectra (by decide), sameDesc,
        show (GossipTopic.beaconAttestation subnet).sizeLimit preset Config.mainnet fork = none
          from rfl]
      exact beq_self_eq_true _
    · rcases named with rfl | rfl <;> cases fork <;>
        first | exact absurd electra (by decide) | exact absurd beforePq (by decide) |
          decide +kernel
  · simp [topicPayloadBound, topicMessageDesc, member, mt listed.mp member]

/-- From Electra, an attestation subnet in range has the capped size of a `SingleAttestation`.

A subnet out of range has no bound.

The fork is before PQ, whose attestations carry another signature. -/
theorem topicPayloadBound_beaconAttestation_of_electra {subnet : Networking.Gossip.SubnetID}
    (electra : .pectra ≤ fork) (beforePq : fork < .pq) :
    topicPayloadBound preset config fork (.beaconAttestation subnet) =
      if subnet < config.ATTESTATION_SUBNET_COUNT then some (min 240 config.MAX_PAYLOAD_SIZE)
      else none := by
  -- Before PQ the subnets are the earlier ones, and the signature is BLS, as at Electra.
  have notPq : ¬ (.pq ≤ fork) := Nat.not_le_of_lt beforePq
  have count : config.attestationSubnetCount fork = config.ATTESTATION_SUBNET_COUNT := by
    simp [Config.attestationSubnetCount, notPq]
  have sameDesc : SszType.desc (SingleAttestation fork) =
      SszType.desc (SingleAttestation .pectra) := by
    have pectraBefore : Base.Fork.pectra < .pq := by decide
    have pectraNotPq : ¬Base.Fork.pq ≤ .pectra := by decide
    simp [SszType.desc, SszFields.descs, beforePq, notPq, pectraBefore, pectraNotPq]
  by_cases below : subnet < config.ATTESTATION_SUBNET_COUNT
  · have single : topicMessageDesc preset config fork (.beaconAttestation subnet) =
        some (SszType.desc (SingleAttestation fork)) := by
      simp [topicMessageDesc, Topics.beaconAttestation_mem_gossipTopics_iff.mpr (count ▸ below),
        GossipTopic.messageDesc, electra]
    -- The topic has no further size limit, even from Gloas.
    rw [ite_eq_left below, topicPayloadBound_eq single rfl, Option.some.injEq]
    apply UInt64.toNat_inj.mp
    -- Two 8-byte indices, 128 bytes of attestation data and a 96-byte signature.
    have size : (SszType.desc (SingleAttestation fork)).maxSize = some 240 := by
      rw [sameDesc]
      rfl
    rw [toNat_payloadBounds_snd, size, Option.getD_some, UInt64.toNat_min]
    rfl
  · have absent : .beaconAttestation subnet ∉ config.gossipTopics fork :=
      mt Topics.beaconAttestation_mem_gossipTopics_iff.mp (count ▸ below)
    simp [topicPayloadBound, topicMessageDesc, absent, below]

/-- A payload that the gossip decoder accepts at its topic's bound is within the largest size. -/
theorem size_le_of_decodePayload {shape : Desc} {bound : UInt64} {data payload : ByteArray}
    (hcap : config.MAX_PAYLOAD_SIZE.toNat ≤ Networking.Snappy.maxUncompressedLength)
    (h : topicMessageDesc preset config fork topic = some shape)
    (hb : topicPayloadBound preset config fork topic = some bound)
    (hd : Networking.Gossip.decodePayload config.MAX_PAYLOAD_SIZE bound data = .ok payload) :
    ∀ largest, shape.maxSize = some largest → payload.size ≤ largest := by
  intro largest hm
  -- A size limit only lowers the bound, so the bound is within that of the type.
  have hle : bound ≤ (payloadBounds config.MAX_PAYLOAD_SIZE shape).maxLength := by
    cases hl : topic.sizeLimit preset config fork with
    | none =>
      rw [topicPayloadBound_eq h hl, Option.some.injEq] at hb
      subst hb
      exact UInt64.le_refl _
    | some limit =>
      rw [topicPayloadBound_eq_min h hl, Option.some.injEq] at hb
      subst hb
      exact Std.min_le_left
  have := (Networking.Proofs.Gossip.Payload.decodePayload_eq_ok_iff hcap |>.mp hd).2.2
  have hmin : (min bound config.MAX_PAYLOAD_SIZE).toNat ≤
      (payloadBounds config.MAX_PAYLOAD_SIZE shape).maxLength.toNat :=
    UInt64.le_iff_toNat_le.mp (UInt64.le_trans Std.min_le_left hle)
  rw [toNat_payloadBounds_snd, hm, Option.getD_some] at hmin
  omega

/-- A payload that the gossip decoder accepts at the bound of a topic is within its size limit. -/
theorem size_le_sizeLimit_of_decodePayload {limit bound : UInt64} {data payload : ByteArray}
    (hcap : config.MAX_PAYLOAD_SIZE.toNat ≤ Networking.Snappy.maxUncompressedLength)
    (limited : topic.sizeLimit preset config fork = some limit)
    (hb : topicPayloadBound preset config fork topic = some bound)
    (hd : Networking.Gossip.decodePayload config.MAX_PAYLOAD_SIZE bound data = .ok payload) :
    payload.size ≤ limit.toNat := by
  obtain ⟨shape, h, -⟩ := Option.map_eq_some_iff.mp hb
  rw [topicPayloadBound_eq_min h limited, Option.some.injEq] at hb
  subst hb
  have := (Networking.Proofs.Gossip.Payload.decodePayload_eq_ok_iff hcap |>.mp hd).2.2
  -- The decoder holds the bound to the cap, and the bound is at most the limit.
  have hmin : (min (min (payloadBounds config.MAX_PAYLOAD_SIZE shape).maxLength limit)
      config.MAX_PAYLOAD_SIZE).toNat ≤ limit.toNat :=
    UInt64.le_iff_toNat_le.mp (UInt64.le_trans Std.min_le_left Std.min_le_right)
  omega

/-- A message that a node serializes passes the gossip decoder once compressed, and reads back. -/
theorem decodePayload_message {α : Type} [SszType α] [LawfulSszType α] {a : α}
    -- The bytes that the node writes.
    {data : ByteArray}
    -- The payload cap is at most the largest length that a Snappy block may declare.
    (hcap : config.MAX_PAYLOAD_SIZE.toNat ≤ Networking.Snappy.maxUncompressedLength)
    -- The fork lists the topic, and its message has the SSZ type of `a`.
    (h : topicMessageDesc preset config fork topic = some (SszType.desc α))
    -- The node serializes the message `a` to `data`.
    (wrote : SszType.serialize a = .ok data)
    -- The serialized message is within the payload cap.
    (within : data.size ≤ config.MAX_PAYLOAD_SIZE.toNat)
    -- If the topic has a size limit, the serialized message is within it.
    (hlimit : ∀ limit, topic.sizeLimit preset config fork = some limit → data.size ≤ limit.toNat) :
    -- The topic has a payload bound `bound`.
    ∃ bound, topicPayloadBound preset config fork topic = some bound ∧
      -- At that bound, the decoder accepts the compressed bytes and returns `data`.
      Networking.Gossip.decodePayload config.MAX_PAYLOAD_SIZE bound
        (Networking.Snappy.compress data) = .ok data ∧
      -- The bytes deserialize back to the message `a`.
      SszType.deserialize α data = .ok a := by
  have untyped := SszType.serialize_ok_iff.mp wrote
  have hsize : data.size = data.data.size := rfl
  obtain ⟨-, hhigh⟩ := withinBounds_of_serialize (LawfulSszType.fits a) untyped
  -- The length is within the type's largest size and the cap, so within their minimum.
  have hbound :
      data.size ≤ (payloadBounds config.MAX_PAYLOAD_SIZE (SszType.desc α)).maxLength.toNat := by
    rw [toNat_payloadBounds_snd]
    cases hm : (SszType.desc α).maxSize with
    | none => simp only [Option.getD_none, Nat.min_self]; exact within
    | some m =>
      have := hhigh m hm
      simp only [Option.getD_some]
      omega
  -- A size limit of the topic holds the length too, so the bound of the topic admits it.
  obtain ⟨bound, hb, fits⟩ : ∃ bound, topicPayloadBound preset config fork topic = some bound ∧
      data.size ≤ bound.toNat := by
    cases hl : topic.sizeLimit preset config fork with
    | none => exact ⟨_, topicPayloadBound_eq h hl, hbound⟩
    | some limit =>
      have := hlimit limit hl
      refine ⟨_, topicPayloadBound_eq_min h hl, ?_⟩
      rw [UInt64.min_def]
      split <;> omega
  refine ⟨bound, hb, ?_, SszType.deserialize_serialize wrote⟩
  apply (Networking.Proofs.Gossip.Payload.decodePayload_compress_eq_ok_iff hcap).mpr
  rw [UInt64.min_def]
  split <;> omega

end EthLib.Consensus.Proofs.Gossip.Bounds
