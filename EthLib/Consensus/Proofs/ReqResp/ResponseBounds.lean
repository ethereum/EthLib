module

public import EthLib.Base.Proofs.Uint64
public import EthLib.Consensus.Gossip.Bounds
public import EthLib.Consensus.Proofs.DataAvailability.Blob
public import EthLib.Consensus.Proofs.ForkDigest
public import EthLib.Consensus.ReqResp.ResponseBounds
public import EthLib.Consensus.Proofs.ReqResp.Bounds
public import EthLib.Serialization.Proofs.Ssz.Typed.Collections
import Batteries.Data.UInt

/-!
# `Consensus.Proofs.ReqResp.ResponseBounds`

A successful response chunk passes the length check of its protocol, for the fork of the chunk.

From Gloas, a size limit of its protocol bounds it too.

The fork of a chunk is a parameter, which the caller reads from the context bytes.
-/

@[expose] public section

namespace EthLib.Consensus.Proofs.ReqResp.ResponseBounds

open EthLib.Consensus
open EthLib.Networking.ReqResp
open EthLib.Networking.Proofs.ReqResp.Encoding
open EthLib.Networking.Proofs.ReqResp.Bounds
open EthLib.Serialization.Ssz

variable {preset : Preset} {config : Config} {chunkFork : Base.Fork} {id : ProtocolId}

variable {protocol : ReqRespProtocol}

/-- Before Gloas, no protocol has a size limit. -/
theorem sizeLimit_of_lt_gloas (early : ¬ .glamsterdam ≤ chunkFork) :
    protocol.sizeLimit preset config chunkFork = none := by
  cases protocol <;> simp [ReqRespProtocol.sizeLimit, early]

/-- Only data column sidecars have a size limit: by range and by root, from Gloas. -/
theorem sizeLimit_ne_none_iff :
    protocol.sizeLimit preset config chunkFork ≠ none ↔
      .glamsterdam ≤ chunkFork ∧
        (protocol = .dataColumnSidecarsByRange ∨ protocol = .dataColumnSidecarsByRoot) := by
  cases protocol <;> by_cases gloas : .glamsterdam ≤ chunkFork <;>
    simp [ReqRespProtocol.sizeLimit, gloas]

/-- From Gloas, the size limit of the two sidecar protocols is the largest size of a sidecar. -/
theorem sizeLimit_dataColumnSidecars
    (named : protocol = .dataColumnSidecarsByRange ∨ protocol = .dataColumnSidecarsByRoot)
    (gloas : .glamsterdam ≤ chunkFork) :
    protocol.sizeLimit preset config chunkFork =
      some (computeMaxDataColumnSidecarSize preset config) := by
  rcases named with rfl | rfl <;> simp [ReqRespProtocol.sizeLimit, gloas]

/-- The bounds of a chunk of a protocol without a size limit are the payload bounds of its type. -/
theorem responseBounds_eq {shape : Desc}
    (h : responseDesc preset config chunkFork id = some shape)
    (unlimited : id.protocol.sizeLimit preset config chunkFork = none) :
    responseBounds preset config chunkFork id =
      some (payloadBounds config.MAX_PAYLOAD_SIZE shape) := by
  simp [responseBounds, h, unlimited]

/-- With a size limit, the largest length of a chunk is the lower of the limit and that of its type.

Its smallest length is that of its type. -/
theorem responseBounds_eq_min {shape : Desc} {limit : UInt64}
    (h : responseDesc preset config chunkFork id = some shape)
    (limited : id.protocol.sizeLimit preset config chunkFork = some limit) :
    responseBounds preset config chunkFork id =
      some
        { minLength := (payloadBounds config.MAX_PAYLOAD_SIZE shape).minLength
          maxLength := min (payloadBounds config.MAX_PAYLOAD_SIZE shape).maxLength limit } := by
  simp [responseBounds, h, limited]

/-- The payload of a chunk is a payload that decodes at the bounds of its code.

A success reads the bounds of the chunk, and an error those of an error message. -/
private theorem decodePayload_of_decodeResponseChunk_code {contextBytes : Nat}
    {typeBounds : LengthBounds} {bs : ByteArray} {chunk : ResponseChunk}
    -- The chunk decoder accepts the bytes at the bounds `typeBounds`, and gives the chunk.
    (h : decodeResponseChunk config.MAX_PAYLOAD_SIZE contextBytes typeBounds bs = .ok chunk) :
    -- Some payload bytes decode to the payload, at the bounds that the code selects.
    ∃ rest : ByteArray, decodePayload config.MAX_PAYLOAD_SIZE
      (if chunk.code = .success then typeBounds else errorMessageBounds) rest =
        .ok chunk.payload := by
  obtain ⟨-, -, rest, -, hd⟩ := decodeResponseChunk_eq_ok_iff.mp h
  exact ⟨rest, hd⟩

/-- The payload of a successful chunk is a payload that decodes at the bounds of the chunk. -/
theorem decodePayload_of_decodeResponseChunk {contextBytes : Nat} {typeBounds : LengthBounds}
    {bs : ByteArray} {chunk : ResponseChunk}
    (h : decodeResponseChunk config.MAX_PAYLOAD_SIZE contextBytes typeBounds bs = .ok chunk)
    (hs : chunk.code = .success) :
    ∃ rest : ByteArray,
      decodePayload config.MAX_PAYLOAD_SIZE typeBounds rest = .ok chunk.payload := by
  obtain ⟨rest, hp⟩ := decodePayload_of_decodeResponseChunk_code h
  rw [ite_eq_left_of_eq_true _ _ (eq_true hs)] at hp
  exact ⟨rest, hp⟩

/-- A successful chunk that decodes at the bounds of its protocol is within its type's bounds. -/
theorem withinBounds_of_decodeResponseChunk {shape : Desc} {contextBytes : Nat}
    {typeBounds : LengthBounds} {bs : ByteArray} {chunk : ResponseChunk}
    -- The payload cap of the network is below `2^63`.
    (hcap : config.MAX_PAYLOAD_SIZE.toNat < 2 ^ 63)
    -- At the fork of the chunk, the protocol responds with values of the type `shape`.
    (h : responseDesc preset config chunkFork id = some shape)
    -- At that fork, the protocol has bounds `typeBounds` on a response.
    (hb : responseBounds preset config chunkFork id = some typeBounds)
    -- The chunk decoder accepts the bytes at those bounds, and gives the chunk.
    (hd : decodeResponseChunk config.MAX_PAYLOAD_SIZE contextBytes typeBounds bs = .ok chunk)
    -- The chunk is a success.
    (hs : chunk.code = .success) :
    -- The payload is at least the smallest size of the type.
    shape.minSize ≤ chunk.payload.size ∧
      -- The payload is at most the largest size of the type, if it has one.
      ∀ bound, shape.maxSize = some bound → chunk.payload.size ≤ bound := by
  -- A size limit only lowers the largest length, so the bounds are within those of the type.
  have bounds : typeBounds.minLength = (payloadBounds config.MAX_PAYLOAD_SIZE shape).minLength ∧
      typeBounds.maxLength ≤ (payloadBounds config.MAX_PAYLOAD_SIZE shape).maxLength := by
    cases hl : id.protocol.sizeLimit preset config chunkFork with
    | none =>
      rw [responseBounds_eq h hl, Option.some.injEq] at hb
      rw [← hb]
      exact ⟨rfl, UInt64.le_refl _⟩
    | some limit =>
      rw [responseBounds_eq_min h hl, Option.some.injEq] at hb
      rw [← hb]
      exact ⟨rfl, Std.min_le_left⟩
  obtain ⟨same, within⟩ := bounds
  obtain ⟨rest, hp⟩ := decodePayload_of_decodeResponseChunk hd hs
  obtain ⟨high, low, framed⟩ := (decodePayload_eq_ok_iff hcap).mp hp
  -- The payload also decodes at the bounds of the type, whose largest length is not lower.
  have widened : decodePayload config.MAX_PAYLOAD_SIZE
      (payloadBounds config.MAX_PAYLOAD_SIZE shape) rest = .ok chunk.payload := by
    refine (decodePayload_eq_ok_iff hcap).mpr ⟨?_, same ▸ low, framed⟩
    have toHigh :
        (min typeBounds.maxLength config.MAX_PAYLOAD_SIZE).toNat ≤ typeBounds.maxLength.toNat :=
      UInt64.le_iff_toNat_le.mp Std.min_le_left
    have toCap : (min typeBounds.maxLength config.MAX_PAYLOAD_SIZE).toNat ≤
        config.MAX_PAYLOAD_SIZE.toNat :=
      UInt64.le_iff_toNat_le.mp Std.min_le_right
    have := UInt64.le_iff_toNat_le.mp within
    rw [UInt64.min_def]
    split <;> omega
  exact withinBounds_of_decodePayload hcap widened

/-- A successful chunk that decodes at the bounds of its protocol is within its size limit. -/
theorem size_le_sizeLimit_of_decodeResponseChunk {limit : UInt64} {typeBounds : LengthBounds}
    {contextBytes : Nat} {bs : ByteArray} {chunk : ResponseChunk}
    -- The payload cap of the network is below `2^63`.
    (hcap : config.MAX_PAYLOAD_SIZE.toNat < 2 ^ 63)
    -- At the fork of the chunk, the protocol has the size limit `limit`.
    (limited : id.protocol.sizeLimit preset config chunkFork = some limit)
    -- At that fork, the protocol has bounds `typeBounds` on a response.
    (hb : responseBounds preset config chunkFork id = some typeBounds)
    -- The chunk decoder accepts the bytes at those bounds, and gives the chunk.
    (hd : decodeResponseChunk config.MAX_PAYLOAD_SIZE contextBytes typeBounds bs = .ok chunk)
    -- The chunk is a success.
    (hs : chunk.code = .success) :
    -- The payload is within the size limit.
    chunk.payload.size ≤ limit.toNat := by
  obtain ⟨shape, h, -⟩ := Option.map_eq_some_iff.mp hb
  rw [responseBounds_eq_min h limited, Option.some.injEq] at hb
  have hmax :
      typeBounds.maxLength = min (payloadBounds config.MAX_PAYLOAD_SIZE shape).maxLength limit := by
    rw [← hb]
  obtain ⟨rest, hp⟩ := decodePayload_of_decodeResponseChunk hd hs
  have := ((decodePayload_eq_ok_iff hcap).mp hp).1
  -- The decoder holds the bound to the cap, and the bound is at most the limit.
  have hmin : (min typeBounds.maxLength config.MAX_PAYLOAD_SIZE).toNat ≤ limit.toNat := by
    rw [hmax]
    exact UInt64.le_iff_toNat_le.mp (UInt64.le_trans Std.min_le_left Std.min_le_right)
  omega

/-- A response value that a server serializes, within the cap, makes a chunk. -/
theorem decodeResponseChunk_response {α : Type} [SszType α] [LawfulSszType α] {a : α}
    {data context : ByteArray} {contextBytes : Nat}
    -- The payload cap of the network is below `2^63`.
    (hcap : config.MAX_PAYLOAD_SIZE.toNat < 2 ^ 63)
    -- At the fork of the chunk, the protocol responds with values of the type `α`.
    (h : responseDesc preset config chunkFork id = some (SszType.desc α))
    -- The value `a` serializes to the bytes `data`.
    (wrote : SszType.serialize a = .ok data)
    -- The bytes fit the payload cap of the network.
    (within : data.size ≤ config.MAX_PAYLOAD_SIZE.toNat)
    -- The bytes fit the size limit of the protocol, if the protocol has one.
    (hlimit : ∀ limit, id.protocol.sizeLimit preset config chunkFork = some limit →
      data.size ≤ limit.toNat)
    -- The context bytes have the length that the decoder reads.
    (hctx : context.size = contextBytes) :
    -- At the fork of the chunk, the protocol has bounds `typeBounds` on a response.
    ∃ typeBounds, responseBounds preset config chunkFork id = some typeBounds ∧
      -- The chunk of the encoder, which may compress the payload, decodes at those bounds.
      decodeResponseChunk config.MAX_PAYLOAD_SIZE contextBytes typeBounds
        (encodeResponseChunk { code := .success, context, payload := data }) =
        .ok { code := .success, context, payload := data } ∧
      -- The payload reads back as the value.
      SszType.deserialize α data = .ok a := by
  have untyped := SszType.serialize_ok_iff.mp wrote
  have hsize : data.size = data.data.size := rfl
  obtain ⟨hlow, hhigh⟩ := withinBounds_of_serialize (LawfulSszType.fits a) untyped
  -- The length is within the largest size of the type and the cap, so within their minimum.
  have hbound :
      data.size ≤ (payloadBounds config.MAX_PAYLOAD_SIZE (SszType.desc α)).maxLength.toNat := by
    rw [toNat_payloadBounds_snd]
    cases hm : (SszType.desc α).maxSize with
    | none => simp only [Option.getD_none, Nat.min_self]; exact within
    | some m =>
      have := hhigh m hm
      simp only [Option.getD_some]
      omega
  -- A size limit of the protocol holds the length too, so the bounds of the chunk admit it.
  obtain ⟨hi, hb, fits⟩ : ∃ hi, responseBounds preset config chunkFork id =
      some
        { minLength := (payloadBounds config.MAX_PAYLOAD_SIZE (SszType.desc α)).minLength
          maxLength := hi } ∧
        data.size ≤ hi.toNat := by
    cases hl : id.protocol.sizeLimit preset config chunkFork with
    | none => exact ⟨_, responseBounds_eq h hl, hbound⟩
    | some limit =>
      have := hlimit limit hl
      refine ⟨_, responseBounds_eq_min h hl, ?_⟩
      rw [UInt64.min_def]
      split <;> omega
  refine ⟨_, hb, ?_, SszType.deserialize_serialize wrote⟩
  apply decodeResponseChunk_encodeResponseChunk hcap
  · rfl
  · simp [hctx]
  · exact within
  · simp only [↓reduceIte]
    exact fits
  · intro _
    rw [toNat_payloadBounds_fst hcap]
    show _ ≤ data.data.size
    omega

/-- The payload bounds of an error message: none below, and the error cap held to the payload cap.

A chunk decodes an error payload at these bounds, since its decoder also holds it to the cap. -/
theorem payloadBounds_errorMessage :
    payloadBounds config.MAX_PAYLOAD_SIZE (SszType.desc ErrorMessage) =
      { minLength := 0, maxLength := min MAX_ERROR_MESSAGE_SIZE config.MAX_PAYLOAD_SIZE } := by
  have hmin : (SszType.desc ErrorMessage).minSize = 0 := by decide
  have hmax : (SszType.desc ErrorMessage).maxSize = some 256 := by decide
  simp only [payloadBounds, hmin, hmax, Nat.zero_min, Option.getD_some]
  refine congrArg₂ LengthBounds.mk rfl (UInt64.toNat_inj.mp ?_)
  have := config.MAX_PAYLOAD_SIZE.toNat_lt
  rw [UInt64.toNat_min, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]
  rfl

/-- An error chunk that decodes carries an error message: its payload reads back as one.

The message holds the bytes of the payload, whatever they are. -/
theorem deserialize_errorMessage_of_decodeResponseChunk {contextBytes : Nat}
    {typeBounds : LengthBounds} {bs : ByteArray} {chunk : ResponseChunk}
    (hcap : config.MAX_PAYLOAD_SIZE.toNat < 2 ^ 63)
    (h : decodeResponseChunk config.MAX_PAYLOAD_SIZE contextBytes typeBounds bs = .ok chunk)
    (hs : chunk.code ≠ .success) :
    ∃ message : ErrorMessage, SszType.deserialize ErrorMessage chunk.payload = .ok message ∧
      message.data = chunk.payload.data := by
  obtain ⟨rest, hp⟩ := decodePayload_of_decodeResponseChunk_code h
  rw [ite_eq_right_of_eq_false _ _ (eq_false hs)] at hp
  have hsize : chunk.payload.size ≤ 256 := by
    have bound := ((decodePayload_eq_ok_iff hcap).mp hp).1
    have cap : (min errorMessageBounds.maxLength config.MAX_PAYLOAD_SIZE).toNat ≤ 256 :=
      UInt64.le_iff_toNat_le.mp (Std.min_le_left (b := config.MAX_PAYLOAD_SIZE))
    omega
  refine ⟨⟨chunk.payload.data, hsize⟩, SszList.deserialize_uint8_eq_ok_iff.mpr ⟨?_, rfl⟩, rfl⟩
  have : 2 ^ (8 * bytesPerOffset) = 4294967296 := rfl
  omega

/-- On a chain whose digests identify the forks, the receiver reads a chunk at the right type. -/
theorem decodeResponseChunk_firstEpochOfDigest {α : Type} [SszType α] [LawfulSszType α] {a : α}
    {data : ByteArray} {genesisValidatorsRoot : Root} {epoch : Epoch} {digest : ForkDigest}
    -- The payload cap of the network is below `2^63`.
    (hcap : config.MAX_PAYLOAD_SIZE.toNat < 2 ^ 63)
    -- The search reads the right fork back from the digest of each epoch at which it can change.
    (identify : digestsIdentify config genesisValidatorsRoot = true)
    -- The fork digest of the sender's epoch is `digest`, which the chunk carries as context bytes.
    (computed : computeForkDigest config genesisValidatorsRoot epoch = .ok digest)
    -- At the fork of that epoch, the protocol responds with values of the type `α`.
    (h : responseDesc preset config (config.consensusForkAtEpoch epoch) id = some (SszType.desc α))
    -- The sender serializes the value `a` to the bytes `data`.
    (wrote : SszType.serialize a = .ok data)
    -- The bytes fit the payload cap of the network.
    (within : data.size ≤ config.MAX_PAYLOAD_SIZE.toNat)
    -- The bytes fit the size limit of the protocol at that fork, if the protocol has one.
    (hlimit : ∀ limit, id.protocol.sizeLimit preset config (config.consensusForkAtEpoch epoch) =
      some limit → data.size ≤ limit.toNat) :
    -- The search finds an epoch `start` for that digest.
    ∃ start typeBounds, firstEpochOfDigest config genesisValidatorsRoot digest = some start ∧
      -- The fork of `start` is the fork of the sender's epoch.
      config.consensusForkAtEpoch start = config.consensusForkAtEpoch epoch ∧
      -- At that fork, the protocol has bounds `typeBounds` on a response.
      responseBounds preset config (config.consensusForkAtEpoch start) id = some typeBounds ∧
      -- At those bounds, the chunk decodes with the same context bytes and payload.
      decodeResponseChunk config.MAX_PAYLOAD_SIZE 4 typeBounds
        (encodeResponseChunk { code := .success, context := ⟨digest.toArray⟩, payload := data }) =
        .ok { code := .success, context := ⟨digest.toArray⟩, payload := data } ∧
      -- The payload reads back as the value.
      SszType.deserialize α data = .ok a := by
  obtain ⟨start, found⟩ := Option.isSome_iff_exists.mp (firstEpochOfDigest_isSome computed)
  have recovers := firstEpochOfDigest_recovers identify computed
  rw [found] at recovers
  have same : config.consensusForkAtEpoch start
    = config.consensusForkAtEpoch epoch := by simpa using recovers
  obtain ⟨typeBounds, bounds, decoded, read⟩ :=
    decodeResponseChunk_response (contextBytes := 4) (context := ⟨digest.toArray⟩) hcap h wrote
      within hlimit (by simp [ByteArray.size])
  exact ⟨start, typeBounds, found, same, same ▸ bounds, decoded, read⟩

/-- A protocol that serves the object of a gossip topic sends the message of that topic. -/
theorem responseDesc_eq_messageDesc {topic : GossipTopic}
    -- The protocol serves the object of the topic, in one of these cases.
    (serves :
      -- Blocks by range and by root at every version but 1, and blocks by head, serve blocks.
      ((id.protocol = .beaconBlocksByRange ∨ id.protocol = .beaconBlocksByRoot) ∧ id.version ≠ 1 ∨
          id.protocol = .beaconBlocksByHead) ∧ topic = .beaconBlock ∨
        -- Light client finality updates serve the updates of their topic.
        id.protocol = .lightClientFinalityUpdate ∧ topic = .lightClientFinalityUpdate ∨
        -- Light client optimistic updates serve the updates of their topic.
        id.protocol = .lightClientOptimisticUpdate ∧ topic = .lightClientOptimisticUpdate ∨
        -- Blob sidecars by range and by root serve the sidecars of every blob subnet topic.
        (id.protocol = .blobSidecarsByRange ∨ id.protocol = .blobSidecarsByRoot) ∧
          (∃ subnet, topic = .blobSidecar subnet) ∨
        -- Data column sidecars by range and by root serve those of every column subnet topic.
        (id.protocol = .dataColumnSidecarsByRange ∨ id.protocol = .dataColumnSidecarsByRoot) ∧
          (∃ subnet, topic = .dataColumnSidecar subnet) ∨
        -- Payload envelopes by range and by root serve payloads.
        (id.protocol = .executionPayloadEnvelopesByRange ∨
            id.protocol = .executionPayloadEnvelopesByRoot) ∧ topic = .executionPayload) :
    -- The protocol responds with the message type of the topic at the fork of the chunk.
    responseDesc preset config chunkFork id = some (topic.messageDesc preset chunkFork) ∧
      -- The protocol has the size limit of the topic at that fork.
      id.protocol.sizeLimit preset config chunkFork = topic.sizeLimit preset config chunkFork := by
  obtain ⟨protocol, version⟩ := id
  simp only at serves ⊢
  rcases serves with ⟨⟨named, later⟩ | rfl, rfl⟩ | rest
  · rcases named with rfl | rfl <;>
      simp only [responseDesc, GossipTopic.messageDesc] <;>
      rw [ite_eq_right_of_eq_false _ _ (eq_false later)] <;>
      simp [ReqRespProtocol.sizeLimit, GossipTopic.sizeLimit.eq_def]
  · simp [responseDesc, GossipTopic.messageDesc, ReqRespProtocol.sizeLimit,
      GossipTopic.sizeLimit.eq_def]
  · rcases rest with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl | rfl, subnet, rfl⟩ |
        ⟨rfl | rfl, subnet, rfl⟩ | ⟨rfl | rfl, rfl⟩ <;>
      simp [responseDesc, GossipTopic.messageDesc, ReqRespProtocol.sizeLimit,
        GossipTopic.sizeLimit.eq_def]

/-- At version 1, blocks by range and by root send a Phase 0 block, whatever the fork of the chunk.

That is the message of the block topic at Phase 0. -/
theorem responseDesc_eq_messageDesc_phase0
    (named : id.protocol = .beaconBlocksByRange ∨ id.protocol = .beaconBlocksByRoot)
    (first : id.version = 1) :
    responseDesc preset config chunkFork id =
      some (GossipTopic.beaconBlock.messageDesc preset .phase0) := by
  obtain ⟨protocol, version⟩ := id
  simp only at named first
  subst first
  rcases named with rfl | rfl <;> simp [responseDesc, GossipTopic.messageDesc]

/-- A chunk with the type and the size limit of a gossip topic has the bound of the topic.

Its largest length is that bound, at a fork that lists the topic. -/
theorem responseBounds_snd_eq_topicPayloadBound {topic : GossipTopic}
    (h : responseDesc preset config chunkFork id = some (topic.messageDesc preset chunkFork))
    (same : id.protocol.sizeLimit preset config chunkFork = topic.sizeLimit preset config chunkFork)
    (listed : topic ∈ config.gossipTopics chunkFork) :
    (responseBounds preset config chunkFork id).map (·.maxLength) =
      topicPayloadBound preset config chunkFork topic := by
  simp only [responseBounds, topicPayloadBound, topicMessageDesc, listed, h, same, ↓reduceIte,
      Option.map_some]
  cases topic.sizeLimit preset config chunkFork <;> rfl


/-- The chunk-length window of the two blob-sidecar protocols, at every version and chunk fork. -/
theorem responseBounds_blobSidecars (preset : Preset) (config : Config) (chunkFork : Base.Fork)
    (version : Nat) {protocol : ReqRespProtocol}
    -- Either of the two blob-sidecar request/response protocols.
    (blobs : protocol = .blobSidecarsByRange ∨ protocol = .blobSidecarsByRoot) :
    -- Both bounds clamp the fixed sidecar width against the configured payload cap.
    responseBounds preset config chunkFork ⟨protocol, version⟩ =
      some { minLength := UInt64.ofNat
               (min (blobSidecarSize preset) (config.MAX_PAYLOAD_SIZE.toNat + 1)),
             maxLength := UInt64.ofNat
               (min (blobSidecarSize preset) config.MAX_PAYLOAD_SIZE.toNat) } := by
  have bounds := Serialization.Ssz.bounds_of_fixedSize _ (blobSidecar_fixedSize preset)
  rcases blobs with rfl | rfl <;>
    simp [responseBounds, responseDesc, ReqRespProtocol.sizeLimit, payloadBounds,
      bounds.1, bounds.2]

/-- When the payload cap covers a blob sidecar, the chunk-length window admits only that width. -/
theorem responseBounds_blobSidecars_of_le (preset : Preset) (config : Config)
    (chunkFork : Base.Fork) (version : Nat) {protocol : ReqRespProtocol}
    -- Either of the two blob-sidecar request/response protocols.
    (blobs : protocol = .blobSidecarsByRange ∨ protocol = .blobSidecarsByRoot)
    -- The configured payload cap is at least the fixed sidecar width.
    (room : blobSidecarSize preset ≤ config.MAX_PAYLOAD_SIZE.toNat) :
    -- The minimum and maximum lengths coincide at the fixed sidecar width.
    responseBounds preset config chunkFork ⟨protocol, version⟩ =
      some { minLength := UInt64.ofNat (blobSidecarSize preset),
             maxLength := UInt64.ofNat (blobSidecarSize preset) } := by
  rw [responseBounds_blobSidecars preset config chunkFork version blobs,
    Nat.min_eq_left (Nat.le_succ_of_le room), Nat.min_eq_left room]

/-- Below a payload cap of the sidecar width, the chunk-length window is empty. -/
theorem responseBounds_blobSidecars_empty (preset : Preset) (config : Config)
    (chunkFork : Base.Fork) (version : Nat) {protocol : ReqRespProtocol}
    -- Either of the two blob-sidecar request/response protocols.
    (blobs : protocol = .blobSidecarsByRange ∨ protocol = .blobSidecarsByRoot)
    -- The fixed sidecar width fits in the 32-bit SSZ offset space.
    (small : blobSidecarSize preset < 2 ^ 32)
    -- The configured payload cap falls strictly below the fixed sidecar width.
    (tight : config.MAX_PAYLOAD_SIZE.toNat < blobSidecarSize preset) :
    -- The protocol returns a bound whose upper limit lies below its lower limit.
    ∃ bounds,
      -- The response bounds exist for the protocol.
      responseBounds preset config chunkFork ⟨protocol, version⟩ = some bounds ∧
      -- No chunk length can satisfy both bounds.
      bounds.maxLength < bounds.minLength := by
  refine ⟨_, responseBounds_blobSidecars preset config chunkFork version blobs, ?_⟩
  have cap : config.MAX_PAYLOAD_SIZE.toNat < 2 ^ 64 := config.MAX_PAYLOAD_SIZE.toNat_lt
  have one : config.MAX_PAYLOAD_SIZE.toNat + 1 < 2 ^ 64 := by omega
  simp only [UInt64.lt_iff_toNat_lt,
    UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (Nat.min_le_right _ _) cap),
    UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (Nat.min_le_right _ _) one)]
  omega

/-- On mainnet, both blob-sidecar protocols admit only the 131,928-byte chunk length. -/
theorem responseBounds_blobSidecars_mainnet (chunkFork : Base.Fork) (version : Nat)
    {protocol : ReqRespProtocol}
    -- Either of the two blob-sidecar request/response protocols.
    (blobs : protocol = .blobSidecarsByRange ∨ protocol = .blobSidecarsByRoot) :
    -- Both bounds equal 131,928 bytes.
    responseBounds Preset.mainnet Config.mainnet chunkFork ⟨protocol, version⟩ =
      some { minLength := 131928, maxLength := 131928 } := by
  rw [responseBounds_blobSidecars Preset.mainnet Config.mainnet chunkFork version blobs]
  rfl

end EthLib.Consensus.Proofs.ReqResp.ResponseBounds
