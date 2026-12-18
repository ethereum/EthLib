module

public import EthLib.Consensus.Gossip.Bounds
public import EthLib.Networking.Gossip.Payload
public import EthLib.Serialization.Proofs.Ssz.Type.Equality

/-!
# Electra attestation topic binding

A concrete profile for C-04.01 through C-04.03 of the [libp2p-fv inventory][inventory].

[inventory]: https://github.com/NyxFoundation/libp2p-fv/blob/c31228c2493a2736d1df478b10835c64b9c82d1b/docs/properties/encoding-and-validation.md#c-04
-/

@[expose] public section

namespace EthLib.Consensus.Proofs.Gossip.Libp2pTopic

open Base Networking.Gossip Serialization.Ssz

/-- Failures of topic selection, schema binding, decompression and SSZ decoding stay distinct. -/
inductive Error where
  | topic (error : TopicError)
  | digest
  /-- The name is unknown to the attestation-only profile. -/
  | unknownTopic
  | unavailableTopic
  | schemaMismatch
  | payload (error : PayloadError)
  | ssz (error : Err)
  deriving Repr, DecidableEq

/-- The caller supplies the digest of the selected Electra network and its configuration.

The profile has no fork transition window and accepts only attestation subnet topics. -/
structure Profile where
  preset : Preset
  config : Config
  digest : ForkDigest

/-- Select a listed Electra attestation subnet from a canonical topic string. -/
def select (profile : Profile) (wireTopic : String) : Except Error SubnetID := do
  -- Parse `/eth2/D/N/ssz_snappy`, with the canonical lowercase digest and encoding.
  let (digest, name) ← (parseTopic wireTopic).mapError .topic
  -- The profile accepts exactly its configured digest, with no overlap window.
  if digest ≠ profile.digest then throw .digest
  -- The name must identify an attestation subnet, without a default name or subnet.
  let some (.beaconAttestation subnet) := GossipTopic.ofName? name | throw .unknownTopic
  -- The configured Electra topic table must list that subnet.
  if topicMessageDesc profile.preset profile.config .pectra (.beaconAttestation subnet) = none then
    throw .unavailableTopic
  return subnet

/-- The schema selected by an Electra attestation topic, taken from EthLib's topic table. -/
def schema (profile : Profile) (subnet : SubnetID) : Desc :=
  GossipTopic.messageDesc profile.preset .pectra (.beaconAttestation subnet)

/-- Check the claimed object schema, then decompress and decode with the selected schema.

Success supplies an SSZ object, not a gossip validation result. -/
def decode (profile : Profile) (wireTopic : String) (claimedSchema : Desc) (data : ByteArray) :
    Except Error (SubnetID × SingleAttestation) := do
  -- Selection precedes the schema and payload checks.
  let subnet ← select profile wireTopic
  -- The claimed schema must equal the selected one; it cannot select another decoder.
  if (claimedSchema == schema profile subnet) = false then throw .schemaMismatch
  -- The Electra attestation topic has the SSZ size bound, capped by the network payload limit.
  let bound := (Networking.ReqResp.payloadBounds profile.config.MAX_PAYLOAD_SIZE
    (schema profile subnet)).2
  let bytes ← (decodePayload profile.config.MAX_PAYLOAD_SIZE bound data).mapError .payload
  -- Only the selected single-attestation decoder reads the decompressed bytes.
  let attestation ← (SszType.deserialize SingleAttestation bytes).mapError .ssz
  return (subnet, attestation)

/-- Every selected subnet uses the actual Electra single-attestation schema. -/
theorem schema_eq_singleAttestation (profile : Profile) (subnet : SubnetID) :
    schema profile subnet = SszType.desc SingleAttestation := by
  simp [schema, GossipTopic.messageDesc, show Fork.pectra ≤ .pectra from by decide]

/-- C-04.01: an unknown topic name cannot select a decoder. -/
theorem select_error_of_unknown (profile : Profile) (wireTopic name : String)
    (parsed : parseTopic wireTopic = .ok (profile.digest, name))
    (unknown : GossipTopic.ofName? name = none) :
    select profile wireTopic = .error .unknownTopic := by
  simp [select, parsed, unknown, Except.mapError, bind, Except.bind, throw, throwThe,
    MonadExceptOf.throw]

/-- A malformed topic stops selection before a schema can be chosen. -/
theorem select_error_of_parse (profile : Profile) (wireTopic : String) (error : TopicError)
    (failed : parseTopic wireTopic = .error error) :
    select profile wireTopic = .error (.topic error) := by
  simp [select, failed, Except.mapError, bind, Except.bind]

/-- A digest outside this profile never falls back to its Electra decoder. -/
theorem select_error_of_digest (profile : Profile) (wireTopic name : String) (digest : ForkDigest)
    (parsed : parseTopic wireTopic = .ok (digest, name)) (different : digest ≠ profile.digest) :
    select profile wireTopic = .error .digest := by
  simp [select, parsed, different, Except.mapError, bind, Except.bind, throw, throwThe,
    MonadExceptOf.throw]

/-- Selection preserves the parsed name and checks membership in the Electra topic table. -/
theorem select_eq_ok_iff (profile : Profile) (wireTopic : String) (subnet : SubnetID) :
    select profile wireTopic = .ok subnet ↔
      ∃ name, parseTopic wireTopic = .ok (profile.digest, name) ∧
        GossipTopic.ofName? name = some (.beaconAttestation subnet) ∧
        topicMessageDesc profile.preset profile.config .pectra
          (.beaconAttestation subnet) ≠ none := by
  unfold select
  cases parsed : parseTopic wireTopic with
  | error error => simp [Except.mapError, bind, Except.bind]
  | ok pair =>
    obtain ⟨digest, name⟩ := pair
    by_cases same : digest = profile.digest
    · subst digest
      cases named : GossipTopic.ofName? name with
      | none =>
        simp [Except.mapError, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, named]
      | some topic =>
        cases topic <;> simp_all [Except.mapError, bind, Except.bind, throw, throwThe,
          MonadExceptOf.throw, pure, Except.pure]
        split <;> simp_all
        all_goals intro equal; subst subnet; assumption
    · simp [Except.mapError, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, same]

/-- C-04.03: a mismatched object schema is refused before any payload is decoded. -/
theorem decode_error_of_schema (profile : Profile) (wireTopic : String) (subnet : SubnetID)
    (claimedSchema : Desc) (data : ByteArray)
    (selected : select profile wireTopic = .ok subnet)
    (different : claimedSchema ≠ SszType.desc SingleAttestation) :
    decode profile wireTopic claimedSchema data = .error .schemaMismatch := by
  simp [decode, selected, schema_eq_singleAttestation, different, bind, Except.bind, throw,
    throwThe, MonadExceptOf.throw]

/-- A selection error cannot become a decoded object, for any schema or payload. -/
theorem decode_error_of_select (profile : Profile) (wireTopic : String) (claimedSchema : Desc)
    (data : ByteArray) (error : Error) (failed : select profile wireTopic = .error error) :
    decode profile wireTopic claimedSchema data = .error error := by
  simp [decode, failed, bind, Except.bind]

/-- C-04.02: success uses exactly the selected subnet, schema and EthLib decoders. -/
theorem decode_eq_ok_iff (profile : Profile) (wireTopic : String) (claimedSchema : Desc)
    -- The wire bytes and the result whose provenance is checked.
    (data : ByteArray) (subnet : SubnetID) (attestation : SingleAttestation) :
    -- Decoding succeeds precisely under the following selection and decoding conditions.
    decode profile wireTopic claimedSchema data = .ok (subnet, attestation) ↔
      -- The topic parser and the profile selected this subnet.
      select profile wireTopic = .ok subnet ∧
      -- The claimed schema agrees with the Electra schema.
      claimedSchema = SszType.desc SingleAttestation ∧
      -- The bounded Snappy decoder supplies exactly the bytes given to the SSZ decoder.
      ∃ bytes, decodePayload profile.config.MAX_PAYLOAD_SIZE
          (Networking.ReqResp.payloadBounds profile.config.MAX_PAYLOAD_SIZE
            (SszType.desc SingleAttestation)).2 data = .ok bytes ∧
        -- The actual EthLib SSZ decoder returns this object.
        SszType.deserialize SingleAttestation bytes = .ok attestation := by
  classical
  unfold decode
  simp only [schema_eq_singleAttestation]
  cases selected : select profile wireTopic with
  | error error => simp [bind, Except.bind]
  | ok found =>
    by_cases same : claimedSchema = SszType.desc SingleAttestation
    · simp only [same, beq_self_eq_true, Bool.true_eq_false, ite_false, bind, Except.bind]
      cases payload : decodePayload profile.config.MAX_PAYLOAD_SIZE
          (Networking.ReqResp.payloadBounds profile.config.MAX_PAYLOAD_SIZE
            (SszType.desc SingleAttestation)).2 data with
      | error error => simp [Except.mapError]
      | ok bytes =>
        cases decoded : SszType.deserialize SingleAttestation bytes <;>
          simp [decoded, Except.mapError, pure, Except.pure]
    · simp [same, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

end EthLib.Consensus.Proofs.Gossip.Libp2pTopic
