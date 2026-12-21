module

public import EthLib.Base.Proofs.Uint64
public import EthLib.Consensus.ReqResp.Messages
public import EthLib.Networking.Proofs.Gossip.Topic
public import EthLib.Serialization.Proofs.Ssz.Typed.Collections
public import EthLib.Serialization.Proofs.Ssz.Typed.Container
public import EthLib.Serialization.Proofs.Ssz.Typed.Since
public import EthLib.Serialization.Proofs.Ssz.Type.Legality

/-!
# `Consensus.Proofs.ReqResp.Messages`

Properties of the request and response messages of the consensus layer.
-/

@[expose] public section

namespace EthLib.Consensus.Proofs.ReqResp.Messages

open EthLib.Base
open EthLib.Consensus
open EthLib.Serialization.Ssz
open EthLib.Networking.Gossip
open EthLib.Networking.Proofs.Gossip.Topic

/-- The characters of a protocol ID: the prefix, the name and `/`, the version, the suffix. -/
theorem toList_toString (id : ProtocolId) :
    id.toString.toList = "/eth2/beacon_chain/req/".toList ++
      (((id.protocol.name ++ "/").toList ++ Nat.toDigits 10 id.version) ++
      "/ssz_snappy".toList) := by
  simp [ProtocolId.toString, Nat.toList_repr]

/-- The name of one protocol, followed by `/`, starts the ID body of another only if equal. -/
theorem find?_name (protocol : ReqRespProtocol) (digits : List Char) :
    ReqRespProtocol.all.find? (fun p => (p.name ++ "/").toList.isPrefixOf
      ((protocol.name ++ "/").toList ++ digits)) = some protocol := by
  -- No name, followed by `/`, is a prefix of another name followed by `/`.
  have prefixOf : ∀ p q : ReqRespProtocol, (p.name ++ "/").toList.isPrefixOf
      ((q.name ++ "/").toList ++ digits) = (p == q) := by
    intro p q
    by_cases same : p = q
    · subst same
      simp [List.isPrefixOf_iff_prefix]
    · have apart : (p.name ++ "/").toList.isPrefixOf (q.name ++ "/").toList = false ∧
          (q.name ++ "/").toList.isPrefixOf (p.name ++ "/").toList = false := by
        cases p <;> cases q <;> first | exact absurd rfl same | decide
      rw [beq_false_of_ne same, Bool.eq_false_iff, ne_eq, List.isPrefixOf_iff_prefix]
      intro prefixed
      rcases List.prefix_or_prefix_of_prefix prefixed (List.prefix_append _ _) with left | right
      · rw [← List.isPrefixOf_iff_prefix, apart.1] at left
        cases left
      · rw [← List.isPrefixOf_iff_prefix, apart.2] at right
        cases right
  simp only [prefixOf]
  cases protocol <;> rfl

/-- A protocol ID with a positive version below `2^64` parses back to its protocol and version. -/
theorem parse?_toString (protocol : ReqRespProtocol) {version : Nat} (positive : 0 < version)
    (small : version < 2 ^ 64) :
    ProtocolId.parse? (ProtocolId.toString { protocol, version }) = some { protocol, version } := by
  have back : version.toUInt64.toNat = version := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]
  have nonzero : version.toUInt64 ≠ 0 := by
    intro zero
    have := congrArg UInt64.toNat zero
    rw [back] at this
    simp at this
    omega
  have drop : ((protocol.name ++ "/").toList ++ Nat.toDigits 10 version).drop
      (protocol.name.length + 1) = Nat.toDigits 10 version := by
    rw [List.drop_append_of_le_length (by simp [String.length_toList])]
    simp [String.length_toList]
  have digits : parseSubnetId (Nat.toDigits 10 version) = some version.toUInt64 := by
    have := parseSubnetId_toDigits version.toUInt64
    rwa [back] at this
  rw [ProtocolId.parse?, toList_toString, isPrefixOf?_append]
  simp only [Option.bind_eq_bind, Option.bind_some, isSuffixOf?_append, find?_name, drop, digits,
    nonzero, ite_false, back]

/-- Every protocol ID of a fork parses back to itself. -/
theorem parse?_protocolIds {fork : Fork} {id : ProtocolId} (mem : id ∈ protocolIds fork) :
    ProtocolId.parse? id.toString = some id := by
  have bounds : 0 < id.version ∧ id.version ≤ 4 := by
    unfold protocolIds at mem
    simp only [List.mem_flatMap, List.mem_map] at mem
    obtain ⟨protocol, _, version, member, rfl⟩ := mem
    show 0 < version ∧ version ≤ 4
    cases protocol <;> simp only [ReqRespProtocol.versions] at member <;>
      repeat' (split at member)
    all_goals simp at member
    all_goals omega
  exact parse?_toString id.protocol bounds.1 (by omega)

/-- A protocol ID of a fork is a protocol ID of every later fork before its protocol's removal. -/
theorem mem_protocolIds_of_le {fork later : Fork} (le : fork ≤ later) {id : ProtocolId}
    (kept : ∀ last ∈ id.protocol.removedAt?, later < last)
    (mem : id ∈ protocolIds fork) : id ∈ protocolIds later := by
  unfold protocolIds at mem ⊢
  simp only [List.mem_flatMap, List.mem_map] at mem ⊢
  obtain ⟨protocol, all, version, member, rfl⟩ := mem
  refine ⟨protocol, all, version, ?_, rfl⟩
  have up : ∀ {first : Fork}, first ≤ fork → first ≤ later := fun h => Nat.le_trans h le
  -- A version is listed under the forks from some fork on, which then holds later too.
  --
  -- A removed protocol is listed until its removal, which comes after the later fork.
  cases protocol <;>
    simp only [ReqRespProtocol.removedAt?, Option.mem_def, Option.some.injEq,
      forall_eq', reduceCtorEq, false_imp_iff, implies_true] at kept <;>
    simp only [ReqRespProtocol.versions] at member ⊢ <;>
    (repeat' split at member) <;> (repeat' split)
  all_goals simp_all
  all_goals omega

/-- No fork from the removal of a protocol has an ID of it. -/
theorem not_mem_protocolIds_of_removed {fork last : Fork} {id : ProtocolId}
    (removed : id.protocol.removedAt? = some last) (after : last ≤ fork) :
    id ∉ protocolIds fork := by
  unfold protocolIds
  simp only [List.mem_flatMap, List.mem_map, not_exists, not_and]
  rintro protocol - version member rfl
  -- Only the light client protocols are removed, at PQ, and they list no version from then on.
  cases protocol <;> simp only [ReqRespProtocol.removedAt?, reduceCtorEq,
    Option.some.injEq] at removed <;> subst removed <;>
    simp only [ReqRespProtocol.versions, List.mem_ite_nil_right, List.mem_singleton] at member <;>
    exact Nat.not_lt.mpr after member.1.2

/-- Two protocol IDs of a fork with one string are one ID. -/
theorem toString_injective {fork : Fork} {a b : ProtocolId} (left : a ∈ protocolIds fork)
    (right : b ∈ protocolIds fork) (same : a.toString = b.toString) : a = b := by
  have := parse?_protocolIds left
  rw [same, parse?_protocolIds right] at this
  exact (Option.some.inj this).symm

/-- The metadata of a version is that of the first fork from Phase 0 whose metadata protocol has it.

So version 1 carries the metadata of Phase 0, 2 that of Altair, 3 that of Fulu, and 4 that of PQ.

The Phase 0, Altair and Fulu networking specifications define the first three.

See §GetMetaData v1, v2 and v3. -/
theorem metadataForkOfVersion_eq_some_iff {version : Nat} {fork : Fork} :
    metadataForkOfVersion version = some fork ↔
      .phase0 ≤ fork ∧ version ∈ ReqRespProtocol.metadata.versions fork ∧
        ∀ other, .phase0 ≤ other → version ∈ ReqRespProtocol.metadata.versions other →
          fork ≤ other := by
  constructor
  · intro named
    match version, named with
    | 1, named | 2, named | 3, named | 4, named =>
      simp only [metadataForkOfVersion, Option.some.injEq] at named
      subst named
      refine ⟨by decide, by decide, fun other => ?_⟩
      cases other <;> decide
  · rintro ⟨started, member, first⟩
    have phase0 := first .phase0 (by decide)
    have altair := first .altair (by decide)
    have fulu := first .fusaka (by decide)
    have pq := first .pq (by decide)
    have listed : version = 1 ∨ version = 2 ∨ version = 3 ∨ version = 4 := by
      simp only [ReqRespProtocol.versions] at member
      repeat' split at member
      all_goals simp at member
      all_goals omega
    rcases listed with rfl | rfl | rfl | rfl <;> cases fork <;>
      revert started member phase0 altair fulu pq <;> decide

/-- A goodbye code is recovered from the reason it names. -/
theorem GoodbyeReason.toCode_ofCode (code : UInt64) :
    (GoodbyeReason.ofCode code).toCode = code := by
  unfold GoodbyeReason.ofCode
  repeat' split
  all_goals simp_all [GoodbyeReason.toCode]

/-- The field names of a status are distinct at every fork. -/
theorem Status.names_nodup (fork : Fork) :
    (["fork_digest", "finalized_root", "finalized_epoch", "head_root", "head_slot"] ++
      sinceNames .fusaka fork ["earliest_available_slot"]).Nodup := by
  have all : (["fork_digest", "finalized_root", "finalized_epoch", "head_root", "head_slot",
      "earliest_available_slot"] : List String).Nodup := by decide
  exact all.sublist ((List.Sublist.refl _).append (sinceNames_sublist _))

/-- At every fork, the status is a lawful SSZ container. -/
instance {fork : Fork} : LawfulSszType (Status fork) :=
  .container
    ⟨by by_cases fulu : Fork.fusaka ≤ fork <;> simp [sinceNames, SszFields.descs, fulu],
     by simp,
     Status.names_nodup fork⟩
    (fun _ => rfl) (fun _ => rfl)

/-- The field names of the metadata are distinct at every fork. -/
theorem MetaData.names_nodup (fork : Fork) :
    (["seq_number", "attnets"] ++ duringNames .altair .pq fork ["syncnets"] ++
      sinceNames .fusaka fork ["custody_group_count"]).Nodup := by
  have all : (["seq_number", "attnets", "syncnets", "custody_group_count"] :
      List String).Nodup := by decide
  exact all.sublist (((List.Sublist.refl _).append (duringNames_sublist _)).append
    (sinceNames_sublist _))

instance : NeZero Networking.Enr.SYNC_COMMITTEE_SUBNET_COUNT := ⟨by decide⟩

/-- At every fork, the metadata is a lawful SSZ container, when there is an attestation subnet. -/
instance {config : Config} {fork : Fork} [NeZero config.ATTESTATION_SUBNET_COUNT.toNat] :
    LawfulSszType (MetaData config fork) :=
  .container
    ⟨by
      by_cases altair : Fork.altair ≤ fork <;> by_cases pq : fork < Fork.pq <;>
        by_cases fulu : Fork.fusaka ≤ fork <;>
        simp [sinceNames, duringNames, SszFields.descs, altair, pq, fulu],
     by simp,
     MetaData.names_nodup fork⟩
    (fun _ => rfl) (fun _ => rfl)

-- The requests of the protocols are lawful SSZ containers at every fork.

instance : LawfulSszType BeaconBlocksByRangeRequest :=
  .container (by decide) (fun _ => rfl) (fun _ => rfl)

instance : LawfulSszType LightClientUpdatesByRangeRequest :=
  .container (by decide) (fun _ => rfl) (fun _ => rfl)

instance : LawfulSszType BlobSidecarsByRangeRequest :=
  .container (by decide) (fun _ => rfl) (fun _ => rfl)

instance {preset : Preset} : LawfulSszType (DataColumnSidecarsByRangeRequest preset) :=
  .container ⟨rfl, by simp, by decide⟩ (fun _ => rfl) (fun _ => rfl)

instance : LawfulSszType BeaconBlocksByHeadRequest :=
  .container (by decide) (fun _ => rfl) (fun _ => rfl)

instance : LawfulSszType ExecutionPayloadEnvelopesByRangeRequest :=
  .container (by decide) (fun _ => rfl) (fun _ => rfl)

/-- The fewest epochs over which a node serves blocks, when the checked arithmetic succeeds. -/
theorem computeMinEpochsForBlockRequests_toNat {config : Config} {fork : Fork} {epochs : Epoch}
    -- The checked arithmetic gives the count `epochs`.
    (h : config.computeMinEpochsForBlockRequests fork = .ok epochs) :
    -- The count is the withdrawability delay plus a churn term, with no wrapped sum or product.
    epochs.toNat = config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat +
      -- From Gloas, the churn term is `3 * g * c / (2 * c + 3 * g) / 2` for the two quotients.
      if .glamsterdam ≤ fork then
        3 * config.CHURN_LIMIT_QUOTIENT_GLOAS.toNat *
              config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT.toNat /
            (2 * config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT.toNat +
              3 * config.CHURN_LIMIT_QUOTIENT_GLOAS.toNat) / 2
      -- Before Gloas, the churn term is half the churn limit quotient.
      else config.CHURN_LIMIT_QUOTIENT.toNat / 2 := by
  unfold Config.computeMinEpochsForBlockRequests at h
  split at h
  · rename_i gloas
    simp only [gloas, ↓reduceIte]
    -- Each step succeeded, so each gives its value on natural numbers.
    obtain ⟨exitWeight, h1, h⟩ := bind_ok_iff.mp h
    obtain ⟨numerator, h2, h⟩ := bind_ok_iff.mp h
    obtain ⟨consolidationWeight, h3, h⟩ := bind_ok_iff.mp h
    obtain ⟨denominator, h4, h⟩ := bind_ok_iff.mp h
    obtain ⟨quotient, h5, h⟩ := bind_ok_iff.mp h
    obtain ⟨-, e1⟩ := Uint64.mulChecked_ok_iff.mp h1
    obtain ⟨-, e2⟩ := Uint64.mulChecked_ok_iff.mp h2
    obtain ⟨-, e3⟩ := Uint64.mulChecked_ok_iff.mp h3
    obtain ⟨-, e4⟩ := Uint64.addChecked_ok_iff.mp h4
    obtain ⟨-, e5⟩ := Uint64.divChecked_ok_iff.mp h5
    obtain ⟨-, e6⟩ := Uint64.addChecked_ok_iff.mp h
    rw [e6, UInt64.toNat_div, e5, e4, e3, e2, e1]
    simp
  · rename_i gloas
    simp only [gloas, ↓reduceIte]
    obtain ⟨-, e⟩ := Uint64.addChecked_ok_iff.mp h
    rw [e, UInt64.toNat_div]
    simp

end EthLib.Consensus.Proofs.ReqResp.Messages
