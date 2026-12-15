module

public import EthLib.Consensus.Proofs.HonestAggregation
public import EthLib.Consensus.Transition.Block
public import EthLib.Consensus.Proofs.Transition.StarkStatements
import EthLib.Cryptography.Proofs.Bls.AggregatePerm
import EthLib.Consensus.Proofs.Gossip.Attestation
import EthLib.Consensus.Proofs.HonestValidator
import EthLib.Consensus.Proofs.HonestPqContracts
import EthLib.Consensus.Proofs.Transition.Block
import EthLib.Base.Proofs.Forall2
import Mathlib.Data.List.Sort

/-!
# Proofs: honest attestation aggregates pass their signature check

An aggregate of distinct honest attesters passes the indexed attestation check.

Their secret keys must not sum to zero.

The aggregate topic runs this same indexed attestation check.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Cryptography.Bls Serialization.Ssz Cryptography.Xmss
open Networking.Gossip Networking.Gossip.ValidationResult
open scoped EthLib.Cryptography.Bls.Fr

variable {preset : Preset} {fork : Fork} {config : Config}

/-- A signature of attestation data fixes a domain and a signing root for that data. -/
private theorem attestation_signing_root {config : Config} {state : BeaconState preset fork}
    {data : AttestationData} {key : Signatures.SecretKey} {signature : BLSSignature}
    (signed : getAttestationSignature config state data key = .ok signature) :
    ∃ domain root,
      getDomain config state DOMAIN_BEACON_ATTESTER (some data.target.epoch) = .ok domain ∧
      computeSigningRoot data domain = .ok root := by
  unfold getAttestationSignature signAtEpoch at signed
  obtain ⟨domain, domained, signed⟩ := bind_ok_iff.mp signed
  obtain ⟨root, rooted, _⟩ := bind_ok_iff.mp signed
  exact ⟨domain, root, mapError_ok_iff.mp domained, mapError_ok_iff.mp rooted⟩

/-- A duty signature is the BLS signature of its computed signing root. -/
theorem sign_of_getAttestationSignature {config : Config} {state : BeaconState preset fork}
    {data : AttestationData} {key : Signatures.SecretKey} {signature : BLSSignature}
    {domain : Domain} {root : Root}
    (domained :
      getDomain config state DOMAIN_BEACON_ATTESTER (some data.target.epoch) = .ok domain)
    (rooted : computeSigningRoot data domain = .ok root)
    (signed : getAttestationSignature config state data key = .ok signature) :
    Signatures.sign key (Base.bytesOfVector root) = .ok signature := by
  unfold getAttestationSignature signAtEpoch at signed
  obtain ⟨domain', domained', signed⟩ := bind_ok_iff.mp signed
  rw [mapError_ok_iff, domained, Except.ok.injEq] at domained'
  subst domained'
  obtain ⟨root', rooted', signed⟩ := bind_ok_iff.mp signed
  rw [mapError_ok_iff, rooted, Except.ok.injEq] at rooted'
  subst rooted'
  exact mapError_ok_iff.mp signed

/-- An attestation passes its indexed check when its signature verifies under its signers' keys.

Its attesters must permute signers, whose keys the registry holds.

The signature must verify under those keys, on the signing root of the data.

This holds before PQ, while attestations carry a BLS signature. -/
theorem isValidIndexedAttestation_of_fastAggregateVerify_pubkeys {config : Config}
    {state : BeaconState preset fork} {data : AttestationData}
    {attestation : Attestation preset fork} {indices signers : List ValidatorIndex}
    {pubkey : ValidatorIndex → BLSPubkey} {domain : Domain} {root : Root}
    (before : fork < .pq)
    (computed : getAttestingIndices config state attestation = .ok indices)
    (sameData : attestation.data = data) (permuted : indices.Perm signers)
    (nonempty : signers ≠ [])
    (registered : ∀ index ∈ signers, ∃ validator,
      getValidator state index = .ok validator ∧ validator.pubkey = pubkey index)
    (domained :
      getDomain config state DOMAIN_BEACON_ATTESTER (some data.target.epoch) = .ok domain)
    (rooted : computeSigningRoot data domain = .ok root)
    (verifies : Signatures.fastAggregateVerify (signers.map pubkey).toArray
      (Base.bytesOfVector root) (attestation.signature before) = true) :
    ∃ indexed, getIndexedAttestation config state attestation (.absent before) = .ok indexed ∧
      isValidIndexedAttestation config .bls state indexed = .ok true := by
  obtain ⟨indexed, indexedOf, sameIndices, indexedData, indexedSignature, -⟩ :=
    getIndexedAttestation_of_getAttestingIndices (.absent before) computed
  -- The indexed attestation sorts its validator indices before reading their keys.
  have ordered := getAttestingIndices_sorted computed
  have fixed : indices = sortedSet indices :=
    ordered.eq_of_mem_iff (sortedSet_sorted _) fun _ => mem_sortedSet.symm
  have nonemptyIndices : indices ≠ [] := by
    intro empty
    exact nonempty (empty ▸ permuted.symm).eq_nil
  have keysOf : indices.toArray.mapM (fun index => do
      return (← liftAccessor (getValidator state index)).pubkey) =
        .ok ((indices.map pubkey).toArray) := by
    rw [Array.mapM_eq_mapM_toList]
    have mapped := mapM_eq_ok_map (xs := indices)
      (f := fun index => do
        return (← liftAccessor (getValidator state index)).pubkey)
      (g := pubkey) fun index member => by
        obtain ⟨validator, found, owned⟩ :=
          registered index (permuted.mem_iff.mp member)
        simp only [found, liftAccessor, Except.mapError, bind, Except.bind, pure, Except.pure,
          owned]
    rw [mapped]
    rfl
  -- In that order, the keys are a permutation of the signers' keys.
  --
  -- Fast aggregate verification does not depend on that order.
  have verifiesSorted : Signatures.fastAggregateVerify ((indices.map pubkey).toArray)
      (Base.bytesOfVector root) (attestation.signature before) = true :=
    (Signatures.fastAggregateVerify_perm (permuted.map pubkey) _ _).trans verifies
  refine ⟨indexed, indexedOf, ?_⟩
  unfold isValidIndexedAttestation
  have readIndices : indexed.attestingIndices.data.toList = indices := by
    rw [sameIndices]
  rw [readIndices]
  have passes : ¬ (indices = [] ∨ indices ≠ sortedSet indices) := by
    intro bad
    rcases bad with empty | unsorted
    · exact nonemptyIndices empty
    · exact unsorted fixed
  rw [ite_eq_right passes, dite_eq_left before, keysOf]
  simpa only [indexedData, sameData, domained, rooted, liftAccessor, liftSsz, Except.mapError,
    bind, Except.bind, pure, Except.pure, SignatureChecks.bls, indexedSignature]
    using congrArg (Except.ok (ε := TransitionError)) verifiesSorted

/-- An attestation passes its indexed check when its signature verifies under its signers' keys.

Here the registered key of each signer is the public key of its secret key.

This holds before PQ, while attestations carry a BLS signature. -/
theorem isValidIndexedAttestation_of_fastAggregateVerify {config : Config}
    {state : BeaconState preset fork} {data : AttestationData}
    {attestation : Attestation preset fork} {indices signers : List ValidatorIndex}
    {key : ValidatorIndex → Signatures.SecretKey} {domain : Domain} {root : Root}
    (before : fork < .pq)
    (computed : getAttestingIndices config state attestation = .ok indices)
    (sameData : attestation.data = data) (permuted : indices.Perm signers)
    (nonempty : signers ≠ [])
    (registered : ∀ index ∈ signers, ∃ validator,
      getValidator state index = .ok validator ∧ validator.pubkey = Signatures.skToPk (key index))
    (domained :
      getDomain config state DOMAIN_BEACON_ATTESTER (some data.target.epoch) = .ok domain)
    (rooted : computeSigningRoot data domain = .ok root)
    (verifies : Signatures.fastAggregateVerify ((signers.map key).map Signatures.skToPk).toArray
      (Base.bytesOfVector root) (attestation.signature before) = true) :
    ∃ indexed, getIndexedAttestation config state attestation (.absent before) = .ok indexed ∧
      isValidIndexedAttestation config .bls state indexed = .ok true :=
  isValidIndexedAttestation_of_fastAggregateVerify_pubkeys (pubkey := fun index =>
    Signatures.skToPk (key index)) before computed sameData permuted nonempty registered domained
    rooted (by simpa only [List.map_map, Function.comp_def] using verifies)

/-- With the BLS checks, an indexed attestation that passes its check has a signature that verifies.

Its attesters are nonempty, and the registry holds the key of each.

The signature verifies under their keys, in their order, on the signing root of the data.

This holds before PQ, while attestations carry a BLS signature. -/
theorem fastAggregateVerify_of_isValidIndexedAttestation {config : Config}
    {state : BeaconState preset fork} {attestation : Attestation preset fork}
    {indexed : IndexedAttestation preset fork} (before : fork < .pq)
    (indexedOk : getIndexedAttestation config state attestation (.absent before) = .ok indexed)
    (valid : isValidIndexedAttestation config .bls state indexed = .ok true) :
    ∃ indices pubkeys domain root, getAttestingIndices config state attestation = .ok indices ∧
      indices ≠ [] ∧
      List.Forall₂ (fun index pubkey => ∃ validator,
        getValidator state index = .ok validator ∧ validator.pubkey = pubkey) indices pubkeys ∧
      getDomain config state DOMAIN_BEACON_ATTESTER (some attestation.data.target.epoch) =
        .ok domain ∧
      computeSigningRoot attestation.data domain = .ok root ∧
      Signatures.fastAggregateVerify pubkeys.toArray (Base.bytesOfVector root)
          (attestation.signature before) =
        true := by
  obtain ⟨indices, computed, indexedOk⟩ := bind_ok_iff.mp indexedOk
  obtain ⟨indexed', indexedOk', sameIndices, indexedData, indexedSignature, -⟩ :=
    getIndexedAttestation_of_getAttestingIndices (.absent before) computed
  obtain rfl : indexed = indexed' := by
    unfold getIndexedAttestation at indexedOk'
    rw [computed, ok_bind] at indexedOk'
    exact Except.ok.inj (indexedOk.symm.trans indexedOk')
  -- The check passes on nonempty indices, and on a signature under the keys of those indices.
  have nonempty := (isValidIndexedAttestation_indices valid).1
  obtain ⟨pubkeys, domain, root, keysOk, domained, rooted, verifies⟩ :=
    isValidIndexedAttestation_signature before valid
  rw [sameIndices, List.toList_toArray] at nonempty keysOk
  rw [indexedData] at domained rooted
  rw [indexedSignature] at verifies
  rw [Array.mapM_eq_mapM_toList, List.toList_toArray] at keysOk
  obtain ⟨keys, keysOk', rfl⟩ := map_ok_iff.mp keysOk
  refine ⟨indices, keys, domain, root, computed, nonempty, ?_, domained, rooted,
    by simpa only [SignatureChecks.bls, Array.toArray_toList] using verifies⟩
  refine List.mapM_eq_ok_iff_forall₂.mp keysOk' |>.imp fun index pubkey step => ?_
  obtain ⟨validator, found, named⟩ := bind_ok_iff.mp step
  exact ⟨validator, mapError_ok_iff.mp found, Except.ok.inj named⟩

/-- Attesters that permute distinct honest signers give an indexed form that passes its check.

This holds before PQ, while attestations carry a BLS signature. -/
private theorem indexed_attestation_of_aggregate {config : Config}
    {state : BeaconState preset fork} {data : AttestationData}
    {attestation : Attestation preset fork} {indices signers : List ValidatorIndex}
    {key : ValidatorIndex → Signatures.SecretKey} {signatures : List BLSSignature}
    {domain : Domain} {root : Root} (before : fork < .pq)
    (computed : getAttestingIndices config state attestation = .ok indices)
    (sameData : attestation.data = data) (permuted : indices.Perm signers)
    (nonempty : signers ≠ [])
    (registered : ∀ index ∈ signers, ∃ validator,
      getValidator state index = .ok validator ∧ validator.pubkey = Signatures.skToPk (key index))
    (domained :
      getDomain config state DOMAIN_BEACON_ATTESTER (some data.target.epoch) = .ok domain)
    (rooted : computeSigningRoot data domain = .ok root)
    (signed : List.Forall₂ (fun secret signature =>
      Signatures.sign secret (Base.bytesOfVector root) = .ok signature)
          (signers.map key) signatures)
    (sum : ((signers.map key).map (·.val)).sum ≠ 0)
    (aggregated : Signatures.aggregate signatures.toArray =
      .ok (attestation.signature before)) :
    ∃ indexed, getIndexedAttestation config state attestation (.absent before) = .ok indexed ∧
      isValidIndexedAttestation config .bls state indexed = .ok true :=
  isValidIndexedAttestation_of_fastAggregateVerify before computed sameData permuted nonempty
    registered domained rooted (Signatures.fastAggregateVerify_aggregate_of_forall₂
      signed (by simpa using nonempty) sum aggregated)

/-- Before Electra, an aggregate of distinct honest attesters passes the indexed signature check.

The registry must hold each signer's public key, and their secret keys must not sum to zero.

The check bounds the number of signers only from Gloas, so no bound is assumed. -/
theorem isValidIndexedAttestation_constructAggregate {config : Config}
    {state : BeaconState preset fork} {before : fork < .pectra} {data : AttestationData}
    {signers : List ValidatorIndex} {key : ValidatorIndex → Signatures.SecretKey}
    {attestations : List (Attestation preset fork)} {aggregate : Attestation preset fork}
    (honest : List.Forall₂ (fun index attestation =>
      constructAttestation config state before data index (key index) = .ok attestation)
        signers (attestations.filter (·.data = data)))
    (distinct : signers.Nodup)
    (registered : ∀ index ∈ signers, ∃ validator,
      getValidator state index = .ok validator ∧ validator.pubkey = Signatures.skToPk (key index))
    (sum : ((signers.map key).map (·.val)).sum ≠ 0)
    (built : constructAggregate config state before data attestations = .ok aggregate) :
    ∃ indexed, getIndexedAttestation config state aggregate
        (.absent (Nat.lt_trans before (by decide))) = .ok indexed ∧
      isValidIndexedAttestation config .bls state indexed = .ok true := by
  have bls : fork < .pq := Nat.lt_trans before (by decide)
  obtain ⟨_, _, _, _, _, sameData, aggregateSignature⟩ := constructAggregate_spec built
  obtain ⟨indices, computed, members⟩ := mem_getAttestingIndices_constructAggregate built
  have indexMembers : ∀ index, index ∈ indices ↔ index ∈ signers := by
    intro index
    rw [members]
    constructor
    · rintro ⟨attestation, member, same, attesters, attestersOf, attesting⟩
      obtain ⟨signer, signerMember, made⟩ := exists_mem_of_forall₂ honest.flip
        (List.mem_filter.mpr ⟨member, by simp [same]⟩)
      rw [getAttestingIndices_constructAttestation made, Except.ok.injEq] at attestersOf
      subst attestersOf
      have same : index = signer := by simpa using attesting
      exact same.symm ▸ signerMember
    · intro member
      obtain ⟨attestation, attestationMember, made⟩ := exists_mem_of_forall₂ honest member
      obtain ⟨rawMember, same⟩ := List.mem_filter.mp attestationMember
      exact ⟨attestation, rawMember, by simpa using same,
        [index], getAttestingIndices_constructAttestation made, by simp⟩
  have permuted : indices.Perm signers :=
    (List.perm_ext_iff_of_nodup (getAttestingIndices_sorted computed).nodup distinct).mpr
      indexMembers
  have nonempty : signers ≠ [] := by
    intro empty
    simp [empty] at sum
  obtain ⟨signer, signerMember⟩ := List.exists_mem_of_ne_nil signers nonempty
  obtain ⟨attestation, _, made⟩ := exists_mem_of_forall₂ honest signerMember
  obtain ⟨_, _, _, _, _, signedOne⟩ := constructAttestation_spec made
  obtain ⟨domain, root, domained, rooted⟩ := attestation_signing_root signedOne
  have signed : List.Forall₂ (fun secret signature =>
      Signatures.sign secret (Base.bytesOfVector root) = .ok signature)
      (signers.map key) ((attestations.filter (·.data = data)).map (·.signature bls)) := by
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact honest.imp fun _ _ made =>
      sign_of_getAttestationSignature domained rooted
        (constructAttestation_spec made).choose_spec.2.2.2.2
  apply indexed_attestation_of_aggregate bls computed sameData permuted nonempty registered
    domained rooted signed sum
  rw [getAggregateSignature, blsAggregateSignatures_eq_ok_some_iff] at aggregateSignature
  simpa only [List.map_map, Function.comp_def] using aggregateSignature.1

/-- A single attestation holds its signer's index, committee, data and signature.

The signature is BLS before PQ, and leanXMSS from PQ. -/
theorem constructSingleAttestation_spec {config : Config} {state : BeaconState preset fork}
    {prover : XMSSProver} {data : AttestationData} {committeeIndex : CommitteeIndex}
    {index : ValidatorIndex} {key : Until .pq fork Signatures.SecretKey}
    {xmssKey : Since .pq fork Bytes32} {leafIndex : Since .pq fork UInt64}
    {single : SingleAttestation fork}
    (made : constructSingleAttestation config state prover data committeeIndex index key xmssKey
      leafIndex = .ok single) :
    single.attesterIndex = index ∧ single.data = data ∧
      single.committeeIndex = committeeIndex ∧
      (∀ before : fork < .pq,
        getAttestationSignature config state data (key before) = .ok (single.signature before)) ∧
      ∀ pq : .pq ≤ fork, getAttestationXmssSignature config state prover data (xmssKey pq)
        (leafIndex pq) = .ok (single.xmssSignature pq) := by
  unfold constructSingleAttestation at made
  split at made
  · rename_i before
    obtain ⟨signature, signed, made⟩ := bind_ok_iff.mp made
    simp only [pure, Except.pure, Except.ok.injEq] at made
    subst made
    exact ⟨rfl, rfl, rfl, fun _ => signed, fun pq => absurd before (Nat.not_lt_of_le pq)⟩
  · rename_i later
    obtain ⟨signature, signed, made⟩ := bind_ok_iff.mp made
    simp only [pure, Except.pure, Except.ok.injEq] at made
    subst made
    exact ⟨rfl, rfl, rfl, fun before => absurd before later, fun _ => signed⟩

/-- From PQ a single attestation that its attester makes passes the check of its signature.

The attester's leanXMSS key must accept the signatures of the secret key at the leaf used. -/
theorem isValidForkSignatureAtEpoch_constructSingleAttestation_of_pq_le
    {state : BeaconState preset fork} {checks : SignatureChecks} {prover : XMSSProver}
    {data : AttestationData} {committeeIndex : CommitteeIndex} {index : ValidatorIndex}
    {key : Until .pq fork Signatures.SecretKey} {xmssKey : Since .pq fork Bytes32}
    {leafIndex : Since .pq fork UInt64}
    {single : SingleAttestation fork} {pubkey : BLSPubkey} {xmssPubkey : XMSSPubkey}
    (pq : .pq ≤ fork)
    (keyPair : ∀ root,
      checks.xmss.verify xmssPubkey root (prover.sign (xmssKey pq) (leafIndex pq) root) = true)
    (made : constructSingleAttestation config state prover data committeeIndex index key xmssKey
      leafIndex = .ok single) :
    isValidForkSignatureAtEpoch config checks state DOMAIN_BEACON_ATTESTER data.target.epoch data
      pubkey xmssPubkey single.signature single.xmssSignature = .ok true :=
  isValidForkSignatureAtEpoch_of_xmssSignAtEpoch pq keyPair
    ((constructSingleAttestation_spec made).2.2.2.2 pq)

/-- Before PQ a single attestation that its attester makes passes the BLS check of its signature.

The checks are the BLS checks. -/
theorem isValidForkSignatureAtEpoch_constructSingleAttestation_of_lt_pq
    {state : BeaconState preset fork} {prover : XMSSProver} {data : AttestationData}
    {committeeIndex : CommitteeIndex} {index : ValidatorIndex}
    {key : Until .pq fork Signatures.SecretKey} {xmssKey : Since .pq fork Bytes32}
    {leafIndex : Since .pq fork UInt64}
    {single : SingleAttestation fork} {xmssPubkey : XMSSPubkey} (before : fork < .pq)
    (made : constructSingleAttestation config state prover data committeeIndex index key xmssKey
      leafIndex = .ok single) :
    isValidForkSignatureAtEpoch config .bls state DOMAIN_BEACON_ATTESTER data.target.epoch data
      (Signatures.skToPk (key before)) xmssPubkey single.signature single.xmssSignature =
        .ok true := by
  have valid := isValidSignatureAtEpoch_of_signAtEpoch
    ((constructSingleAttestation_spec made).2.2.2.1 before)
  simp only [isValidSignatureAtEpoch, bind_ok_iff] at valid
  obtain ⟨root, rooted, verified⟩ := valid
  simp only [isValidForkSignatureAtEpoch, rooted, bind, Except.bind]
  exact (congrArg (fun valid => (pure valid : Except ForkChoiceError Bool))
    (SignatureChecks.bls.verifyAt_of_lt_pq before _ _ _ _ _)).trans verified

/-! ## From PQ: the STARK proof of an honest aggregate -/

/-- Two lists in relation with one list are in the relation that passes through it. -/
private theorem forall₂_through {α β γ : Type} {first : α → β → Prop} {second : α → γ → Prop} :
    ∀ {middle : List α} {left : List β} {right : List γ}, List.Forall₂ first middle left →
      List.Forall₂ second middle right →
        List.Forall₂ (fun b c => ∃ a, first a b ∧ second a c) left right
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons here rest, .cons there others =>
    .cons ⟨_, here, there⟩ (forall₂_through rest others)

/-- The members that pass a test are in relation with the values of a partial map that agrees.

The map has a value exactly at the members that pass, and each of its values is in relation. -/
private theorem forall₂_filter_filterMap {α β : Type} {test : α → Bool} {pick : α → Option β}
    {related : α → β → Prop} (agrees : ∀ a, test a = (pick a).isSome)
    (values : ∀ a b, pick a = some b → related a b) :
    ∀ list : List α, List.Forall₂ related (list.filter test) (list.filterMap pick)
  | [] => .nil
  | head :: tail => by
    rw [List.filter_cons, List.filterMap_cons]
    cases picked : pick head with
    | none =>
      rw [agrees head, picked]
      exact forall₂_filter_filterMap agrees values tail
    | some value =>
      rw [agrees head, picked]
      exact .cons (values head value picked) (forall₂_filter_filterMap agrees values tail)

/-- A map over the array of a list that succeeds relates each entry to its image. -/
private theorem forall₂_of_array_mapM_ok {α β ε : Type} {f : α → Except ε β} {xs : List α}
    {ys : Array β} (mapped : xs.toArray.mapM f = .ok ys) :
    List.Forall₂ (fun x y => f x = .ok y) xs ys.toList := by
  rw [Array.mapM_eq_mapM_toList, List.toList_toArray] at mapped
  cases listed : xs.mapM f with
  | error error => simp [listed, Functor.map, Except.map] at mapped
  | ok zs =>
    simp only [listed, Functor.map, Except.map, Except.ok.injEq] at mapped
    subst mapped
    simpa using List.mapM_eq_ok_iff_forall₂.mp listed

/-- From PQ an aggregate of single attestations has one statement, for the members that attest.

Its keys are the leanXMSS keys of the members of the committee that attest, in committee order.

Its message is the signing root of the data, under the attester domain at the target epoch.

leanXMSS signs that root padded to 36 bytes. -/
theorem getAttestationStatements_constructAggregateOfSingleAttestations
    {state : BeaconState preset fork} {data : AttestationData} {committeeIndex : CommitteeIndex}
    {singles : List (SingleAttestation fork)} {aggregate : Attestation preset fork}
    {statements : Array XMSSAggregateStatement} (pq : .pq ≤ fork)
    (built : constructAggregateOfSingleAttestations config state data committeeIndex singles =
      .ok aggregate)
    (stated : getAttestationStatements config state pq aggregate = .ok statements) :
    ∃ committee domain root statement,
      getBeaconCommittee config state data.slot committeeIndex = .ok committee ∧
      getDomain config state DOMAIN_BEACON_ATTESTER (some data.target.epoch) = .ok domain ∧
      computeSigningRoot data domain = .ok root ∧
      statements = #[statement] ∧ statement.message = padToMessage root ∧
      List.Forall₂ (fun index pubkey => ∃ validator,
          getValidator state index = .ok validator ∧ validator.xmssPubkey = pubkey)
        (committee.toList.filter fun member => (committeeSingles data committeeIndex singles).any
            (·.attesterIndex = member))
        statement.pubkeys.toList := by
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  obtain ⟨-, committee, committeeOk, -, bits, sameData, -, -⟩ :=
    constructAggregateOfSingleAttestations_spec built
  obtain ⟨active, shuffled, shuffleOk⟩ := attesterShuffle_ok_of_getBeaconCommittee committeeOk
  have committeeOf := committeeOk
  rw [getBeaconCommittee_eq, shuffleOk] at committeeOf
  simp only [bind, Except.bind] at committeeOf
  rw [getAttestationStatements_of_attesterShuffle pq (by rw [sameData]; exact shuffleOk)]
    at stated
  unfold attestationStatementsOf at stated
  rw [getCommitteeIndices_constructAggregateOfSingleAttestations electra built, sameData]
    at stated
  simp only [committeesAttesterGroupsOf, committeeOf, bits, liftAccessor,
    liftSsz, bind, Except.bind, pure, Except.pure, Except.mapError] at stated
  have attesters := committeeAttesters_ofFn committee fun member =>
    (committeeSingles data committeeIndex singles).any
      (·.attesterIndex = member)
  simp only [attesters] at stated
  cases domained : getDomain config state DOMAIN_BEACON_ATTESTER (some data.target.epoch) with
  | error error => simp [domained] at stated
  | ok domain =>
  cases rooted : computeSigningRoot data domain with
  | error error => simp [domained, rooted] at stated
  | ok root =>
  simp only [domained, rooted] at stated
  rw [Array.mapM_eq_mapM_toList] at stated
  simp only [List.mapM_cons, List.mapM_nil, Functor.map, Except.map, bind,
    Except.bind, pure, Except.pure] at stated
  generalize keyedEq : Array.mapM (m := Except TransitionError) _ _ = keyed at stated
  cases keyed with
  | error error => simp at stated
  | ok pubkeys =>
  simp only [Except.ok.injEq] at stated
  subst stated
  refine ⟨committee, domain, root, { pubkeys, message := padToMessage root }, committeeOk, rfl,
    rooted, rfl, rfl, ?_⟩
  refine (forall₂_of_array_mapM_ok keyedEq).imp fun index pubkey read => ?_
  cases validatorOk : getValidator state index with
  | error error => simp [validatorOk] at read
  | ok validator =>
    simp only [validatorOk, Except.ok.injEq] at read
    exact ⟨validator, rfl, read⟩

/-- From PQ the STARK proof of an aggregate of honest single attesters passes its statement check.

Each attester's leanXMSS key must accept the signatures of its secret key at the leaf used.

The prover of the aggregator must prove the signatures it is given. -/
theorem verifyAggregates_constructAggregateOfSingleAttestations {state : BeaconState preset fork}
    {data : AttestationData} {committeeIndex : CommitteeIndex} {signers : List ValidatorIndex}
    {key : ValidatorIndex → Signatures.SecretKey} {prover aggregator : XMSSProver}
    {checks : XMSSChecks} {xmssKey : ValidatorIndex → Since .pq fork Bytes32}
    {leafIndex : ValidatorIndex → Since .pq fork UInt64}
    {singles : List (SingleAttestation fork)} {aggregate : Attestation preset fork}
    {signatures : Array XMSSSignature} {proof : AttestationProof preset} (pq : .pq ≤ fork)
    (honest : List.Forall₂ (fun index single =>
      constructSingleAttestation config state prover data committeeIndex index (fun _ => key index)
        (xmssKey index) (leafIndex index) = .ok single)
        signers (committeeSingles data committeeIndex singles))
    (keyPairs : ∀ index ∈ signers, ∃ validator, getValidator state index = .ok validator ∧
      ∀ root,
        checks.verify validator.xmssPubkey root
          (prover.sign (xmssKey index pq) (leafIndex index pq) root) = true)
    (proves : aggregator.ProveCompleteOn checks)
    (built : constructAggregateOfSingleAttestations config state data committeeIndex singles =
      .ok aggregate)
    (signed : getAggregateXmssSignatures config state pq data committeeIndex singles =
      .ok signatures)
    (proved : getAggregateStark config state pq aggregator aggregate signatures = .ok proof) :
    ∃ statements, getAttestationStatements config state pq aggregate = .ok statements ∧
      checks.verifyAggregates statements ⟨proof.data⟩ = true := by
  have stated : ∃ statements, getAttestationStatements config state pq aggregate =
      .ok statements := by
    unfold getAggregateStark at proved
    cases statementsOk : getAttestationStatements config state pq aggregate with
    | error error => simp [statementsOk, Except.mapError, bind, Except.bind] at proved
    | ok statements => exact ⟨statements, rfl⟩
  obtain ⟨statements, stated⟩ := stated
  obtain ⟨committee, domain, root, statement, committeeOk, domained, rooted, rfl, message, keys⟩ :=
    getAttestationStatements_constructAggregateOfSingleAttestations pq built stated
  obtain ⟨other, otherOk, listed⟩ := getAggregateXmssSignatures_eq_ok_iff.mp signed
  simp only [← committeeSingles_find?] at listed
  rw [committeeOk, Except.ok.injEq] at otherOk
  subst otherOk
  refine ⟨_, stated, verifyAggregates_getAggregateStark pq proves stated ?_ ?_ proved⟩
  -- The statement has a key: some single attestation of the committee has a member as attester.
  · obtain ⟨single, member⟩ := List.exists_mem_of_ne_nil _
      (committeeSingles_ne_nil_of_constructAggregateOfSingleAttestations built)
    obtain ⟨-, seats, seatsOk, seated, -⟩ := constructAggregateOfSingleAttestations_spec built
    rw [committeeOk, Except.ok.injEq] at seatsOk
    subst seatsOk
    intro empty
    have sized := keys.length_eq
    rw [empty] at sized
    have held : single.attesterIndex ∈ committee.toList.filter fun member =>
        (committeeSingles data committeeIndex singles).any (·.attesterIndex = member) :=
      List.mem_filter.mpr ⟨Array.mem_toList_iff.mpr (seated single member),
        List.any_eq_true.mpr ⟨single, member, by simp⟩⟩
    simp [List.length_eq_zero_iff.mp sized] at held
  rw [listed]
  -- Each member that attests has the signature of its first single attestation.
  have picked := forall₂_filter_filterMap
    (test := fun member =>
      (committeeSingles data committeeIndex singles).any (·.attesterIndex = member))
    (pick := fun member => ((committeeSingles data committeeIndex singles).find?
        (·.attesterIndex = member)).map (·.xmssSignature pq))
    (related := fun member signature => ∃ single ∈ committeeSingles data committeeIndex singles,
        single.attesterIndex = member ∧ single.xmssSignature pq = signature)
    (fun member => Bool.eq_iff_iff.mpr (by rw [Option.isSome_map, List.find?_isSome,
      List.any_eq_true]))
    (fun member signature found => by
      obtain ⟨single, foundSingle, rfl⟩ := Option.map_eq_some_iff.mp found
      exact ⟨single, List.mem_of_find?_eq_some foundSingle,
        by simpa using List.find?_some foundSingle, rfl⟩)
    committee.toList
  refine (forall₂_through keys picked).imp ?_
  rintro pubkey signature ⟨index, ⟨validator, validatorOk, rfl⟩, single, member, attester, rfl⟩
  -- The single attestation is that of an honest signer, which is its attester.
  obtain ⟨signer, signerMember, made⟩ := exists_mem_of_forall₂ honest.flip member
  obtain ⟨sameIndex, -, -, -, xmss⟩ := constructSingleAttestation_spec made
  obtain rfl : index = signer := attester.symm.trans sameIndex
  obtain ⟨owner, ownerOk, pairs⟩ := keyPairs index signerMember
  rw [validatorOk, Except.ok.injEq] at ownerOk
  subst ownerOk
  -- It signs the signing root of the statement, at the leaf of the signer.
  obtain ⟨domain', root', domained', rooted', signs⟩ := xmssSignAtEpoch_ok (xmss pq)
  rw [domained, Except.ok.injEq] at domained'
  subst domained'
  rw [rooted, Except.ok.injEq] at rooted'
  subst rooted'
  rw [message, signs]
  exact pairs (padToMessage root)

/-- From Electra, an aggregate of distinct honest single attesters passes the check of its fork.

Before PQ its indexed form passes the BLS check of the indexed attestation.

There the registry must hold each signer's public key, and their secret keys must not sum to zero.

From PQ its STARK proof passes the check of its statements, which gossip runs.

Blocks check the same statements against the merged proof of the block.

There each signer's leanXMSS key must accept the signatures of its secret key at the leaf used.

The prover of the aggregator must then prove the signatures it is given. -/
theorem isValidIndexedAttestation_constructAggregateOfSingleAttestations {config : Config}
    {state : BeaconState preset fork} (electra : .pectra ≤ fork) {data : AttestationData}
    {committeeIndex : CommitteeIndex} {signers : List ValidatorIndex}
    {key : ValidatorIndex → Signatures.SecretKey} {prover aggregator : XMSSProver}
    {checks : XMSSChecks} {xmssKey : ValidatorIndex → Since .pq fork Bytes32}
    {leafIndex : ValidatorIndex → Since .pq fork UInt64}
    {singles : List (SingleAttestation fork)} {aggregate : Attestation preset fork}
    {proof : Since .pq fork (AttestationProof preset)}
    (honest : List.Forall₂ (fun index single =>
      constructSingleAttestation config state prover data committeeIndex index (fun _ => key index)
        (xmssKey index) (leafIndex index) = .ok single)
        signers (committeeSingles data committeeIndex singles))
    (distinct : fork < .pq → signers.Nodup)
    (registered : fork < .pq → ∀ index ∈ signers, ∃ validator,
      getValidator state index = .ok validator ∧ validator.pubkey = Signatures.skToPk (key index))
    (sum : fork < .pq → ((signers.map key).map (·.val)).sum ≠ 0)
    (keyPairs : ∀ pq : .pq ≤ fork, ∀ index ∈ signers, ∃ validator,
      getValidator state index = .ok validator ∧
        ∀ root,
          checks.verify validator.xmssPubkey root
            (prover.sign (xmssKey index pq) (leafIndex index pq) root) = true)
    (proves : .pq ≤ fork → aggregator.ProveCompleteOn checks)
    (built : constructAggregateOfSingleAttestations config state data committeeIndex singles =
      .ok aggregate)
    (proved : ∀ pq : .pq ≤ fork, ∃ signatures,
      getAggregateXmssSignatures config state pq data committeeIndex singles = .ok signatures ∧
        getAggregateStark config state pq aggregator aggregate signatures = .ok (proof pq)) :
    (∀ _ : fork < .pq, ∃ indexed, getIndexedAttestation config state aggregate proof =
        .ok indexed ∧ isValidIndexedAttestation config .bls state indexed = .ok true) ∧
      ∀ pq : .pq ≤ fork, ∃ statements,
        getAttestationStatements config state pq aggregate = .ok statements ∧
          checks.verifyAggregates statements ⟨(proof pq).data⟩ = true := by
  refine ⟨fun before => ?_, fun pq => ?_⟩
  swap
  · obtain ⟨signatures, signed, made⟩ := proved pq
    exact verifyAggregates_constructAggregateOfSingleAttestations pq honest (keyPairs pq)
      (proves pq) built signed made
  have registered := registered before
  have sum := sum before
  have distinct := distinct before
  -- Before PQ the proof is absent.
  obtain rfl : proof = .absent before := funext fun pq => absurd before (Nat.not_lt_of_le pq)
  obtain ⟨_, _, _, _, _, sameData, _, aggregateSignature⟩ :=
    constructAggregateOfSingleAttestations_spec built
  have aggregateSignature := aggregateSignature before
  obtain ⟨indices, computed, members⟩ :=
    mem_getAttestingIndices_constructAggregateOfSingleAttestations electra built
  have indexMembers : ∀ index, index ∈ indices ↔ index ∈ signers := by
    intro index
    rw [members]
    constructor
    · rintro ⟨single, member, sameData, sameCommittee, attester⟩
      obtain ⟨signer, signerMember, made⟩ := exists_mem_of_forall₂ honest.flip
        (List.mem_filter.mpr ⟨member, by simp [sameData, sameCommittee]⟩)
      have same : index = signer := attester.symm.trans (constructSingleAttestation_spec made).1
      exact same.symm ▸ signerMember
    · intro member
      obtain ⟨single, singleMember, made⟩ := exists_mem_of_forall₂ honest member
      obtain ⟨sameIndex, sameData, sameCommittee, _⟩ := constructSingleAttestation_spec made
      exact ⟨single, (List.mem_filter.mp singleMember).1, sameData, sameCommittee, sameIndex⟩
  have permuted : indices.Perm signers :=
    (List.perm_ext_iff_of_nodup (getAttestingIndices_sorted computed).nodup distinct).mpr
      indexMembers
  have nonempty : signers ≠ [] := by
    intro empty
    simp [empty] at sum
  obtain ⟨signer, signerMember⟩ := List.exists_mem_of_ne_nil signers nonempty
  obtain ⟨single, _, made⟩ := exists_mem_of_forall₂ honest signerMember
  obtain ⟨_, _, _, signedOne, -⟩ := constructSingleAttestation_spec made
  obtain ⟨domain, root, domained, rooted⟩ := attestation_signing_root (signedOne before)
  have signed : List.Forall₂ (fun secret signature =>
      Signatures.sign secret (Base.bytesOfVector root) = .ok signature)
      (signers.map key) ((committeeSingles data committeeIndex singles).map
          (·.signature before)) := by
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact honest.imp fun _ _ made => sign_of_getAttestationSignature domained rooted
      ((constructSingleAttestation_spec made).2.2.2.1 before)
  apply indexed_attestation_of_aggregate before computed sameData permuted nonempty registered
    domained rooted signed sum
  simpa only [List.map_map, Function.comp_def] using aggregateSignature

/-- The topic's committee check accepts an honest aggregate exactly when its other checks pass.

This holds before Electra.

The honest construction passes the aggregate signature check, so that check is not a condition.

The state must be the state of the construction, and the other computations succeed. -/
theorem validateAggregateInCommittee_constructAggregate_eq_accept {config : Config}
    {state : BeaconState preset fork} {before : fork < .pectra} (bls : fork < .pq)
    {data : AttestationData}
    {signers : List ValidatorIndex} {key : ValidatorIndex → Signatures.SecretKey}
    {attestations : List (Attestation preset fork)}
    {seen : Seen} {store : Store preset} {statuses : PayloadStatuses}
    {signed : SignedAggregateAndProof preset fork} {index : CommitteeIndex}
    {currentTimeMs : UInt64} {root : Root} {committee : Array ValidatorIndex}
    {participants : List ValidatorIndex} {aggregator : Validator} {selected byAggregator : Bool}
    {time ancestry : ValidationResult} {current : BeaconState preset fork}
    (honest : List.Forall₂ (fun validatorIndex attestation =>
      constructAttestation config state before data validatorIndex (key validatorIndex) =
        .ok attestation) signers (attestations.filter (·.data = data)))
    (distinct : signers.Nodup)
    (registered : ∀ validatorIndex ∈ signers, ∃ validator,
      getValidator state validatorIndex = .ok validator ∧
        validator.pubkey = Signatures.skToPk (key validatorIndex))
    (sum : ((signers.map key).map (·.val)).sum ≠ 0)
    (built : constructAggregate config state before data attestations =
      .ok signed.message.aggregate)
    (rootOf : SszType.hashTreeRoot signed.message.aggregate.data = .ok root)
    (atHead : store.headState config fork .bls = .ok current)
    (head : store.voteState config fork .bls signed.message.aggregate.data.beaconBlockRoot
      signed.message.aggregate.data.target.epoch = .ok state)
    (clock : voteTimeOutcome config fork store signed.message.aggregate.data.slot currentTimeMs
      "aggregate slot is from a future slot"
      "aggregate epoch is not current or previous epoch" = .ok time)
    (committeeOf : getBeaconCommittee config state signed.message.aggregate.data.slot index =
      .ok committee)
    (participantsOf : getAttestingIndices config state signed.message.aggregate = .ok participants)
    (found : state.validators.data[signed.message.aggregatorIndex.toNat]? = some aggregator)
    (selectedOf : isValidSignatureAtEpoch config .bls state DOMAIN_SELECTION_PROOF
      signed.message.aggregate.data.target.epoch signed.message.aggregate.data.slot
      aggregator.pubkey (signed.message.selectionProof bls) = .ok selected)
    (signedOf : isValidSignatureAtEpoch config .bls state DOMAIN_AGGREGATE_AND_PROOF
      signed.message.aggregate.data.target.epoch signed.message aggregator.pubkey
      (signed.signature bls) = .ok byAggregator)
    (ancestryOf : voteOutcome fork store statuses signed.message.aggregate.data = .ok ancestry) :
    validateAggregateInCommittee config .bls seen store statuses signed index currentTimeMs =
        .ok accept ↔
      isNonStrictSuperset (seen.aggregateBitsFor (aggregateKey fork root index))
          signed.message.aggregate.aggregationBits.bits.toList = false ∧
        (signed.message.aggregate.data.target.epoch, signed.message.aggregatorIndex) ∉
          seen.aggregatorEpochs ∧
        signed.message.aggregate.data.beaconBlockRoot ∈ store.blocks ∧
        signed.message.aggregate.data.beaconBlockRoot ∈ store.blockStates ∧
        index < getCommitteeCountPerSlot config current signed.message.aggregate.data.target.epoch ∧
        time = accept ∧
        signed.message.aggregate.data.target.epoch =
          computeEpochAtSlot preset signed.message.aggregate.data.slot ∧
        index < getCommitteeCountPerSlot config state signed.message.aggregate.data.target.epoch ∧
        signed.message.aggregate.aggregationBits.bits.size = committee.size ∧
        participants ≠ [] ∧
          isAggregator committee.size (signed.message.selectionProof bls) = true ∧
        signed.message.aggregatorIndex ∈ committee ∧ selected = true ∧ byAggregator = true ∧
        ancestry = accept := by
  obtain ⟨indexed, indexedOf, signature⟩ :=
    isValidIndexedAttestation_constructAggregate honest distinct registered sum built
  simpa using validateAggregateInCommittee_eq_accept bls rootOf atHead head clock committeeOf
    participantsOf found selectedOf signedOf indexedOf signature ancestryOf

/-- The topic's committee check accepts an honest aggregate exactly when its other checks pass.

This holds from Electra to Heze, while honest attesters sign with BLS.

The honest construction passes the aggregate signature check, so that check is not a condition.

The state must be the state of the construction, and the other computations succeed. -/
theorem validateAggregateInCommittee_constructAggregateOfSingleAttestations_eq_accept
    {config : Config} {state : BeaconState preset fork} (electra : .pectra ≤ fork)
    (bls : fork < .pq)
    {data : AttestationData} {committeeIndex : CommitteeIndex} {signers : List ValidatorIndex}
    {key : ValidatorIndex → Signatures.SecretKey} {prover : XMSSProver}
    {xmssKey : ValidatorIndex → Since .pq fork Bytes32}
    {leafIndex : ValidatorIndex → Since .pq fork UInt64} {singles : List (SingleAttestation fork)}
    {seen : Seen} {store : Store preset} {statuses : PayloadStatuses}
    {signed : SignedAggregateAndProof preset fork} {index : CommitteeIndex}
    {currentTimeMs : UInt64} {root : Root} {committee : Array ValidatorIndex}
    {participants : List ValidatorIndex} {aggregator : Validator} {selected byAggregator : Bool}
    {time ancestry : ValidationResult} {current : BeaconState preset fork}
    (honest : List.Forall₂ (fun validatorIndex single =>
      constructSingleAttestation config state prover data committeeIndex validatorIndex
        (fun _ => key validatorIndex) (xmssKey validatorIndex) (leafIndex validatorIndex) =
          .ok single) signers
        (committeeSingles data committeeIndex singles))
    (distinct : signers.Nodup)
    (registered : ∀ validatorIndex ∈ signers, ∃ validator,
      getValidator state validatorIndex = .ok validator ∧
        validator.pubkey = Signatures.skToPk (key validatorIndex))
    (sum : ((signers.map key).map (·.val)).sum ≠ 0)
    (built : constructAggregateOfSingleAttestations config state data committeeIndex singles =
      .ok signed.message.aggregate)
    (rootOf : SszType.hashTreeRoot signed.message.aggregate.data = .ok root)
    (atHead : store.headState config fork .bls = .ok current)
    (head : store.voteState config fork .bls signed.message.aggregate.data.beaconBlockRoot
      signed.message.aggregate.data.target.epoch = .ok state)
    (clock : voteTimeOutcome config fork store signed.message.aggregate.data.slot currentTimeMs
      "aggregate slot is from a future slot"
      "aggregate epoch is not current or previous epoch" = .ok time)
    (committeeOf : getBeaconCommittee config state signed.message.aggregate.data.slot index =
      .ok committee)
    (participantsOf : getAttestingIndices config state signed.message.aggregate = .ok participants)
    (found : state.validators.data[signed.message.aggregatorIndex.toNat]? = some aggregator)
    (selectedOf : isValidSignatureAtEpoch config .bls state DOMAIN_SELECTION_PROOF
      signed.message.aggregate.data.target.epoch signed.message.aggregate.data.slot
      aggregator.pubkey (signed.message.selectionProof bls) = .ok selected)
    (signedOf : isValidSignatureAtEpoch config .bls state DOMAIN_AGGREGATE_AND_PROOF
      signed.message.aggregate.data.target.epoch signed.message aggregator.pubkey
      (signed.signature bls) = .ok byAggregator)
    (ancestryOf : voteOutcome fork store statuses signed.message.aggregate.data = .ok ancestry) :
    validateAggregateInCommittee config .bls seen store statuses signed index currentTimeMs =
        .ok accept ↔
      isNonStrictSuperset (seen.aggregateBitsFor (aggregateKey fork root index))
          signed.message.aggregate.aggregationBits.bits.toList = false ∧
        (signed.message.aggregate.data.target.epoch, signed.message.aggregatorIndex) ∉
          seen.aggregatorEpochs ∧
        signed.message.aggregate.data.beaconBlockRoot ∈ store.blocks ∧
        signed.message.aggregate.data.beaconBlockRoot ∈ store.blockStates ∧
        index < getCommitteeCountPerSlot config current signed.message.aggregate.data.target.epoch ∧
        time = accept ∧
        signed.message.aggregate.data.target.epoch =
          computeEpochAtSlot preset signed.message.aggregate.data.slot ∧
        index < getCommitteeCountPerSlot config state signed.message.aggregate.data.target.epoch ∧
        signed.message.aggregate.aggregationBits.bits.size = committee.size ∧
        participants ≠ [] ∧
          isAggregator committee.size (signed.message.selectionProof bls) = true ∧
        signed.message.aggregatorIndex ∈ committee ∧ selected = true ∧ byAggregator = true ∧
        ancestry = accept := by
  have never : ∀ pq : .pq ≤ fork, False := fun pq => Nat.not_lt_of_le pq bls
  obtain ⟨indexed, indexedOf, signature⟩ :=
    (isValidIndexedAttestation_constructAggregateOfSingleAttestations (aggregator := .zero)
      (checks := .rejectAll) (proof := .absent bls) electra honest (fun _ => distinct)
      (fun _ => registered) (fun _ => sum) (fun pq => (never pq).elim)
      (fun pq => (never pq).elim) built
      (fun pq => (never pq).elim)).1 bls
  simpa using validateAggregateInCommittee_eq_accept bls rootOf atHead head clock committeeOf
    participantsOf found selectedOf signedOf indexedOf signature ancestryOf

/-- From PQ gossip accepts the aggregator and the STARK proof of an honest aggregate.

The aggregate joins single attestations of honest signers, and its proof proves their signatures.

The checks read the state of the construction, with the shuffle of the epoch of the slot.

The aggregator is in the aggregation committee, and signs at the leaf it is given.

The target epoch of the data is the epoch of its slot.

Each leanXMSS key must accept the signatures of its secret key at the leaf used.

The prover of the aggregator must prove the signatures it is given.

The checks that follow then decide the outcome. -/
theorem aggregateSignaturesOutcome_constructAggregateOfSingleAttestations
    {state : BeaconState preset fork} {checks : SignatureChecks} {data : AttestationData}
    {committeeIndex : CommitteeIndex} {signers : List ValidatorIndex}
    {key : ValidatorIndex → Signatures.SecretKey} {prover aggregator : XMSSProver}
    {xmssKey : ValidatorIndex → Since .pq fork Bytes32}
    {leafIndex : ValidatorIndex → Since .pq fork UInt64} {singles : List (SingleAttestation fork)}
    {aggregate : Attestation preset fork} {signatures : Array XMSSSignature}
    {proof : AttestationProof preset} {aggregatorIndex : ValidatorIndex}
    {aggregatorKey : Signatures.SecretKey} {blsKey : Until .pq fork Signatures.SecretKey}
    {aggregatorXmssKey : Since .pq fork Bytes32} {message : AggregateAndProof preset fork}
    {signed : SignedAggregateAndProof preset fork} {index : CommitteeIndex}
    {committee : Array ValidatorIndex} {participants : List ValidatorIndex}
    {active : Array ValidatorIndex} {shuffled : Array UInt64} {members : AggregationCommittee}
    {owner : Validator} {aggregatorLeaf : Since .pq fork UInt64}
    {next : Unit → Except ForkChoiceError ValidationResult}
    (pq : .pq ≤ fork)
    (honest : List.Forall₂ (fun index single =>
      constructSingleAttestation config state prover data committeeIndex index (fun _ => key index)
        (xmssKey index) (leafIndex index) = .ok single)
        signers (committeeSingles data committeeIndex singles))
    (keyPairs : ∀ index ∈ signers, ∃ validator, getValidator state index = .ok validator ∧
      ∀ root,
        checks.xmss.verify validator.xmssPubkey root
          (prover.sign (xmssKey index pq) (leafIndex index pq) root) = true)
    (proves : aggregator.ProveCompleteOn checks.xmss)
    (built : constructAggregateOfSingleAttestations config state data committeeIndex singles =
      .ok aggregate)
    (signaturesOf : getAggregateXmssSignatures config state pq data committeeIndex singles =
      .ok signatures)
    (proved : getAggregateStark config state pq aggregator aggregate signatures = .ok proof)
    (messageOf : getAggregateAndProof config state aggregatorIndex aggregate (fun _ => proof)
      aggregatorKey = .ok message)
    (signedOf : getSignedAggregateAndProof config state aggregator message blsKey
      aggregatorXmssKey aggregatorLeaf = .ok signed)
    (shuffleOk : attesterShuffle state (computeEpochAtSlot preset data.slot) =
      .ok (active, shuffled))
    (membersOk : getAggregationCommittee state pq data.slot index = .ok members)
    (selected : members.data.contains aggregatorIndex = true)
    (ownerOk : getValidator state aggregatorIndex = .ok owner)
    (ownerPair : ∀ root, checks.xmss.verify owner.xmssPubkey root
      (aggregator.sign (aggregatorXmssKey pq) (aggregatorLeaf pq) root) = true)
    (sameEpoch : data.target.epoch = computeEpochAtSlot preset data.slot) :
    aggregateSignaturesOutcome config checks state signed index committee participants
        (getCommitteeCountPerSlot config state (computeEpochAtSlot preset data.slot)) active
        shuffled next =
      next () := by
  obtain ⟨-, -, -, -, -, sameData, -, -⟩ := constructAggregateOfSingleAttestations_spec built
  -- The message holds the aggregator, the aggregate and its proof.
  have notBefore : ¬fork < .pq := Nat.not_lt_of_le pq
  simp only [getAggregateAndProof, notBefore, ↓reduceDIte, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at messageOf
  subst messageOf
  -- The aggregator signed the message, and the proof passes the check of its statements.
  obtain ⟨sameMessage, signedByAggregator⟩ :=
    isValidForkSignatureAtEpoch_getSignedAggregateAndProof_of_pq_le (checks := checks)
      (pubkey := owner.pubkey) (xmssPubkey := owner.xmssPubkey) pq ownerPair
      (by rw [sameData]; exact sameEpoch) signedOf
  obtain ⟨statements, stated, verified⟩ :=
    verifyAggregates_constructAggregateOfSingleAttestations pq honest keyPairs proves built
      signaturesOf proved
  rw [getAttestationStatements_of_attesterShuffle pq (by rw [sameData]; exact shuffleOk)] at stated
  rw [sameData] at stated signedByAggregator
  unfold aggregateSignaturesOutcome
  rw [dite_eq_left pq]
  simp only [sameMessage, sameData, membersOk, selected, ownerOk, signedByAggregator, stated,
    verified, Except.mapError, rejectUnless_andThenM, bind, Except.bind, ↓reduceIte]

end EthLib.Consensus
