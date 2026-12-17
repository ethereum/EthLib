module

public import EthLib.Consensus.Proofs.HonestAggregation
public import EthLib.Consensus.Transition.Block
import EthLib.Cryptography.Proofs.Bls.AggregatePerm
import EthLib.Consensus.Proofs.Gossip.Attestation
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

open Base Uint64 Cryptography.Bls Serialization.Ssz
open Networking.Gossip Networking.Gossip.ValidationResult
open scoped EthLib.Cryptography.Bls.Fr

variable {preset : Preset} {fork : Fork}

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
    -- The data `data`, secret key `key` and signature `signature`.
    {data : AttestationData} {key : Signatures.SecretKey} {signature : BLSSignature}
    -- The domain `domain` and root `root`.
    {domain : Domain} {root : Root}
    -- The attester domain at the target epoch of the data is `domain`.
    (domained :
      getDomain config state DOMAIN_BEACON_ATTESTER (some data.target.epoch) = .ok domain)
    -- The signing root of the data in that domain is `root`.
    (rooted : computeSigningRoot data domain = .ok root)
    -- The duty signature of the data under the secret key is `signature`.
    (signed : getAttestationSignature config state data key = .ok signature) :
    -- The BLS signature of the root under the secret key is `signature`.
    Signatures.sign key (Base.bytesOfVector root) = .ok signature := by
  unfold getAttestationSignature signAtEpoch at signed
  obtain ⟨domain', domained', signed⟩ := bind_ok_iff.mp signed
  rw [mapError_ok_iff, domained, Except.ok.injEq] at domained'
  subst domained'
  obtain ⟨root', rooted', signed⟩ := bind_ok_iff.mp signed
  rw [mapError_ok_iff, rooted, Except.ok.injEq] at rooted'
  subst rooted'
  exact mapError_ok_iff.mp signed

/-- An attestation passes its indexed check when its signature verifies under its signers' keys. -/
theorem isValidIndexedAttestation_of_fastAggregateVerify_pubkeys {config : Config}
    -- The state `state` and data `data`.
    {state : BeaconState preset fork} {data : AttestationData}
    -- The attestation `attestation`, indices `indices` and signers `signers`.
    {attestation : Attestation preset fork} {indices signers : List ValidatorIndex}
    -- A public key for each validator index, a domain and a root.
    {pubkey : ValidatorIndex → BLSPubkey} {domain : Domain} {root : Root}
    -- The attesters of the attestation are `indices`.
    (computed : getAttestingIndices state attestation = .ok indices)
    -- The attestation has the data `data`.
    (sameData : attestation.data = data)
    -- The attesters are a permutation of the signers.
    (permuted : indices.Perm signers)
    -- There is a signer.
    (nonempty : signers ≠ [])
    -- The registry holds each signer, with its public key.
    (registered : ∀ index ∈ signers, ∃ validator,
      -- The registry holds a validator `validator` at that index.
      getValidator state index = .ok validator ∧
        -- The public key of `validator` is the public key given for that index.
        validator.pubkey = pubkey index)
    -- The attester domain at the target epoch of the data is `domain`.
    (domained :
      getDomain config state DOMAIN_BEACON_ATTESTER (some data.target.epoch) = .ok domain)
    -- The signing root of the data in that domain is `root`.
    (rooted : computeSigningRoot data domain = .ok root)
    -- The signature verifies on the root under the public keys of the signers.
    (verifies : Signatures.fastAggregateVerify (signers.map pubkey).toArray
      (Base.bytesOfVector root) attestation.signature = true) :
    -- The attestation has an indexed form.
    ∃ indexed, getIndexedAttestation state attestation = .ok indexed ∧
      -- That form passes the check with the BLS checks.
      isValidIndexedAttestation config .bls state indexed = .ok true := by
  obtain ⟨indexed, indexedOf, sameIndices, indexedData, indexedSignature⟩ :=
    getIndexedAttestation_of_getAttestingIndices computed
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
      (Base.bytesOfVector root) attestation.signature = true :=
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
  rw [ite_eq_right passes, keysOf]
  simpa only [indexedData, sameData, domained, rooted, liftAccessor, liftSsz, Except.mapError,
    bind, Except.bind, pure, Except.pure, SignatureChecks.bls, indexedSignature]
    using congrArg (Except.ok (ε := TransitionError)) verifiesSorted

/-- An attestation passes its indexed check when its signature verifies under its signers' keys. -/
theorem isValidIndexedAttestation_of_fastAggregateVerify {config : Config}
    -- The state `state` and data `data`.
    {state : BeaconState preset fork} {data : AttestationData}
    -- The attestation `attestation`, indices `indices` and signers `signers`.
    {attestation : Attestation preset fork} {indices signers : List ValidatorIndex}
    -- A secret key for each validator index, a domain and a root.
    {key : ValidatorIndex → Signatures.SecretKey} {domain : Domain} {root : Root}
    -- The attesters of the attestation are `indices`.
    (computed : getAttestingIndices state attestation = .ok indices)
    -- The attestation has the data `data`.
    (sameData : attestation.data = data)
    -- The attesters are a permutation of the signers.
    (permuted : indices.Perm signers)
    -- There is a signer.
    (nonempty : signers ≠ [])
    -- The registry holds each signer, with the public key of its secret key.
    (registered : ∀ index ∈ signers, ∃ validator,
      -- The registry holds a validator `validator` at that index.
      getValidator state index = .ok validator ∧
        -- The public key of `validator` is that of the secret key of that index.
        validator.pubkey = Signatures.skToPk (key index))
    -- The attester domain at the target epoch of the data is `domain`.
    (domained :
      getDomain config state DOMAIN_BEACON_ATTESTER (some data.target.epoch) = .ok domain)
    -- The signing root of the data in that domain is `root`.
    (rooted : computeSigningRoot data domain = .ok root)
    -- The signature verifies on the root under the public keys of the signers' secret keys.
    (verifies : Signatures.fastAggregateVerify ((signers.map key).map Signatures.skToPk).toArray
      (Base.bytesOfVector root) attestation.signature = true) :
    -- The attestation has an indexed form.
    ∃ indexed, getIndexedAttestation state attestation = .ok indexed ∧
      -- That form passes the check with the BLS checks.
      isValidIndexedAttestation config .bls state indexed = .ok true :=
  isValidIndexedAttestation_of_fastAggregateVerify_pubkeys (pubkey := fun index =>
    Signatures.skToPk (key index)) computed sameData permuted nonempty registered domained rooted
    (by simpa only [List.map_map, Function.comp_def] using verifies)

/-- With the BLS checks, an indexed attestation that passes its check has a verifying signature. -/
theorem fastAggregateVerify_of_isValidIndexedAttestation {config : Config}
    -- The state `state` and attestation `attestation`.
    {state : BeaconState preset fork} {attestation : Attestation preset fork}
    -- The indexed attestation `indexed`.
    {indexed : IndexedAttestation preset fork}
    -- The indexed attestation is the indexed form of the attestation.
    (indexedOk : getIndexedAttestation state attestation = .ok indexed)
    -- It passes the check with the BLS checks.
    (valid : isValidIndexedAttestation config .bls state indexed = .ok true) :
    -- The attesters of the attestation are some `indices`.
    ∃ indices pubkeys domain root, getAttestingIndices state attestation = .ok indices ∧
      -- There is an attester.
      indices ≠ [] ∧
      -- The registry holds each attester, in order, with its public key in `pubkeys`.
      List.Forall₂ (fun index pubkey => ∃ validator,
        -- The registry holds a validator `validator` at that index.
        getValidator state index = .ok validator ∧
          -- The public key of `validator` is the matching entry of `pubkeys`.
          validator.pubkey = pubkey) indices pubkeys ∧
      -- The attester domain at the target epoch of the data is `domain`.
      getDomain config state DOMAIN_BEACON_ATTESTER (some attestation.data.target.epoch) =
        .ok domain ∧
      -- The signing root of the data in that domain is `root`.
      computeSigningRoot attestation.data domain = .ok root ∧
      -- The signature verifies on the root under those public keys, in that order.
      Signatures.fastAggregateVerify pubkeys.toArray (Base.bytesOfVector root)
          attestation.signature =
        true := by
  obtain ⟨indices, computed, indexedOk⟩ := bind_ok_iff.mp indexedOk
  obtain ⟨indexed', indexedOk', sameIndices, indexedData, indexedSignature⟩ :=
    getIndexedAttestation_of_getAttestingIndices computed
  obtain rfl : indexed = indexed' := by
    unfold getIndexedAttestation at indexedOk'
    rw [computed, ok_bind] at indexedOk'
    exact Except.ok.inj (indexedOk.symm.trans indexedOk')
  -- The check passes on nonempty indices, and on a signature under the keys of those indices.
  have nonempty := (isValidIndexedAttestation_indices valid).1
  obtain ⟨pubkeys, domain, root, keysOk, domained, rooted, verifies⟩ :=
    isValidIndexedAttestation_signature valid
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

/-- Attesters that permute distinct honest signers give an indexed form that passes its check. -/
private theorem indexed_attestation_of_aggregate {config : Config}
    -- The state `state` and data `data`.
    {state : BeaconState preset fork} {data : AttestationData}
    -- The attestation `attestation`, indices `indices` and signers `signers`.
    {attestation : Attestation preset fork} {indices signers : List ValidatorIndex}
    -- The secret key `key` of each validator index, and signatures `signatures`.
    {key : ValidatorIndex → Signatures.SecretKey} {signatures : List BLSSignature}
    -- The domain `domain` and root `root`.
    {domain : Domain} {root : Root}
    -- The attesters of the attestation are `indices`.
    (computed : getAttestingIndices state attestation = .ok indices)
    -- The attestation has the data `data`.
    (sameData : attestation.data = data)
    -- The attesters are a permutation of the signers.
    (permuted : indices.Perm signers)
    -- There is a signer.
    (nonempty : signers ≠ [])
    -- The registry holds each signer, with the public key of its secret key.
    (registered : ∀ index ∈ signers, ∃ validator,
      -- The registry holds a validator `validator` at that index.
      getValidator state index = .ok validator ∧
        -- The public key of `validator` is that of the secret key of that index.
        validator.pubkey = Signatures.skToPk (key index))
    -- The attester domain at the target epoch of the data is `domain`.
    (domained :
      getDomain config state DOMAIN_BEACON_ATTESTER (some data.target.epoch) = .ok domain)
    -- The signing root of the data in that domain is `root`.
    (rooted : computeSigningRoot data domain = .ok root)
    -- Each signature, in order, is the BLS signature of the root under a signer's secret key.
    (signed : List.Forall₂ (fun secret signature =>
      Signatures.sign secret (Base.bytesOfVector root) = .ok signature)
          (signers.map key) signatures)
    -- The secret keys of the signers do not sum to zero.
    (sum : ((signers.map key).map (·.val)).sum ≠ 0)
    -- The signature of the attestation is the aggregate of the signatures.
    (aggregated : Signatures.aggregate signatures.toArray =
      .ok attestation.signature) :
    -- The attestation has an indexed form.
    ∃ indexed, getIndexedAttestation state attestation = .ok indexed ∧
      -- That form passes the check with the BLS checks.
      isValidIndexedAttestation config .bls state indexed = .ok true :=
  isValidIndexedAttestation_of_fastAggregateVerify computed sameData permuted nonempty
    registered domained rooted (Signatures.fastAggregateVerify_aggregate_of_forall₂
      signed (by simpa using nonempty) sum aggregated)

/-- Before Electra, an aggregate of distinct honest attesters passes the indexed signature check. -/
theorem isValidIndexedAttestation_constructAggregate {config : Config}
    -- A state, a fork before Electra, and attestation data.
    {state : BeaconState preset fork} {before : fork < .pectra} {data : AttestationData}
    -- Some signers, with a secret key for each validator index.
    {signers : List ValidatorIndex} {key : ValidatorIndex → Signatures.SecretKey}
    -- The attestations `attestations` and aggregate `aggregate`.
    {attestations : List (Attestation preset fork)} {aggregate : Attestation preset fork}
    -- The attestations on the data are, in order, those that the signers build honestly.
    (honest : List.Forall₂ (fun index attestation =>
      constructAttestation config state before data index (key index) = .ok attestation)
        signers (attestations.filter (·.data = data)))
    -- The signers are distinct.
    (distinct : signers.Nodup)
    -- The registry holds each signer, with the public key of its secret key.
    (registered : ∀ index ∈ signers, ∃ validator,
      -- The registry holds a validator `validator` at that index.
      getValidator state index = .ok validator ∧
        -- The public key of `validator` is that of the secret key of that index.
        validator.pubkey = Signatures.skToPk (key index))
    -- The secret keys of the signers do not sum to zero.
    (sum : ((signers.map key).map (·.val)).sum ≠ 0)
    -- The aggregate is built on the data from the attestations.
    (built : constructAggregate state before data attestations = .ok aggregate) :
    -- The aggregate has an indexed form.
    ∃ indexed, getIndexedAttestation state aggregate = .ok indexed ∧
      -- That form passes the check with the BLS checks.
      isValidIndexedAttestation config .bls state indexed = .ok true := by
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
      (signers.map key) ((attestations.filter (·.data = data)).map (·.signature)) := by
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact honest.imp fun _ _ made =>
      sign_of_getAttestationSignature domained rooted
        (constructAttestation_spec made).choose_spec.2.2.2.2
  apply indexed_attestation_of_aggregate computed sameData permuted nonempty registered
    domained rooted signed sum
  rw [getAggregateSignature, blsAggregateSignatures_eq_ok_some_iff] at aggregateSignature
  simpa only [List.map_map, Function.comp_def] using aggregateSignature.1

/-- A single attestation holds its signer's index, committee, data and signature. -/
theorem constructSingleAttestation_spec {config : Config} {state : BeaconState preset fork}
    {data : AttestationData} {committeeIndex : CommitteeIndex} {index : ValidatorIndex}
    {key : Signatures.SecretKey} {single : SingleAttestation}
    (made : constructSingleAttestation config state data committeeIndex index key = .ok single) :
    single.attesterIndex = index ∧ single.data = data ∧
      single.committeeIndex = committeeIndex ∧
      getAttestationSignature config state data key = .ok single.signature := by
  unfold constructSingleAttestation at made
  obtain ⟨signature, signed, made⟩ := bind_ok_iff.mp made
  simp only [pure, Except.pure, Except.ok.injEq] at made
  subst made
  exact ⟨rfl, rfl, rfl, signed⟩

/-- From Electra, an aggregate of distinct honest single attesters passes its indexed check. -/
theorem isValidIndexedAttestation_constructAggregateOfSingleAttestations {config : Config}
    -- The state `state` and data `data`, and the fork is Electra or later.
    {state : BeaconState preset fork} (electra : .pectra ≤ fork) {data : AttestationData}
    -- The committee index `committeeIndex` and signers `signers`.
    {committeeIndex : CommitteeIndex} {signers : List ValidatorIndex}
    -- The secret key `key` of each validator index, and singles `singles`.
    {key : ValidatorIndex → Signatures.SecretKey} {singles : List SingleAttestation}
    -- The aggregate `aggregate`.
    {aggregate : Attestation preset fork}
    -- The singles on the data and committee are, in order, those that the signers build honestly.
    (honest : List.Forall₂ (fun index single =>
      constructSingleAttestation config state data committeeIndex index (key index) = .ok single)
        signers (singles.filter fun single =>
          single.data = data ∧ single.committeeIndex = committeeIndex))
    -- The signers are distinct.
    (distinct : signers.Nodup)
    -- The registry holds each signer, with the public key of its secret key.
    (registered : ∀ index ∈ signers, ∃ validator,
      -- The registry holds a validator `validator` at that index.
      getValidator state index = .ok validator ∧
        -- The public key of `validator` is that of the secret key of that index.
        validator.pubkey = Signatures.skToPk (key index))
    -- The secret keys of the signers do not sum to zero.
    (sum : ((signers.map key).map (·.val)).sum ≠ 0)
    -- The aggregate is built on the data and the committee from the single attestations.
    (built : constructAggregateOfSingleAttestations state data committeeIndex singles =
      .ok aggregate) :
    -- The aggregate has an indexed form.
    ∃ indexed, getIndexedAttestation state aggregate = .ok indexed ∧
      -- That form passes the check with the BLS checks.
      isValidIndexedAttestation config .bls state indexed = .ok true := by
  obtain ⟨_, _, _, _, _, sameData, _, aggregateSignature⟩ :=
    constructAggregateOfSingleAttestations_spec built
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
  obtain ⟨_, _, _, signedOne⟩ := constructSingleAttestation_spec made
  obtain ⟨domain, root, domained, rooted⟩ := attestation_signing_root signedOne
  have signed : List.Forall₂ (fun secret signature =>
      Signatures.sign secret (Base.bytesOfVector root) = .ok signature)
      (signers.map key) ((singles.filter fun single =>
        single.data = data ∧ single.committeeIndex = committeeIndex).map (·.signature)) := by
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact honest.imp fun _ _ made =>
      sign_of_getAttestationSignature domained rooted (constructSingleAttestation_spec made).2.2.2
  apply indexed_attestation_of_aggregate computed sameData permuted nonempty registered
    domained rooted signed sum
  simpa only [List.map_map, Function.comp_def] using aggregateSignature

/-- Before Electra, the topic accepts an honest aggregate in its committee on its other checks. -/
theorem validateAggregateInCommittee_constructAggregate_eq_accept {config : Config}
    -- The state of the construction, a fork before Electra, and attestation data.
    {state : BeaconState preset fork} {before : fork < .pectra} {data : AttestationData}
    -- Some signers, with a secret key for each validator index.
    {signers : List ValidatorIndex} {key : ValidatorIndex → Signatures.SecretKey}
    -- The attestations `attestations`.
    {attestations : List (Attestation preset fork)}
    -- The seen record `seen`, store `store` and payload statuses `statuses`.
    {seen : Seen} {store : Store preset fork} {statuses : PayloadStatuses}
    -- The signed aggregate `signed` and committee index `index`.
    {signed : SignedAggregateAndProof preset fork} {index : CommitteeIndex}
    -- The time `currentTimeMs`, root `root` and committee `committee`.
    {currentTimeMs : UInt64} {root : Root} {committee : Array ValidatorIndex}
    -- The attesters `participants`, aggregator `aggregator`, results `selected` and `byAggregator`.
    {participants : List ValidatorIndex} {aggregator : Validator} {selected byAggregator : Bool}
    -- The clock outcome `time`, vote outcome `ancestry` and head state `current`.
    {time ancestry : ValidationResult} {current : BeaconState preset fork}
    -- The attestations on the data are, in order, those that the signers build honestly.
    (honest : List.Forall₂ (fun validatorIndex attestation =>
      constructAttestation config state before data validatorIndex (key validatorIndex) =
        .ok attestation) signers (attestations.filter (·.data = data)))
    -- The signers are distinct.
    (distinct : signers.Nodup)
    -- The registry holds each signer, with the public key of its secret key.
    (registered : ∀ validatorIndex ∈ signers, ∃ validator,
      getValidator state validatorIndex = .ok validator ∧
        validator.pubkey = Signatures.skToPk (key validatorIndex))
    -- The secret keys of the signers do not sum to zero.
    (sum : ((signers.map key).map (·.val)).sum ≠ 0)
    -- The aggregate is built on the data from the attestations.
    (built : constructAggregate state before data attestations = .ok signed.message.aggregate)
    -- The root of the data is `root`.
    (rootOf : SszType.hashTreeRoot signed.message.aggregate.data = .ok root)
    -- The head state of the store is `current`.
    (atHead : store.headState config = .ok current)
    -- The voted block's state, advanced to the target epoch, is the state of the construction.
    (head : store.blockStateAtEpoch config .bls signed.message.aggregate.data.beaconBlockRoot
      signed.message.aggregate.data.target.epoch = .ok state)
    -- The check of the clock on the slot of the vote gives `time`.
    (clock : voteTimeOutcome config store signed.message.aggregate.data.slot currentTimeMs
      "aggregate slot is from a future slot"
      "aggregate epoch is not current or previous epoch" = .ok time)
    -- The committee of the index at the slot is `committee`.
    (committeeOf : getBeaconCommittee state signed.message.aggregate.data.slot index =
      .ok committee)
    -- The attesters of the aggregate are `participants`.
    (participantsOf : getAttestingIndices state signed.message.aggregate = .ok participants)
    -- The registry holds `aggregator` at the index of the aggregator.
    (found : state.validators.data[signed.message.aggregatorIndex.toNat]? = some aggregator)
    -- The check of the selection proof on the slot gives `selected`.
    (selectedOf : isValidSignatureAtEpoch config .bls state DOMAIN_SELECTION_PROOF
      signed.message.aggregate.data.target.epoch signed.message.aggregate.data.slot
      aggregator.pubkey signed.message.selectionProof = .ok selected)
    -- The check of the signature of the aggregator on its message gives `byAggregator`.
    (signedOf : isValidSignatureAtEpoch config .bls state DOMAIN_AGGREGATE_AND_PROOF
      signed.message.aggregate.data.target.epoch signed.message aggregator.pubkey
      signed.signature = .ok byAggregator)
    -- The checks of the target, of finality and, from Gloas, of the payload give `ancestry`.
    (ancestryOf : voteOutcome store statuses signed.message.aggregate.data = .ok ancestry) :
    -- The topic accepts it exactly when its checks but that of the aggregate signature pass.
    validateAggregateInCommittee config .bls seen store statuses signed index currentTimeMs =
        .ok accept ↔
      -- No aggregate seen for the same data and committee sets every bit that this one sets.
      isNonStrictSuperset (seen.aggregateBitsFor (aggregateKey fork root index))
          signed.message.aggregate.aggregationBits.bits.toList = false ∧
        -- No aggregate of the aggregator was seen for the target epoch.
        (signed.message.aggregate.data.target.epoch, signed.message.aggregatorIndex) ∉
          seen.aggregatorEpochs ∧
        -- The store knows the block voted for.
        signed.message.aggregate.data.beaconBlockRoot ∈ store.blocks ∧
        -- The store holds the state of that block.
        signed.message.aggregate.data.beaconBlockRoot ∈ store.blockStates ∧
        -- The committee index is below the count of the head state, in the target epoch.
        index < getCommitteeCountPerSlot current signed.message.aggregate.data.target.epoch ∧
        -- The clock allows the slot of the vote.
        time = accept ∧
        -- The target epoch is the epoch of the slot.
        signed.message.aggregate.data.target.epoch =
          computeEpochAtSlot preset signed.message.aggregate.data.slot ∧
        -- The committee index is below the count of the voted block's state, in the target epoch.
        index < getCommitteeCountPerSlot state signed.message.aggregate.data.target.epoch ∧
        -- The aggregate has one bit for each member of the committee.
        signed.message.aggregate.aggregationBits.bits.size = committee.size ∧
        -- The aggregate has a participant.
        participants ≠ [] ∧
        -- The selection proof selects the aggregator, for the size of the committee.
        isAggregator committee.size signed.message.selectionProof = true ∧
        -- The aggregator is a member of the committee.
        signed.message.aggregatorIndex ∈ committee ∧
        -- The selection proof verifies.
        selected = true ∧
        -- The signature of the aggregator on its message verifies.
        byAggregator = true ∧
        -- The checks of the target, the finalized checkpoint and, from Gloas, the payload accept.
        ancestry = accept := by
  obtain ⟨indexed, indexedOf, signature⟩ :=
    isValidIndexedAttestation_constructAggregate honest distinct registered sum built
  simpa using validateAggregateInCommittee_eq_accept rootOf atHead head clock committeeOf
    participantsOf found selectedOf signedOf indexedOf signature ancestryOf

/-- From Electra, the topic accepts an honest aggregate in its committee on its other checks. -/
theorem validateAggregateInCommittee_constructAggregateOfSingleAttestations_eq_accept
    -- The configuration `config` and state `state`, and the fork is Electra or later.
    {config : Config} {state : BeaconState preset fork} (electra : .pectra ≤ fork)
    -- The data `data`, committee index `committeeIndex` and signers `signers`.
    {data : AttestationData} {committeeIndex : CommitteeIndex} {signers : List ValidatorIndex}
    -- A secret key for each validator index, and some single attestations.
    {key : ValidatorIndex → Signatures.SecretKey} {singles : List SingleAttestation}
    -- The seen record `seen`, store `store` and payload statuses `statuses`.
    {seen : Seen} {store : Store preset fork} {statuses : PayloadStatuses}
    -- The signed aggregate `signed` and committee index `index`.
    {signed : SignedAggregateAndProof preset fork} {index : CommitteeIndex}
    -- The time `currentTimeMs`, root `root` and committee `committee`.
    {currentTimeMs : UInt64} {root : Root} {committee : Array ValidatorIndex}
    -- The attesters `participants`, aggregator `aggregator`, results `selected` and `byAggregator`.
    {participants : List ValidatorIndex} {aggregator : Validator} {selected byAggregator : Bool}
    -- The clock outcome `time`, vote outcome `ancestry` and head state `current`.
    {time ancestry : ValidationResult} {current : BeaconState preset fork}
    -- The singles on the data and committee are, in order, those that the signers build honestly.
    (honest : List.Forall₂ (fun validatorIndex single =>
      constructSingleAttestation config state data committeeIndex validatorIndex
        (key validatorIndex) = .ok single) signers (singles.filter fun single =>
          single.data = data ∧ single.committeeIndex = committeeIndex))
    -- The signers are distinct.
    (distinct : signers.Nodup)
    -- The registry holds each signer, with the public key of its secret key.
    (registered : ∀ validatorIndex ∈ signers, ∃ validator,
      getValidator state validatorIndex = .ok validator ∧
        validator.pubkey = Signatures.skToPk (key validatorIndex))
    -- The secret keys of the signers do not sum to zero.
    (sum : ((signers.map key).map (·.val)).sum ≠ 0)
    -- The aggregate is built on the data and the committee from the single attestations.
    (built : constructAggregateOfSingleAttestations state data committeeIndex singles =
      .ok signed.message.aggregate)
    -- The root of the data is `root`.
    (rootOf : SszType.hashTreeRoot signed.message.aggregate.data = .ok root)
    -- The head state of the store is `current`.
    (atHead : store.headState config = .ok current)
    -- The voted block's state, advanced to the target epoch, is the state of the construction.
    (head : store.blockStateAtEpoch config .bls signed.message.aggregate.data.beaconBlockRoot
      signed.message.aggregate.data.target.epoch = .ok state)
    -- The check of the clock on the slot of the vote gives `time`.
    (clock : voteTimeOutcome config store signed.message.aggregate.data.slot currentTimeMs
      "aggregate slot is from a future slot"
      "aggregate epoch is not current or previous epoch" = .ok time)
    -- The committee of the index at the slot is `committee`.
    (committeeOf : getBeaconCommittee state signed.message.aggregate.data.slot index =
      .ok committee)
    -- The attesters of the aggregate are `participants`.
    (participantsOf : getAttestingIndices state signed.message.aggregate = .ok participants)
    -- The registry holds `aggregator` at the index of the aggregator.
    (found : state.validators.data[signed.message.aggregatorIndex.toNat]? = some aggregator)
    -- The check of the selection proof on the slot gives `selected`.
    (selectedOf : isValidSignatureAtEpoch config .bls state DOMAIN_SELECTION_PROOF
      signed.message.aggregate.data.target.epoch signed.message.aggregate.data.slot
      aggregator.pubkey signed.message.selectionProof = .ok selected)
    -- The check of the signature of the aggregator on its message gives `byAggregator`.
    (signedOf : isValidSignatureAtEpoch config .bls state DOMAIN_AGGREGATE_AND_PROOF
      signed.message.aggregate.data.target.epoch signed.message aggregator.pubkey
      signed.signature = .ok byAggregator)
    -- The checks of the target, of finality and, from Gloas, of the payload give `ancestry`.
    (ancestryOf : voteOutcome store statuses signed.message.aggregate.data = .ok ancestry) :
    -- The topic accepts it exactly when its checks but that of the aggregate signature pass.
    validateAggregateInCommittee config .bls seen store statuses signed index currentTimeMs =
        .ok accept ↔
      -- No aggregate seen for the same data and committee sets every bit that this one sets.
      isNonStrictSuperset (seen.aggregateBitsFor (aggregateKey fork root index))
          signed.message.aggregate.aggregationBits.bits.toList = false ∧
        -- No aggregate of the aggregator was seen for the target epoch.
        (signed.message.aggregate.data.target.epoch, signed.message.aggregatorIndex) ∉
          seen.aggregatorEpochs ∧
        -- The store knows the block voted for.
        signed.message.aggregate.data.beaconBlockRoot ∈ store.blocks ∧
        -- The store holds the state of that block.
        signed.message.aggregate.data.beaconBlockRoot ∈ store.blockStates ∧
        -- The committee index is below the count of the head state, in the target epoch.
        index < getCommitteeCountPerSlot current signed.message.aggregate.data.target.epoch ∧
        -- The clock allows the slot of the vote.
        time = accept ∧
        -- The target epoch is the epoch of the slot.
        signed.message.aggregate.data.target.epoch =
          computeEpochAtSlot preset signed.message.aggregate.data.slot ∧
        -- The committee index is below the count of the voted block's state, in the target epoch.
        index < getCommitteeCountPerSlot state signed.message.aggregate.data.target.epoch ∧
        -- The aggregate has one bit for each member of the committee.
        signed.message.aggregate.aggregationBits.bits.size = committee.size ∧
        -- The aggregate has a participant.
        participants ≠ [] ∧
        -- The selection proof selects the aggregator, for the size of the committee.
        isAggregator committee.size signed.message.selectionProof = true ∧
        -- The aggregator is a member of the committee.
        signed.message.aggregatorIndex ∈ committee ∧
        -- The selection proof verifies.
        selected = true ∧
        -- The signature of the aggregator on its message verifies.
        byAggregator = true ∧
        -- The checks of the target, the finalized checkpoint and, from Gloas, the payload accept.
        ancestry = accept := by
  obtain ⟨indexed, indexedOf, signature⟩ :=
    isValidIndexedAttestation_constructAggregateOfSingleAttestations electra honest distinct
      registered sum built
  simpa using validateAggregateInCommittee_eq_accept rootOf atHead head clock committeeOf
    participantsOf found selectedOf signedOf indexedOf signature ancestryOf

end EthLib.Consensus
