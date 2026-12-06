module

public import EthLib.Consensus.Proofs.HonestAggregation
public import EthLib.Consensus.Transition.Block
import EthLib.Cryptography.Proofs.Bls.AggregatePerm
import EthLib.Consensus.Proofs.Gossip.Attestation
import EthLib.Consensus.Proofs.HonestValidator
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
    Signatures.sign key (Base.packBytes root) = .ok signature := by
  unfold getAttestationSignature signAtEpoch at signed
  obtain ⟨domain', domained', signed⟩ := bind_ok_iff.mp signed
  rw [mapError_ok_iff, domained, Except.ok.injEq] at domained'
  subst domained'
  obtain ⟨root', rooted', signed⟩ := bind_ok_iff.mp signed
  rw [mapError_ok_iff, rooted, Except.ok.injEq] at rooted'
  subst rooted'
  exact mapError_ok_iff.mp signed

/-- An attestation passes its indexed check when its signature verifies under its signers' keys.

Its attesters must permute distinct signers, whose keys the registry holds.

The signature must verify under those keys, on the signing root of the data.

From Gloas, the number of signers must also fit the bound of the check.

This holds before PQ, while attestations carry a BLS signature. -/
theorem isValidIndexedAttestation_of_fastAggregateVerify {config : Config}
    {state : BeaconState preset fork} {data : AttestationData}
    {attestation : Attestation preset fork} {indices signers : List ValidatorIndex}
    {key : ValidatorIndex → Signatures.SecretKey} {domain : Domain} {root : Root}
    (before : fork < .pq)
    (computed : getAttestingIndices config state attestation = .ok indices)
    (sameData : attestation.data = data) (permuted : indices.Perm signers)
    (nonempty : signers ≠ [])
    (bounded : .glamsterdam ≤ fork → signers.length ≤ maxAttesters preset fork)
    (registered : ∀ index ∈ signers, ∃ validator,
      getValidator state index = .ok validator ∧ validator.pubkey = Signatures.skToPk (key index))
    (domained :
      getDomain config state DOMAIN_BEACON_ATTESTER (some data.target.epoch) = .ok domain)
    (rooted : computeSigningRoot data domain = .ok root)
    (verifies : Signatures.fastAggregateVerify ((signers.map key).map Signatures.skToPk).toArray
      (Base.packBytes root) (attestation.signature before) = true) :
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
        .ok ((indices.map fun index => Signatures.skToPk (key index)).toArray) := by
    rw [Array.mapM_eq_mapM_toList]
    have mapped := mapM_eq_ok_map (xs := indices)
      (f := fun index => do
        return (← liftAccessor (getValidator state index)).pubkey)
      (g := fun index => Signatures.skToPk (key index)) fun index member => by
        obtain ⟨validator, found, owned⟩ :=
          registered index (permuted.mem_iff.mp member)
        simp only [found, liftAccessor, Except.mapError, bind, Except.bind, pure, Except.pure,
          owned]
    rw [mapped]
    rfl
  -- In that order, the keys are a permutation of the signers' keys in the order of their votes.
  --
  -- Fast aggregate verification does not depend on that order.
  have permutes := Signatures.fastAggregateVerify_skToPk_perm (permuted.map key)
    (Base.packBytes root) (attestation.signature before)
  have verifiesSorted : Signatures.fastAggregateVerify
      ((indices.map fun index => Signatures.skToPk (key index)).toArray)
      (Base.packBytes root) (attestation.signature before) = true := by
    simpa only [List.map_map, Function.comp_def] using permutes.trans verifies
  refine ⟨indexed, indexedOf, ?_⟩
  unfold isValidIndexedAttestation
  have readIndices : indexed.attestingIndices.data.toList = indices := by
    rw [sameIndices]
  rw [readIndices]
  have passes : ¬ (indices = [] ∨ indices ≠ sortedSet indices ∨
      (.glamsterdam ≤ fork ∧ maxAttesters preset fork < indices.length)) := by
    intro bad
    rcases bad with empty | unsorted | ⟨gloas, over⟩
    · exact nonemptyIndices empty
    · exact unsorted fixed
    · have lengthBound : indices.length ≤ maxAttesters preset fork := by
        rw [permuted.length_eq]
        exact bounded gloas
      exact Nat.not_lt_of_ge lengthBound over
  rw [ite_eq_right passes, dite_eq_left before, keysOf]
  simpa only [indexedData, sameData, domained, rooted, liftAccessor, liftSsz, Except.mapError,
    bind, Except.bind, pure, Except.pure, SignatureChecks.bls, indexedSignature]
    using congrArg (Except.ok (ε := TransitionError)) verifiesSorted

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
    (bounded : .glamsterdam ≤ fork → signers.length ≤ maxAttesters preset fork)
    (registered : ∀ index ∈ signers, ∃ validator,
      getValidator state index = .ok validator ∧ validator.pubkey = Signatures.skToPk (key index))
    (domained :
      getDomain config state DOMAIN_BEACON_ATTESTER (some data.target.epoch) = .ok domain)
    (rooted : computeSigningRoot data domain = .ok root)
    (signed : List.Forall₂ (fun secret signature =>
      Signatures.sign secret (Base.packBytes root) = .ok signature) (signers.map key) signatures)
    (sum : ((signers.map key).map (·.val)).sum ≠ 0)
    (aggregated : Signatures.aggregate signatures.toArray =
      .ok (attestation.signature before)) :
    ∃ indexed, getIndexedAttestation config state attestation (.absent before) = .ok indexed ∧
      isValidIndexedAttestation config .bls state indexed = .ok true :=
  isValidIndexedAttestation_of_fastAggregateVerify before computed sameData permuted nonempty
    bounded registered domained rooted (Signatures.fastAggregateVerify_aggregate_of_forall₂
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
      Signatures.sign secret (Base.packBytes root) = .ok signature)
      (signers.map key) ((attestations.filter (·.data = data)).map (·.signature bls)) := by
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact honest.imp fun _ _ made =>
      sign_of_getAttestationSignature domained rooted
        (constructAttestation_spec made).choose_spec.2.2.2.2
  have bounded : .glamsterdam ≤ fork → signers.length ≤ maxAttesters preset fork := by
    intro gloas
    exact False.elim (Nat.not_le_of_lt before (le_trans (by decide) gloas))
  apply indexed_attestation_of_aggregate bls computed sameData permuted nonempty bounded
    registered domained rooted signed sum
  rw [getAggregateSignature, blsAggregateSignatures_eq_ok_some_iff] at aggregateSignature
  simpa only [List.map_map, Function.comp_def] using aggregateSignature.1

/-- A single attestation holds its signer's index, committee, data and signature.

The signature is BLS before PQ, and leanXMSS from PQ. -/
theorem constructSingleAttestation_spec {config : Config} {state : BeaconState preset fork}
    {prover : XMSSProver} {data : AttestationData} {committeeIndex : CommitteeIndex}
    {index : ValidatorIndex} {key : Until .pq fork Signatures.SecretKey}
    {xmssKey : Since .pq fork Bytes32} {single : SingleAttestation fork}
    (made : constructSingleAttestation config state prover data committeeIndex index key xmssKey =
      .ok single) :
    single.attesterIndex = index ∧ single.data = data ∧
      single.committeeIndex = committeeIndex ∧
      (∀ before : fork < .pq,
        getAttestationSignature config state data (key before) = .ok (single.signature before)) ∧
      ∀ pq : .pq ≤ fork, getAttestationXmssSignature config state prover data (xmssKey pq) =
        .ok (single.xmssSignature pq) := by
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
    {single : SingleAttestation fork} {pubkey : BLSPubkey} {xmssPubkey : XMSSPubkey}
    {leaf : UInt64} (pq : .pq ≤ fork)
    (leafOk : computeXmssAttestationLeafIndex data.target.epoch = .ok leaf)
    (keyPair : ∀ root,
      checks.xmss.verify xmssPubkey root (prover.sign (xmssKey pq) leaf root) = true)
    (made : constructSingleAttestation config state prover data committeeIndex index key xmssKey =
      .ok single) :
    isValidForkSignatureAtEpoch config checks state DOMAIN_BEACON_ATTESTER data.target.epoch data
      pubkey xmssPubkey single.signature single.xmssSignature = .ok true :=
  isValidForkSignatureAtEpoch_of_xmssSignAtEpoch pq leafOk keyPair
    ((constructSingleAttestation_spec made).2.2.2.2 pq)

/-- Before PQ a single attestation that its attester makes passes the BLS check of its signature.

The checks are the BLS checks. -/
theorem isValidForkSignatureAtEpoch_constructSingleAttestation_of_lt_pq
    {state : BeaconState preset fork} {prover : XMSSProver} {data : AttestationData}
    {committeeIndex : CommitteeIndex} {index : ValidatorIndex}
    {key : Until .pq fork Signatures.SecretKey} {xmssKey : Since .pq fork Bytes32}
    {single : SingleAttestation fork} {xmssPubkey : XMSSPubkey} (before : fork < .pq)
    (made : constructSingleAttestation config state prover data committeeIndex index key xmssKey =
      .ok single) :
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

/-- From Electra, an aggregate of distinct honest single attesters passes its indexed check.

The registry must hold each signer's public key, and their secret keys must not sum to zero.

From Gloas, the number of signers must fit the bound of the check. -/
theorem isValidIndexedAttestation_constructAggregateOfSingleAttestations {config : Config}
    {state : BeaconState preset fork} (electra : .pectra ≤ fork) {data : AttestationData}
    {committeeIndex : CommitteeIndex} {signers : List ValidatorIndex}
    {key : ValidatorIndex → Signatures.SecretKey} {prover : XMSSProver}
    {xmssKey : ValidatorIndex → Since .pq fork Bytes32} {singles : List (SingleAttestation fork)}
    {aggregate : Attestation preset fork}
    (honest : List.Forall₂ (fun index single =>
      constructSingleAttestation config state prover data committeeIndex index (fun _ => key index)
        (xmssKey index) = .ok single)
        signers (singles.filter fun single =>
          single.data = data ∧ single.committeeIndex = committeeIndex))
    (distinct : signers.Nodup)
    (registered : ∀ index ∈ signers, ∃ validator,
      getValidator state index = .ok validator ∧ validator.pubkey = Signatures.skToPk (key index))
    (sum : ((signers.map key).map (·.val)).sum ≠ 0)
    (bounded : .glamsterdam ≤ fork → signers.length ≤ maxAttesters preset fork)
    (built : constructAggregateOfSingleAttestations config state data committeeIndex singles =
      .ok aggregate) :
    ∃ indexed, getIndexedAttestation config state aggregate
        (.absent (lt_pq_of_constructAggregateOfSingleAttestations built)) = .ok indexed ∧
      isValidIndexedAttestation config .bls state indexed = .ok true := by
  obtain ⟨_, _, _, _, _, sameData, _, before, aggregateSignature⟩ :=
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
  obtain ⟨_, _, _, signedOne, -⟩ := constructSingleAttestation_spec made
  obtain ⟨domain, root, domained, rooted⟩ := attestation_signing_root (signedOne before)
  have signed : List.Forall₂ (fun secret signature =>
      Signatures.sign secret (Base.packBytes root) = .ok signature)
      (signers.map key) ((singles.filter fun single =>
        single.data = data ∧ single.committeeIndex = committeeIndex).map
          (·.signature before)) := by
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact honest.imp fun _ _ made => sign_of_getAttestationSignature domained rooted
      ((constructSingleAttestation_spec made).2.2.2.1 before)
  apply indexed_attestation_of_aggregate before computed sameData permuted nonempty bounded
    registered domained rooted signed sum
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
    {seen : Seen} {store : Store preset fork} {statuses : PayloadStatuses}
    {signed : SignedAggregateAndProof preset fork} {index : CommitteeIndex}
    {currentTimeMs : UInt64} {root : Root} {committee : Array ValidatorIndex}
    {participants : List ValidatorIndex} {aggregator : Validator} {selected byAggregator : Bool}
    {time ancestry : ValidationResult}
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
    (head : store.blockStateAtEpoch config .bls signed.message.aggregate.data.beaconBlockRoot
      signed.message.aggregate.data.target.epoch = .ok state)
    (clock : voteTimeOutcome config store signed.message.aggregate.data.slot currentTimeMs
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
    (ancestryOf : voteOutcome store statuses signed.message.aggregate.data = .ok ancestry) :
    validateAggregateInCommittee config .bls seen store statuses signed index currentTimeMs =
        .ok accept ↔
      isNonStrictSuperset (seen.aggregateBitsFor (aggregateKey fork root index))
          signed.message.aggregate.aggregationBits.bits.toList = false ∧
        (signed.message.aggregate.data.target.epoch, signed.message.aggregatorIndex) ∉
          seen.aggregatorEpochs ∧
        signed.message.aggregate.data.beaconBlockRoot ∈ store.blocks ∧
        signed.message.aggregate.data.beaconBlockRoot ∈ store.blockStates ∧
        index < getCommitteeCountPerSlot config state signed.message.aggregate.data.target.epoch ∧
        time = accept ∧
        signed.message.aggregate.data.target.epoch =
          computeEpochAtSlot preset signed.message.aggregate.data.slot ∧
        signed.message.aggregate.aggregationBits.bits.size = committee.size ∧
        participants ≠ [] ∧
          isAggregator committee.size (signed.message.selectionProof bls) = true ∧
        signed.message.aggregatorIndex ∈ committee ∧ selected = true ∧ byAggregator = true ∧
        ancestry = accept := by
  obtain ⟨indexed, indexedOf, signature⟩ :=
    isValidIndexedAttestation_constructAggregate honest distinct registered sum built
  simpa using validateAggregateInCommittee_eq_accept bls rootOf head clock committeeOf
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
    {xmssKey : ValidatorIndex → Since .pq fork Bytes32} {singles : List (SingleAttestation fork)}
    {seen : Seen} {store : Store preset fork} {statuses : PayloadStatuses}
    {signed : SignedAggregateAndProof preset fork} {index : CommitteeIndex}
    {currentTimeMs : UInt64} {root : Root} {committee : Array ValidatorIndex}
    {participants : List ValidatorIndex} {aggregator : Validator} {selected byAggregator : Bool}
    {time ancestry : ValidationResult}
    (honest : List.Forall₂ (fun validatorIndex single =>
      constructSingleAttestation config state prover data committeeIndex validatorIndex
        (fun _ => key validatorIndex) (xmssKey validatorIndex) = .ok single) signers (singles.filter fun single =>
          single.data = data ∧ single.committeeIndex = committeeIndex))
    (distinct : signers.Nodup)
    (registered : ∀ validatorIndex ∈ signers, ∃ validator,
      getValidator state validatorIndex = .ok validator ∧
        validator.pubkey = Signatures.skToPk (key validatorIndex))
    (sum : ((signers.map key).map (·.val)).sum ≠ 0)
    (bounded : .glamsterdam ≤ fork → signers.length ≤ maxAttesters preset fork)
    (built : constructAggregateOfSingleAttestations config state data committeeIndex singles =
      .ok signed.message.aggregate)
    (rootOf : SszType.hashTreeRoot signed.message.aggregate.data = .ok root)
    (head : store.blockStateAtEpoch config .bls signed.message.aggregate.data.beaconBlockRoot
      signed.message.aggregate.data.target.epoch = .ok state)
    (clock : voteTimeOutcome config store signed.message.aggregate.data.slot currentTimeMs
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
    (ancestryOf : voteOutcome store statuses signed.message.aggregate.data = .ok ancestry) :
    validateAggregateInCommittee config .bls seen store statuses signed index currentTimeMs =
        .ok accept ↔
      isNonStrictSuperset (seen.aggregateBitsFor (aggregateKey fork root index))
          signed.message.aggregate.aggregationBits.bits.toList = false ∧
        (signed.message.aggregate.data.target.epoch, signed.message.aggregatorIndex) ∉
          seen.aggregatorEpochs ∧
        signed.message.aggregate.data.beaconBlockRoot ∈ store.blocks ∧
        signed.message.aggregate.data.beaconBlockRoot ∈ store.blockStates ∧
        index < getCommitteeCountPerSlot config state signed.message.aggregate.data.target.epoch ∧
        time = accept ∧
        signed.message.aggregate.data.target.epoch =
          computeEpochAtSlot preset signed.message.aggregate.data.slot ∧
        signed.message.aggregate.aggregationBits.bits.size = committee.size ∧
        participants ≠ [] ∧
          isAggregator committee.size (signed.message.selectionProof bls) = true ∧
        signed.message.aggregatorIndex ∈ committee ∧ selected = true ∧ byAggregator = true ∧
        ancestry = accept := by
  obtain ⟨indexed, indexedOf, signature⟩ :=
    isValidIndexedAttestation_constructAggregateOfSingleAttestations electra honest distinct
      registered sum bounded built
  simpa using validateAggregateInCommittee_eq_accept bls rootOf head clock committeeOf
    participantsOf found selectedOf signedOf indexedOf signature ancestryOf

end EthLib.Consensus
