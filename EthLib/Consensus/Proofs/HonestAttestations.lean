module

public import EthLib.Consensus.Proofs.HonestAggregateSignatures
public import EthLib.Consensus.Proofs.Transition.AttestationAccepted
public import EthLib.Consensus.Proofs.XmssLeaves
import EthLib.Base.Proofs.Forall2
import EthLib.Consensus.Proofs.Accessors
import EthLib.Consensus.Proofs.HonestValidator
import EthLib.Consensus.Proofs.Signing
import EthLib.Consensus.Proofs.Containers.Misc
import EthLib.Consensus.Proofs.Transition.Operations
import EthLib.Cryptography.Proofs.Bls.Signatures
import EthLib.Cryptography.Proofs.Bls.SignaturesCorrect

/-!
# Proofs: the honest attestation of a committee is accepted, and flags its honest members

An aggregator joins the signatures of the honest members of a committee into one attestation.

From Altair, the attestation step of a block in the inclusion window accepts it.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Cryptography.Xmss

variable {preset : Preset} {fork : Base.Fork} {config : Config} {state : BeaconState preset fork}

/-- The members of a committee that are in an honest set, each named once. -/
def honestSigners (honest : Finset ValidatorIndex) (committee : Array ValidatorIndex) :
    List ValidatorIndex :=
  (committee.toList.filter (· ∈ honest)).dedup

/-- From Electra: the single attestations of the honest members of a committee, and their aggregate.

Each honest member signs the data of its slot with its key, in a single attestation.

Before PQ it signs with its BLS key.

From PQ it signs with its leanXMSS key, by the prover, at its leaf for the target epoch.

An honest validator votes once for each target epoch, so that leaf signs one vote.

The aggregate joins those, and marks that one committee in its committee bits. -/
def honestCommitteeAggregate (config : Config) (state : BeaconState preset fork)
    (honest : Finset ValidatorIndex) (key : ValidatorIndex → Signatures.SecretKey)
    (prover : XMSSProver) (xmssKey : ValidatorIndex → Since .pq fork Bytes32)
    (xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64)
    (data : AttestationData) (committeeIndex : CommitteeIndex) :
    Except ValidatorDutyError (List (SingleAttestation fork) × Attestation preset fork) := do
  -- The committee of the given index.
  let committee ← (getBeaconCommittee config state data.slot committeeIndex).mapError .accessor
  -- The single attestation of each honest member.
  let singles ← (honestSigners honest committee).mapM fun index =>
    constructSingleAttestation config state prover data committeeIndex index (fun _ => key index)
      (xmssKey index) (xmssLeaf index data.target.epoch)
  -- Their aggregate.
  let aggregate ← constructAggregateOfSingleAttestations config state data committeeIndex singles
  return (singles, aggregate)

/-- The honest attestation of one committee on some data.

It is the aggregate that an honest aggregator builds once it holds the vote of each honest member.

So it assumes that those votes reach the aggregator in time.

From Electra it names one committee, as [EIP-7549] specifies.

[EIP-7549]: https://eips.ethereum.org/EIPS/eip-7549#consensus-layer
-/
def honestAttestation (config : Config) (state : BeaconState preset fork)
    (honest : Finset ValidatorIndex) (key : ValidatorIndex → Signatures.SecretKey)
    (prover : XMSSProver) (xmssKey : ValidatorIndex → Since .pq fork Bytes32)
    (xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64)
    (data : AttestationData) (committeeIndex : CommitteeIndex) :
    Except ValidatorDutyError (Attestation preset fork) :=
  if electra : .pectra ≤ fork then do
    -- From Electra it is the aggregate of the single attestations of the honest members.
    let built ←
      honestCommitteeAggregate config state honest key prover xmssKey xmssLeaf data committeeIndex
    return built.2
  else do
    have before : fork < .pectra := Nat.lt_of_not_le electra
    -- Before Electra the committee is that of the index of the data.
    --
    -- The given index is not read.
    let committee ← (getBeaconCommittee config state data.slot data.index).mapError .accessor
    -- Each honest member of the committee signs the data of its slot with its key.
    --
    -- Each member sends an attestation with its one bit.
    let singles ← (honestSigners honest committee).mapM fun index =>
      constructAttestation config state before data index (key index)
    -- The aggregate joins them, with a bit for each signer.
    constructAggregate config state before data singles

/-- From Electra, the honest attestation is the aggregate of the honest single attestations. -/
theorem honestAttestation_of_pectra_le (electra : .pectra ≤ fork)
    {honest : Finset ValidatorIndex} {key : ValidatorIndex → Signatures.SecretKey}
    {prover : XMSSProver} {xmssKey : ValidatorIndex → Since .pq fork Bytes32}
    {xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64}
    {data : AttestationData} {committeeIndex : CommitteeIndex} :
    honestAttestation config state honest key prover xmssKey xmssLeaf data committeeIndex = (do
      let committee ← (getBeaconCommittee config state data.slot committeeIndex).mapError .accessor
      let singles ← (honestSigners honest committee).mapM fun index =>
        constructSingleAttestation config state prover data committeeIndex index
          (fun _ => key index) (xmssKey index) (xmssLeaf index data.target.epoch)
      constructAggregateOfSingleAttestations config state data committeeIndex singles) := by
  unfold honestAttestation honestCommitteeAggregate
  rw [dite_eq_left electra]
  simp only [bind_assoc, pure_bind, bind_pure]

/-- A computation that does not fail has a value. -/
private theorem exists_ok_of_not_error {ε α : Type} {result : Except ε α}
    (never : ¬∃ error, result = .error error) : ∃ value, result = .ok value := by
  cases result with
  | error error => exact absurd ⟨error, rfl⟩ never
  | ok value => exact ⟨value, rfl⟩

/-- The signature of attestation data by any key signs one message, fixed by the data.

It is the signing root of the data under the attester domain at its target epoch. -/
private theorem getAttestationSignature_eq (config : Config) (state : BeaconState preset fork)
    (data : AttestationData) : ∃ domain root,
      getDomain config state DOMAIN_BEACON_ATTESTER (some data.target.epoch) = .ok domain ∧
      computeSigningRoot data domain = .ok root ∧
      ∀ key, getAttestationSignature config state data key =
        (Signatures.sign key (bytesOfVector root)).mapError .bls := by
  obtain ⟨domain, domained⟩ :=
    getDomain_total config state DOMAIN_BEACON_ATTESTER (some data.target.epoch)
  obtain ⟨root, rooted⟩ :=
    computeSigningRoot_total data (Serialization.Ssz.SszType.AlwaysSized.sized _) domain
  refine ⟨domain, root, domained, rooted, fun key => ?_⟩
  -- The domain and the root have values, so the signature is that of their message.
  --
  -- Each costly step is replaced by its value before any step is unfolded.
  rw [getAttestationSignature, signAtEpoch, domained, mapError_ok_bind, rooted, mapError_ok_bind]

/-- The honest signers of a committee are its members in the honest set. -/
theorem mem_honestSigners {honest : Finset ValidatorIndex}
    {committee : Array ValidatorIndex} {index : ValidatorIndex} :
    index ∈ honestSigners honest committee ↔ index ∈ committee ∧ index ∈ honest := by
  simp [honestSigners, List.mem_dedup, List.mem_filter]

/-- Signers whose secret keys do not sum to zero are not none. -/
private theorem honestSigners_ne_nil {honest : Finset ValidatorIndex}
    {committee : Array ValidatorIndex} {key : ValidatorIndex → Signatures.SecretKey}
    (sum : (((honestSigners honest committee).map key).map (·.val)).sum ≠ 0) :
    honestSigners honest committee ≠ [] := fun empty => sum (by simp [empty])

/-- Before PQ, a single attestation is built whenever the signature of the data is. -/
private theorem constructSingleAttestation_exists_ok {config : Config} {data : AttestationData}
    {committeeIndex : CommitteeIndex} {index : ValidatorIndex} {key : Signatures.SecretKey}
    {prover : XMSSProver} {xmssKey : Since .pq fork Bytes32} {leafIndex : Since .pq fork UInt64}
    {signature : BLSSignature}
    (before : fork < .pq) (signed : getAttestationSignature config state data key = .ok signature) :
    ∃ single, constructSingleAttestation config state prover data committeeIndex index
      (fun _ => key) xmssKey leafIndex = .ok single :=
  ⟨{ committeeIndex, attesterIndex := index, data, signature := fun _ => signature
     xmssSignature := fun pq => absurd before (Nat.not_lt_of_le pq) },
    by unfold constructSingleAttestation; rw [dite_eq_left before, signed, ok_bind]; rfl⟩

/-- From PQ, a single attestation is built from the domain and the signing root of the data.

Both always have values. -/
private theorem constructSingleAttestation_exists_ok_of_pq_le {config : Config}
    {data : AttestationData} {committeeIndex : CommitteeIndex} {index : ValidatorIndex}
    {key : Until .pq fork Signatures.SecretKey} {prover : XMSSProver}
    {xmssKey : Since .pq fork Bytes32} {leafIndex : Since .pq fork UInt64} {domain : Domain}
    {root : Root} (pq : .pq ≤ fork)
    (domained : getDomain config state DOMAIN_BEACON_ATTESTER (some data.target.epoch) =
      .ok domain)
    (rooted : computeSigningRoot data domain = .ok root) :
    ∃ single, constructSingleAttestation config state prover data committeeIndex index key
      xmssKey leafIndex = .ok single := by
  refine ⟨{ committeeIndex, attesterIndex := index, data
            signature := fun before => absurd pq (Nat.not_le_of_lt before)
            xmssSignature := fun _ => prover.sign (xmssKey pq) (leafIndex pq) (padToMessage root) },
    ?_⟩
  unfold constructSingleAttestation
  split
  · rename_i before
    exact absurd pq (Nat.not_le_of_lt before)
  · unfold getAttestationXmssSignature xmssSignAtEpoch
    simp only [domained, rooted, mapError_ok_bind]
    rfl

/-- Before Electra, the attestation of a member of the committee of the data is built.

The committee must fit the bits of an attestation. -/
private theorem constructAttestation_exists_ok {config : Config} {before : fork < .pectra}
    {data : AttestationData} {index : ValidatorIndex} {key : Signatures.SecretKey}
    {committee : Array ValidatorIndex} {signature : BLSSignature}
    (committeeOk : getBeaconCommittee config state data.slot data.index = .ok committee)
    (member : index ∈ committee) (fits : committee.size ≤ maxAttesters preset fork)
    (signed : getAttestationSignature config state data key = .ok signature) :
    ∃ attestation, constructAttestation config state before data index key = .ok attestation := by
  have inside : committee.idxOf index < committee.size := Array.idxOf_lt_length_of_mem member
  -- The committee and the signature are replaced by their values before any step is unfolded.
  rw [constructAttestation, committeeOk, mapError_ok_bind, signed]
  simp [inside, fits, ok_bind, pure, Except.pure]

/-- Single attestations of signers on the data and the committee are all kept by their filter. -/
private theorem filter_singles_eq {config : Config} {data : AttestationData}
    -- The committee index `committeeIndex` and signers `signers`.
    {committeeIndex : CommitteeIndex} {signers : List ValidatorIndex}
    -- The secret key `key` of each validator index, and singles `singles`.
    {key : ValidatorIndex → Signatures.SecretKey} {singles : List (SingleAttestation fork)}
    {prover : XMSSProver} {xmssKey : ValidatorIndex → Since .pq fork Bytes32}
    {xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64}
    -- The singles are, in order, those that the signers build on the data and the committee.
    (made : List.Forall₂ (fun index single =>
      constructSingleAttestation config state prover data committeeIndex index (fun _ => key index)
        (xmssKey index) (xmssLeaf index data.target.epoch) = .ok single) signers singles) :
    committeeSingles data committeeIndex singles = singles := by
  -- The filter on the data and the committee keeps every single.
  refine List.filter_eq_self.mpr fun single member => ?_
  obtain ⟨index, -, made⟩ := exists_mem_of_forall₂ made.flip member
  obtain ⟨-, sameData, sameIndex, -⟩ := constructSingleAttestation_spec made
  simp [sameData, sameIndex]

/-- Before Electra, attestations of signers on the data are all kept by their filter. -/
private theorem filter_attestations_eq {config : Config} {before : fork < .pectra}
    {data : AttestationData} {signers : List ValidatorIndex}
    {key : ValidatorIndex → Signatures.SecretKey} {attestations : List (Attestation preset fork)}
    (made : List.Forall₂ (fun index attestation =>
      constructAttestation config state before data index (key index) = .ok attestation)
        signers attestations) :
    attestations.filter (·.data = data) = attestations := by
  refine List.filter_eq_self.mpr fun attestation member => ?_
  obtain ⟨index, -, made⟩ := exists_mem_of_forall₂ made.flip member
  obtain ⟨-, -, -, -, sameData, -⟩ := constructAttestation_spec made
  simp [sameData]

/-- The honest attestation of a committee is built when the committee has an honest member. -/
theorem honestAttestation_exists_ok {honest : Finset ValidatorIndex}
    -- The secret key `key` of each validator index, and data `data`.
    {key : ValidatorIndex → Signatures.SecretKey}
    {prover : XMSSProver}
    {xmssKey : ValidatorIndex → Since .pq fork Bytes32}
    {xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64}
    {data : AttestationData}
    -- The committee index `committeeIndex` and committee `committee`.
    {committeeIndex : CommitteeIndex} {committee : Array ValidatorIndex}
    -- Before Electra the data names the committee.
    (indexed : ¬.pectra ≤ fork → data.index = committeeIndex)
    -- The committee of the index at the slot of the data has a value.
    (committeeOk : getBeaconCommittee config state data.slot committeeIndex = .ok committee)
    -- The committee fits the bits of an attestation.
    (fits : committee.size ≤ maxAttesters preset fork)
    -- From Electra the committee index is below the largest number of committees of a slot.
    (below : .pectra ≤ fork → committeeIndex < maxCommitteesPerSlot preset fork)
    -- The committee has an honest member.
    (someSigner : honestSigners honest committee ≠ [])
    -- The signatures of the data by the honest members do not aggregate to the point at infinity.
    (apart : fork < .pq → ∀ domain root,
      getDomain config state DOMAIN_BEACON_ATTESTER (some data.target.epoch) = .ok domain →
      computeSigningRoot data domain = .ok root →
        Signatures.Apart ((honestSigners honest committee).map key) (bytesOfVector root)) :
    -- The honest attestation is built.
    ∃ attestation,
      honestAttestation config state honest key prover xmssKey xmssLeaf data committeeIndex
        = .ok attestation := by
  obtain ⟨domain, root, domained, rooted, signs⟩ := getAttestationSignature_eq config state data
  have apart := fun before : fork < .pq => apart before domain root domained rooted
  -- The message that every key signs.
  generalize bytesOfVector root = message at signs apart
  have nonempty : (honestSigners honest committee).map key ≠ [] := by
    simpa using someSigner
  -- Each key signs the data, since the message has a signature by any key.
  have signed : ∀ index, ∃ signature,
      getAttestationSignature config state data (key index) = .ok signature := fun index => by
    obtain ⟨signature, made⟩ := Signatures.sign_ok (key index) message
    exact ⟨signature, by rw [signs, made]; rfl⟩
  by_cases electra : .pectra ≤ fork
  · rw [honestAttestation_of_pectra_le electra]
    obtain ⟨singles, mapped⟩ := mapM_exists_ok (xs := honestSigners honest committee)
      (f := fun index =>
        constructSingleAttestation config state prover data committeeIndex index
          (fun _ => key index) (xmssKey index) (xmssLeaf index data.target.epoch))
      fun index _ =>
        if before : fork < .pq then constructSingleAttestation_exists_ok before
          (signed index).choose_spec
        else constructSingleAttestation_exists_ok_of_pq_le (Nat.le_of_not_lt before) domained
          rooted
    have made := List.mapM_eq_ok_iff_forall₂.mp mapped
    have kept := filter_singles_eq made
    have aggregated : ∃ aggregate : Attestation preset fork,
        constructAggregateOfSingleAttestations config state data committeeIndex singles =
          .ok aggregate := by
      refine exists_ok_of_not_error fun failed => ?_
      rcases exists_constructAggregateOfSingleAttestations_eq_error_iff.mp failed with
        outside | empty | ⟨error, failedCommittee⟩ | ⟨other, otherOk, fault⟩
      · exact absurd (below electra) (UInt64.not_lt.mpr outside)
      · -- Each honest signer sends a single attestation.
        rw [kept] at empty
        subst empty
        exact someSigner (List.forall₂_nil_right_iff.mp made)
      · rw [committeeOk] at failedCommittee
        cases failedCommittee
      rw [committeeOk, Except.ok.injEq] at otherOk
      subst otherOk
      rw [kept] at fault
      -- Before PQ the signatures are those of one message by the keys.
      have keysSigned (before : fork < .pq) : List.Forall₂
          (fun secret signature => Signatures.sign secret message = .ok signature)
          ((honestSigners honest committee).map key) (singles.map (·.signature before)) := by
        rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
        exact made.imp fun index single made => mapError_ok_iff.mp
          ((signs _).symm.trans ((constructSingleAttestation_spec made).2.2.2.1 before))
      rcases fault with ⟨single, member, outside⟩ | above |
        ⟨before, error, failedAggregate⟩ | ⟨before, infinity⟩
      · -- The attester of a single attestation is an honest member of the committee.
        obtain ⟨index, signer, made⟩ := exists_mem_of_forall₂ made.flip member
        obtain ⟨attester, -⟩ := constructSingleAttestation_spec made
        exact outside (attester ▸ (mem_honestSigners.mp signer).1)
      · exact Nat.not_le_of_lt above fits
      · -- So they aggregate.
        obtain ⟨signature, aggregated⟩ :=
          Signatures.aggregate_sign_exists_ok (keysSigned before) nonempty
        rw [aggregated] at failedAggregate
        cases failedAggregate
      · -- And they do not aggregate to the point at infinity.
        exact apart before _ (keysSigned before) infinity
    obtain ⟨aggregate, aggregated⟩ := aggregated
    exact ⟨aggregate, bind_ok_iff.mpr ⟨committee, mapError_ok_iff.mpr committeeOk,
      bind_ok_iff.mpr ⟨singles, List.mapM_eq_ok_iff_forall₂.mpr made, aggregated⟩⟩⟩
  · unfold honestAttestation
    rw [dite_eq_right electra]
    have before : fork < .pectra := Nat.lt_of_not_le electra
    have beforePq : fork < .pq := Nat.lt_trans before (by decide)
    have apart := apart beforePq
    -- Before Electra the data names the committee, and the committee fits the bits.
    have committeeOk' : getBeaconCommittee config state data.slot data.index = .ok committee :=
      indexed electra ▸ committeeOk
    have fitted : committee.size ≤ maxAttesters preset fork := fits
    obtain ⟨attestations, mapped⟩ := mapM_exists_ok (xs := honestSigners honest committee)
      (f := fun index => constructAttestation config state before data index (key index))
      fun index signer => constructAttestation_exists_ok committeeOk'
        (mem_honestSigners.mp signer).1 fitted (signed index).choose_spec
    have made := List.mapM_eq_ok_iff_forall₂.mp mapped
    have kept := filter_attestations_eq made
    have aggregated : ∃ aggregate,
        constructAggregate config state before data attestations = .ok aggregate := by
      refine exists_ok_of_not_error fun failed => ?_
      rcases exists_constructAggregate_eq_error_iff.mp failed with
        ⟨error, failedCommittee⟩ | ⟨other, otherOk, fault⟩
      · rw [committeeOk'] at failedCommittee
        cases failedCommittee
      rw [committeeOk', Except.ok.injEq] at otherOk
      subst otherOk
      rw [kept] at fault
      -- The signatures are those of one message by the keys.
      have keysSigned : List.Forall₂
          (fun secret signature => Signatures.sign secret message = .ok signature)
          ((honestSigners honest committee).map key)
            (attestations.map (·.signature beforePq)) := by
        rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
        exact made.imp fun index attestation made => mapError_ok_iff.mp
          ((signs _).symm.trans (constructAttestation_spec made).choose_spec.2.2.2.2)
      rcases fault with ⟨attestation, member, sized⟩ | ⟨error, failedAggregate⟩ | infinity
      · -- Each attestation has one bit for each member of the committee.
        obtain ⟨index, -, made⟩ := exists_mem_of_forall₂ made.flip member
        obtain ⟨other, otherOk, -, bits, -⟩ := constructAttestation_spec made
        rw [committeeOk', Except.ok.injEq] at otherOk
        subst otherOk
        exact sized (by simp [bits])
      · -- So they aggregate.
        obtain ⟨signature, aggregated⟩ := Signatures.aggregate_sign_exists_ok keysSigned nonempty
        unfold getAggregateSignature at failedAggregate
        rw [blsAggregateSignatures_eq_error_iff, aggregated] at failedAggregate
        cases failedAggregate
      · -- And they do not aggregate to the point at infinity.
        unfold getAggregateSignature at infinity
        rw [blsAggregateSignatures_eq_ok_none_iff] at infinity
        exact apart _ keysSigned infinity
    obtain ⟨aggregate, aggregated⟩ := aggregated
    exact ⟨aggregate, bind_ok_iff.mpr ⟨committee, mapError_ok_iff.mpr committeeOk',
      bind_ok_iff.mpr ⟨attestations, List.mapM_eq_ok_iff_forall₂.mpr made, aggregated⟩⟩⟩

/-- From PQ a single attestation that is made shows that any BLS key signs its data too.

Its leanXMSS signature reads the domain and the signing root that the BLS signature reads. -/
private theorem getAttestationSignature_exists_of_pq_le {prover : XMSSProver}
    {data : AttestationData} {committeeIndex : CommitteeIndex} {index : ValidatorIndex}
    {key : Until .pq fork Signatures.SecretKey} {xmssKey : Since .pq fork Bytes32}
    {leafIndex : Since .pq fork UInt64}
    {single : SingleAttestation fork} (pq : .pq ≤ fork)
    (made : constructSingleAttestation config state prover data committeeIndex index key xmssKey
      leafIndex = .ok single) (secret : Signatures.SecretKey) :
    ∃ signature, getAttestationSignature config state data secret = .ok signature := by
  obtain ⟨domain, root, domained, rooted, -⟩ :=
    xmssSignAtEpoch_ok ((constructSingleAttestation_spec made).2.2.2.2 pq)
  obtain ⟨signature, signs⟩ := Signatures.sign_ok secret (bytesOfVector root)
  exact ⟨signature, by simp [getAttestationSignature, signAtEpoch, domained, rooted, signs,
    Except.mapError, bind, Except.bind]⟩

/-- From Electra, the honest attestation of a committee, from what it is built of. -/
theorem honestAttestation_spec
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The honest set `honest`.
    {honest : Finset ValidatorIndex}
    -- The secret key `key` of each validator index, and data `data`.
    {key : ValidatorIndex → Signatures.SecretKey}
    {prover : XMSSProver}
    {xmssKey : ValidatorIndex → Since .pq fork Bytes32}
    {xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64}
    {data : AttestationData}
    -- The committee index `committeeIndex` and attestation `attestation`.
    {committeeIndex : CommitteeIndex} {attestation : Attestation preset fork}
    -- The honest attestation of the committee on the data is `attestation`.
    (built : honestAttestation config state honest key prover xmssKey xmssLeaf data committeeIndex
      = .ok attestation) :
    -- The index names a committee at the slot of the data.
    ∃ committee, getBeaconCommittee config state data.slot committeeIndex = .ok committee ∧
      -- The committee bits name that committee alone.
      getCommitteeIndices (attestation.committeeBits electra) = [committeeIndex] ∧
      -- The attestation holds the given data.
      attestation.data = data ∧
      -- It has one bit for each member of the committee, set when that member is honest.
      attestation.aggregationBits.bits =
        Array.ofFn (fun seat : Fin committee.size => decide (committee[seat] ∈ honest)) ∧
      -- The honest signers sign the data, in order, with some signatures.
      ∃ signatures, List.Forall₂ (fun index signature =>
          getAttestationSignature config state data (key index) = .ok signature)
        (honestSigners honest committee) signatures ∧
        ∀ before : fork < .pq,
          -- The signature of the attestation is the aggregate of those signatures.
          Signatures.aggregate signatures.toArray = .ok (attestation.signature before) := by
  rw [honestAttestation_of_pectra_le electra] at built
  obtain ⟨committee, committeeOk, built⟩ := bind_ok_iff.mp built
  rw [mapError_ok_iff] at committeeOk
  obtain ⟨singles, singlesOk, built⟩ := bind_ok_iff.mp built
  have made := List.mapM_eq_ok_iff_forall₂.mp singlesOk
  have kept := filter_singles_eq made
  obtain ⟨-, other, otherOk, -, bits, sameData, -, aggregated⟩ :=
    constructAggregateOfSingleAttestations_spec built
  rw [committeeOk, Except.ok.injEq] at otherOk
  subst otherOk
  -- The signatures of the honest signers on the data.
  obtain ⟨signatures, signed, joint⟩ : ∃ signatures, List.Forall₂ (fun index signature =>
        getAttestationSignature config state data (key index) = .ok signature)
      (honestSigners honest committee) signatures ∧
      ∀ before : fork < .pq,
        Signatures.aggregate signatures.toArray = .ok (attestation.signature before) := by
    by_cases before : fork < .pq
    · refine ⟨singles.map (·.signature before), ?_, fun _ => by
        rw [kept] at aggregated; exact aggregated before⟩
      rw [List.forall₂_map_right_iff]
      exact made.imp fun _ _ singleMade =>
        (constructSingleAttestation_spec singleMade).2.2.2.1 before
    · -- From PQ the single attestations show that the BLS signatures exist.
      obtain ⟨signatures, mapped⟩ := mapM_exists_ok (xs := honestSigners honest committee)
        (f := fun index => getAttestationSignature config state data (key index))
        fun index signer => by
          obtain ⟨single, -, singleMade⟩ := exists_mem_of_forall₂ made signer
          exact getAttestationSignature_exists_of_pq_le (Nat.le_of_not_lt before) singleMade _
      exact ⟨signatures, List.mapM_eq_ok_iff_forall₂.mp mapped,
        fun earlier => absurd earlier before⟩
  refine ⟨committee, committeeOk,
    getCommitteeIndices_constructAggregateOfSingleAttestations electra built, sameData, ?_,
    signatures, signed, joint⟩
  · -- The attesters of the single attestations are exactly the honest signers.
    rw [bits, kept]
    congr 1
    funext seat
    refine Bool.eq_iff_iff.mpr ?_
    rw [List.any_eq_true, decide_eq_true_iff]
    constructor
    · rintro ⟨single, member, attester⟩
      obtain ⟨index, signer, singleMade⟩ := exists_mem_of_forall₂ made.flip member
      have same := (constructSingleAttestation_spec singleMade).1
      rw [decide_eq_true_iff, same] at attester
      exact attester ▸ (mem_honestSigners.mp signer).2
    · intro honestMember
      obtain ⟨single, member, singleMade⟩ := exists_mem_of_forall₂ made
        (mem_honestSigners.mpr ⟨Array.getElem_mem seat.isLt, honestMember⟩)
      exact ⟨single, member,
        decide_eq_true_iff.mpr (constructSingleAttestation_spec singleMade).1⟩

/-- From Electra, a committee whose honest attestation is built has an honest member.

An aggregate of no single attestation is not built. -/
theorem honestSigners_ne_nil_of_honestAttestation (electra : .pectra ≤ fork)
    {honest : Finset ValidatorIndex} {key : ValidatorIndex → Signatures.SecretKey}
    {prover : XMSSProver} {xmssKey : ValidatorIndex → Since .pq fork Bytes32}
    {xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64} {data : AttestationData}
    {committeeIndex : CommitteeIndex} {committee : Array ValidatorIndex}
    {attestation : Attestation preset fork}
    (committeeOk : getBeaconCommittee config state data.slot committeeIndex = .ok committee)
    (built : honestAttestation config state honest key prover xmssKey xmssLeaf data committeeIndex
      = .ok attestation) :
    honestSigners honest committee ≠ [] := by
  intro empty
  rw [honestAttestation_of_pectra_le electra] at built
  obtain ⟨other, otherOk, built⟩ := bind_ok_iff.mp built
  rw [mapError_ok_iff, committeeOk, Except.ok.injEq] at otherOk
  subst otherOk
  obtain ⟨singles, singlesOk, built⟩ := bind_ok_iff.mp built
  rw [empty] at singlesOk
  simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at singlesOk
  subst singlesOk
  obtain ⟨fault, failed⟩ := (exists_constructAggregateOfSingleAttestations_eq_error_iff
    (config := config) (state := state) (data := data) (committeeIndex := committeeIndex)
    (singles := [])).mpr (Or.inr (Or.inl rfl))
  rw [failed] at built
  cases built

/-- Before Electra, the honest attestation of a committee holds its data and honest signers. -/
theorem honestAttestation_signers
    -- The fork is before Electra.
    (before : ¬.pectra ≤ fork)
    -- The honest set `honest`.
    {honest : Finset ValidatorIndex}
    -- The secret key `key` of each validator index, and data `data`.
    {key : ValidatorIndex → Signatures.SecretKey}
    {prover : XMSSProver}
    {xmssKey : ValidatorIndex → Since .pq fork Bytes32}
    {xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64}
    {data : AttestationData}
    -- The committee index `committeeIndex` and attestation `attestation`.
    {committeeIndex : CommitteeIndex} {attestation : Attestation preset fork}
    -- The honest attestation of the committee on the data is `attestation`.
    (built : honestAttestation config state honest key prover xmssKey xmssLeaf data committeeIndex
      = .ok attestation) :
    -- Each of its attesters is honest.
    attestation.data = data ∧ ∀ indices, getAttestingIndices config state attestation =
      .ok indices →
      ∀ index ∈ indices, index ∈ honest ∧ ∃ committee,
        -- The data names a committee of its slot.
        getBeaconCommittee config state data.slot data.index = .ok committee ∧
          -- That committee holds each attester.
          index ∈ committee := by
  unfold honestAttestation at built
  rw [dite_eq_right before] at built
  obtain ⟨committee, committeeOk, built⟩ := bind_ok_iff.mp built
  rw [mapError_ok_iff] at committeeOk
  obtain ⟨singles, singlesOk, built⟩ := bind_ok_iff.mp built
  have made := List.mapM_eq_ok_iff_forall₂.mp singlesOk
  obtain ⟨-, -, -, -, -, sameData, -⟩ := constructAggregate_spec built
  obtain ⟨found, foundOk, members⟩ := mem_getAttestingIndices_constructAggregate built
  refine ⟨sameData, fun indices indicesOk index member => ?_⟩
  rw [foundOk, Except.ok.injEq] at indicesOk
  subst indicesOk
  obtain ⟨single, singleMember, -, attesters, attestersOk, attesting⟩ :=
    (members index).mp member
  obtain ⟨signer, signerMember, singleMade⟩ := exists_mem_of_forall₂ made.flip singleMember
  rw [getAttestingIndices_constructAttestation singleMade, Except.ok.injEq] at attestersOk
  subst attestersOk
  rw [List.mem_singleton] at attesting
  subst attesting
  obtain ⟨seated, honestMember⟩ := mem_honestSigners.mp signerMember
  exact ⟨honestMember, committee, committeeOk, seated⟩

/-- From Altair, the honest attestation of a committee is accepted with the BLS checks. -/
theorem processAttestation_honestAttestation {budget scoreBound : Nat}
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- The honest set `honest` and the secret key `key` of each validator index.
    {honest : Finset ValidatorIndex} {key : ValidatorIndex → Signatures.SecretKey}
    {prover : XMSSProver}
    {xmssKey : ValidatorIndex → Since .pq fork Bytes32}
    {xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64}
    -- The data `data`, committee index `committeeIndex` and committee `committee`.
    {data : AttestationData} {committeeIndex : CommitteeIndex} {committee : Array ValidatorIndex}
    -- The attestation `attestation` and parent slot `parentSlot`.
    {attestation : Attestation preset fork} (parentSlot : Slot)
    -- The buffer of block roots reaches the first slot of the previous epoch.
    (roots : preset.RootsReachPreviousEpoch)
    -- From Gloas the buffer of block roots reaches two epochs back.
    (gloasRoots : .glamsterdam ≤ fork →
      2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The slot of the state plus the length of the buffer fits in 64 bits.
    (slotRoom : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    -- The increment of effective balance is not 0.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The increment times the base reward factor fits in 64 bits.
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- The state is within the budget and the bound on inactivity scores.
    (holds : WithinBudget budget scoreBound state)
    -- Its lists of flags have one entry for each validator.
    (participation : ParticipationMatches state)
    -- From Gloas each of its pending payments has room.
    (paid : PaymentRoom state)
    -- The budget plus 64 base reward bounds per validator fits in 64 bits.
    (room : budget + state.validators.data.size * (64 * preset.baseRewardCeiling) < 2 ^ 64)
    -- The target epoch is the previous or the current epoch.
    (recent : data.target.epoch = getPreviousEpoch state ∨
      data.target.epoch = getCurrentEpoch state)
    -- The target epoch is the epoch of the slot of the data.
    (slotEpoch : data.target.epoch = computeEpochAtSlot preset data.slot)
    -- The slot of the data is before the slot of the state.
    (past : data.slot.toNat < state.slot.toNat)
    -- The least inclusion delay has passed since the slot of the data.
    (early : fork < .pq →
      data.slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat ≤ state.slot.toNat)
    (earlyPq : .pq ≤ fork →
      data.slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY_PQ.toNat ≤ state.slot.toNat)
    -- Before Deneb, the slot of the state is at most one epoch after the slot of the data.
    (deadline : fork < .dencun → state.slot.toNat ≤ data.slot.toNat + preset.SLOTS_PER_EPOCH.toNat)
    -- The index of the data follows the rule of its fork.
    (indexed : if .glamsterdam ≤ fork then
        -- From Gloas a vote at its own slot has index 0.
        data.index < 2 ∧ (isAttestationSameSlot state data = .ok true → data.index = 0)
      -- Before Gloas the index is 0 from Electra, and the committee index before Electra.
      else data.index = if .pectra ≤ fork then 0 else committeeIndex)
    -- The committee index is below the count of committees of a slot in the target epoch.
    (below : committeeIndex < getCommitteeCountPerSlot config state data.target.epoch)
    -- The index names the committee `committee` at the slot of the data.
    (committeeOk : getBeaconCommittee config state data.slot committeeIndex = .ok committee)
    -- The source is the justified checkpoint of the epoch of the target.
    (source : data.source = if data.target.epoch = getCurrentEpoch state then
        state.currentJustifiedCheckpoint
      else state.previousJustifiedCheckpoint)
    -- The registry holds each honest member, with the public key of its secret key.
    (registered : ∀ index ∈ honestSigners honest committee, ∃ validator,
      -- The registry holds a validator `validator` at that index.
      getValidator state index = .ok validator ∧
        -- The public key of `validator` is that of the secret key of that index.
        (fork < .pq → validator.pubkey = Signatures.skToPk (key index)))
    -- The secret keys of the honest members do not sum to zero.
    (sum : fork < .pq → (((honestSigners honest committee).map key).map (·.val)).sum ≠ 0)
    -- The state has a proposer, inside the registry.
    (proposer : ∃ index, getBeaconProposerIndex state = .ok index ∧
      index.toNat < state.validators.data.size)
    -- The honest attestation of the committee on the data is `attestation`.
    (built : honestAttestation config state honest key prover xmssKey xmssLeaf data committeeIndex
      = .ok attestation) :
    -- The attestation step accepts the attestation.
    ∃ after, processAttestation config .bls state parentSlot attestation = .ok after ∧
      -- If the state holds the target root for its first slot, the flags below hold.
      (getBlockRoot state data.target.epoch = .ok data.target.root →
        -- Each honest member of the committee then holds the timely target flag in that epoch.
        ∀ index ∈ committee, index ∈ honest → TargetFlagAt (recentParticipation after altair
          (data.target.epoch == getCurrentEpoch state)) index.toNat) := by
  -- The committee has an honest member: before PQ since their keys do not sum to zero.
  --
  -- From PQ since its honest attestation is built.
  have signer := List.exists_mem_of_ne_nil _
    (if before : fork < .pq then honestSigners_ne_nil (sum before)
    else honestSigners_ne_nil_of_honestAttestation
      (Nat.le_trans (by decide) (Nat.le_of_not_lt before)) committeeOk built)
  -- From Gloas a vote for the block of its own slot has index 0.
  have payloadIndex : .glamsterdam ≤ fork →
      isAttestationSameSlot state data = .ok true → data.index = 0 := fun gloas same => by
    rw [ite_eq_left gloas] at indexed
    exact indexed.2 same
  have described := fun electra => honestAttestation_spec (config := config) electra built
  by_cases electra : .pectra ≤ fork
  · -- The bits of the committee are set exactly at its honest members.
    obtain ⟨other, otherOk, -, -, bits, -⟩ := described electra
    rw [committeeOk, Except.ok.injEq] at otherOk
    subst otherOk
    rw [honestAttestation_of_pectra_le electra] at built
    obtain ⟨other, otherOk, built⟩ := bind_ok_iff.mp built
    rw [mapError_ok_iff, committeeOk, Except.ok.injEq] at otherOk
    subst otherOk
    obtain ⟨singles, singlesOk, built⟩ := bind_ok_iff.mp built
    have made := List.mapM_eq_ok_iff_forall₂.mp singlesOk
    have kept := filter_singles_eq made
    obtain ⟨-, other, otherOk, -, -, sameData, -, -⟩ :=
      constructAggregateOfSingleAttestations_spec built
    rw [committeeOk, Except.ok.injEq] at otherOk
    subst otherOk
    obtain ⟨indices, computed, members⟩ :=
      mem_getAttestingIndices_constructAggregateOfSingleAttestations electra built
    -- Before PQ the aggregate passes its signature check: the filter keeps every single one.
    have valid := fun beforePq : fork < .pq =>
      have never : ∀ pq : .pq ≤ fork, False := fun pq => Nat.not_lt_of_le pq beforePq
      (isValidIndexedAttestation_constructAggregateOfSingleAttestations
        (aggregator := .zero) (checks := .rejectAll) (proof := .absent beforePq) electra
        (by rw [kept]; exact made) (fun _ => List.nodup_dedup _)
        (fun early index member => (registered index member).imp fun _ found =>
          ⟨found.1, found.2 early⟩)
        sum (fun pq => (never pq).elim) (fun pq => (never pq).elim) built
        (fun pq => (never pq).elim)).1 beforePq
    -- The bits of the committee mark an honest signer, so the committee has an attester.
    obtain ⟨attesters, attestersOk⟩ := committeeAttesters_ok
      (bits := attestation.aggregationBits.bits) (committee := committee) (by simp [bits])
    have someAttester : attesters ≠ [] := by
      obtain ⟨index, member⟩ := signer
      obtain ⟨inCommittee, honestMember⟩ := mem_honestSigners.mp member
      obtain ⟨seat, inside, seated⟩ := Array.mem_iff_getElem.mp inCommittee
      refine List.ne_nil_of_mem
        ((mem_committeeAttesters_iff attestersOk).mpr ⟨seat, inside, seated, ?_⟩)
      simp [bits, inside, seated, honestMember]
    have committees : checkAttestationCommittees config state attestation = .ok () := by
      unfold checkAttestationCommittees
      rw [dite_eq_left electra,
        getCommitteeIndices_constructAggregateOfSingleAttestations electra built,
        attestationCommitteesSize_cons, sameData]
      have sized : attestation.aggregationBits.bits.size = committee.size := by simp [bits]
      -- The count and the committee are replaced by their values before any step is unfolded.
      rw [getCommitteeCountPerSlotChecked_of_within holds.within, committeeOk]
      by_cases gloas : .glamsterdam ≤ fork
      · -- From Gloas the index is the payload vote, below 2.
        have indexBelow : data.index < 2 := by
          rw [ite_eq_left gloas] at indexed
          exact indexed.1
        simp only [liftAccessor, mapError_ok_bind, ensure, below, indexBelow, ↓reduceIte, ok_bind,
          attestersOk, attestationCommitteesSize_nil, sized, gloas, ne_eq, someAttester,
          not_false_eq_true, Nat.zero_add]
      · have indexZero : data.index = 0 := by
          rw [ite_eq_right gloas] at indexed
          simpa [electra] using indexed
        simp only [liftAccessor, mapError_ok_bind, ensure, below, indexZero, ↓reduceIte, ok_bind,
          attestersOk, attestationCommitteesSize_nil, sized, gloas, ne_eq, someAttester,
          not_false_eq_true, Nat.zero_add]
    subst sameData
    obtain ⟨after, processed, flags⟩ := processAttestation_exists_ok altair parentSlot roots
      gloasRoots slotRoom increment scaled holds participation room recent slotEpoch past early
      earlyPq deadline committees source payloadIndex paid valid (fun _ => ⟨indices, computed⟩)
      proposer
    refine ⟨after, processed, fun rooted index member honestMember =>
      flags indices computed rooted index ?_⟩
    -- An honest member of the committee signs a single attestation, so it attests.
    obtain ⟨single, singleMember, singleMade⟩ :=
      exists_mem_of_forall₂ made (mem_honestSigners.mpr ⟨member, honestMember⟩)
    obtain ⟨attester, singleData, singleIndex, -⟩ := constructSingleAttestation_spec singleMade
    exact (members index).mpr ⟨single, singleMember, singleData, singleIndex, attester⟩
  · unfold honestAttestation at built
    rw [dite_eq_right electra] at built
    have before : fork < .pectra := Nat.lt_of_not_le electra
    -- Before Electra the data names the committee.
    have notGloas : ¬.glamsterdam ≤ fork := fun gloas => electra (Nat.le_trans (by decide) gloas)
    have indexEq : data.index = committeeIndex := by
      rw [ite_eq_right notGloas] at indexed
      simpa [electra] using indexed
    obtain ⟨other, otherOk, built⟩ := bind_ok_iff.mp built
    rw [mapError_ok_iff, indexEq, committeeOk, Except.ok.injEq] at otherOk
    subst otherOk
    obtain ⟨attestations, attestationsOk, built⟩ := bind_ok_iff.mp built
    have made := List.mapM_eq_ok_iff_forall₂.mp attestationsOk
    have kept := filter_attestations_eq made
    obtain ⟨other, otherOk, -, -, bits, sameData, -⟩ := constructAggregate_spec built
    rw [indexEq, committeeOk, Except.ok.injEq] at otherOk
    subst otherOk
    obtain ⟨indices, computed, members⟩ := mem_getAttestingIndices_constructAggregate built
    -- The aggregate passes its signature check, since the filter keeps every attestation.
    have bls : fork < .pq := Nat.lt_trans before (by decide)
    have valid := fun _ : fork < .pq => isValidIndexedAttestation_constructAggregate
      (by rw [kept]; exact made) (List.nodup_dedup _)
      (fun index member => (registered index member).imp fun _ found => ⟨found.1, found.2 bls⟩)
      (sum bls) built
    -- The count of committees has a value, the index is below it, and the bits fit.
    have committees : checkAttestationCommittees config state attestation = .ok () := by
      unfold checkAttestationCommittees
      have sized : attestation.aggregationBits.bits.size = committee.size := by simp [bits]
      rw [dite_eq_right electra, sameData]
      -- The count and the committee are replaced by their values before any step is unfolded.
      rw [getCommitteeCountPerSlotChecked_of_within holds.within, indexEq, committeeOk]
      simp only [liftAccessor, mapError_ok_bind, ensure, below, ↓reduceIte, ok_bind, sized]
    subst sameData
    obtain ⟨after, processed, flags⟩ := processAttestation_exists_ok altair parentSlot roots
      gloasRoots slotRoom increment scaled holds participation room recent slotEpoch past early
      (fun pq => absurd (Nat.le_trans (by decide) pq) electra) deadline committees source
      payloadIndex paid valid (fun pq => absurd (Nat.le_trans (by decide) pq) electra) proposer
    refine ⟨after, processed, fun rooted index member honestMember =>
      flags indices computed rooted index ?_⟩
    -- An honest member of the committee signs an attestation, whose only attester it is.
    obtain ⟨single, singleMember, singleMade⟩ :=
      exists_mem_of_forall₂ made (mem_honestSigners.mpr ⟨member, honestMember⟩)
    exact (members index).mpr ⟨single, singleMember,
      (constructAttestation_spec singleMade).choose_spec.2.2.2.1, [index],
      getAttestingIndices_constructAttestation singleMade, List.mem_singleton_self _⟩

/-! ## The STARK proof of an honest attestation -/

/-- From PQ: the STARK proof of the honest attestation of a committee, as its aggregator builds it.

The honest members sign as for the honest attestation, by the prover at their leaves.

The aggregator then proves their signatures, in the order of the committee. -/
def honestAttestationProof (pq : .pq ≤ fork) (config : Config) (state : BeaconState preset fork)
    (honest : Finset ValidatorIndex) (key : ValidatorIndex → Signatures.SecretKey)
    (prover : XMSSProver) (xmssKey : ValidatorIndex → Since .pq fork Bytes32)
    (xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64)
    (aggregator : XMSSProver)
    (data : AttestationData) (committeeIndex : CommitteeIndex) :
    Except ValidatorDutyError (AttestationProof preset) := do
  -- The single attestations of the honest members, and their aggregate.
  let built ←
    honestCommitteeAggregate config state honest key prover xmssKey xmssLeaf data committeeIndex
  -- Their leanXMSS signatures in committee order.
  let signatures ← getAggregateXmssSignatures config state pq data committeeIndex built.1
  -- The proof of the aggregator.
  getAggregateStark config state pq aggregator built.2 signatures

/-- From PQ, the proof of an honest attestation proves its one statement, for the honest members.

The statement holds the leanXMSS keys of the honest members, in committee order.

Its message is the signing root of the data, under the attester domain at the target epoch.

leanXMSS signs that root padded to 36 bytes.

Each honest member of the committee must own its leanXMSS key.

The checks accept what the prover signs with it, at its leaf for the target epoch of the data.

The aggregator must prove the signatures it is given. -/
theorem honestAttestationProof_spec (pq : .pq ≤ fork) {honest : Finset ValidatorIndex}
    {key : ValidatorIndex → Signatures.SecretKey} {prover aggregator : XMSSProver}
    {xmssKey : ValidatorIndex → Since .pq fork Bytes32}
    {xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64}
    {checks : XMSSChecks}
    {data : AttestationData} {committeeIndex : CommitteeIndex} {proof : AttestationProof preset}
    (keyPairs : ∀ committee, getBeaconCommittee config state data.slot committeeIndex =
      .ok committee → ∀ index ∈ committee, index ∈ honest → ∃ validator,
        getValidator state index = .ok validator ∧ ∀ root, checks.verify validator.xmssPubkey root
          (prover.sign (xmssKey index pq) (xmssLeaf index data.target.epoch pq) root) = true)
    (proves : aggregator.ProveCompleteOn checks)
    (proven : honestAttestationProof pq config state honest key prover xmssKey xmssLeaf aggregator
      data committeeIndex = .ok proof) :
    ∃ committee domain root statement,
      getBeaconCommittee config state data.slot committeeIndex = .ok committee ∧
      getDomain config state DOMAIN_BEACON_ATTESTER (some data.target.epoch) = .ok domain ∧
      computeSigningRoot data domain = .ok root ∧ statement.message = padToMessage root ∧
      List.Forall₂ (fun index pubkey => ∃ validator,
          getValidator state index = .ok validator ∧ validator.xmssPubkey = pubkey)
        (committee.toList.filter (· ∈ honest)) statement.pubkeys.toList ∧
      checks.verifyAggregates #[statement] ⟨proof.data⟩ = true ∧
      ∀ attestation, honestAttestation config state honest key prover xmssKey xmssLeaf data
          committeeIndex = .ok attestation →
        getAttestationStatements config state pq attestation = .ok #[statement] := by
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  unfold honestAttestationProof honestCommitteeAggregate at proven
  simp only [bind_assoc, pure_bind] at proven
  obtain ⟨committee, committeeOk, proven⟩ := bind_ok_iff.mp proven
  obtain ⟨singles, singlesOk, proven⟩ := bind_ok_iff.mp proven
  obtain ⟨aggregate, built, proven⟩ := bind_ok_iff.mp proven
  obtain ⟨signatures, signed, made⟩ := bind_ok_iff.mp proven
  have committeeOk' := mapError_ok_iff.mp committeeOk
  have honestMade := List.mapM_eq_ok_iff_forall₂.mp singlesOk
  have kept := filter_singles_eq honestMade
  -- The aggregator proves the statements of the aggregate.
  obtain ⟨statements, stated, verified⟩ := verifyAggregates_constructAggregateOfSingleAttestations
    pq (by rw [kept]; exact honestMade)
    (fun index signer => keyPairs committee committeeOk' index (mem_honestSigners.mp signer).1
      (mem_honestSigners.mp signer).2)
    proves built signed made
  obtain ⟨other, domain, root, statement, otherOk, domained, rooted, rfl, message, keys⟩ :=
    getAttestationStatements_constructAggregateOfSingleAttestations pq built stated
  rw [committeeOk', Except.ok.injEq] at otherOk
  subst otherOk
  -- A member of the committee attests exactly when it is honest.
  have members : (committee.toList.filter fun member =>
      (committeeSingles data committeeIndex singles).any (·.attesterIndex = member)) =
      committee.toList.filter (· ∈ honest) := by
    refine List.filter_congr fun member inside => ?_
    rw [kept]
    refine Bool.eq_iff_iff.mpr ?_
    rw [List.any_eq_true, decide_eq_true_iff]
    constructor
    · rintro ⟨single, singleMember, attester⟩
      obtain ⟨index, signer, singleMade⟩ := exists_mem_of_forall₂ honestMade.flip singleMember
      rw [decide_eq_true_iff, (constructSingleAttestation_spec singleMade).1] at attester
      exact attester ▸ (mem_honestSigners.mp signer).2
    · intro honestMember
      obtain ⟨single, singleMember, singleMade⟩ := exists_mem_of_forall₂ honestMade
        (mem_honestSigners.mpr ⟨Array.mem_toList_iff.mp inside, honestMember⟩)
      exact ⟨single, singleMember,
        decide_eq_true_iff.mpr (constructSingleAttestation_spec singleMade).1⟩
  rw [members] at keys
  refine ⟨committee, domain, root, statement, committeeOk', domained, rooted, message, keys,
    verified, fun attestation builtHonest => ?_⟩
  -- The honest attestation is the aggregate that the aggregator proves.
  rw [honestAttestation_of_pectra_le electra, committeeOk, ok_bind, singlesOk, ok_bind, built,
    Except.ok.injEq] at builtHonest
  subst builtHonest
  exact stated


/-! ## The leaves of the honest signatures -/

/-- From PQ, an honest single attestation is signed by the attester signer, at its leaf.

The leaf is that of the attester for the target epoch of the data. -/
theorem getAttestationXmssSignature_of_honestCommitteeAggregate (pq : .pq ≤ fork)
    {honest : Finset ValidatorIndex} {key : ValidatorIndex → Signatures.SecretKey}
    {prover : XMSSProver} {xmssKey : ValidatorIndex → Since .pq fork Bytes32}
    {xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64} {data : AttestationData}
    {committeeIndex : CommitteeIndex} {singles : List (SingleAttestation fork)}
    {aggregate : Attestation preset fork} {single : SingleAttestation fork}
    (built : honestCommitteeAggregate config state honest key prover xmssKey xmssLeaf data
      committeeIndex = .ok (singles, aggregate))
    (member : single ∈ singles) :
    getAttestationXmssSignature config state prover data (xmssKey single.attesterIndex pq)
      (xmssLeaf single.attesterIndex data.target.epoch pq) = .ok (single.xmssSignature pq) := by
  unfold honestCommitteeAggregate at built
  obtain ⟨committee, -, built⟩ := bind_ok_iff.mp built
  obtain ⟨made, madeOk, built⟩ := bind_ok_iff.mp built
  obtain ⟨other, -, built⟩ := bind_ok_iff.mp built
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at built
  obtain ⟨rfl, -⟩ := built
  -- The single attestation is that of some honest member, who is its attester.
  obtain ⟨index, -, singleMade⟩ :=
    exists_mem_of_forall₂ (List.mapM_eq_ok_iff_forall₂.mp madeOk).flip member
  obtain ⟨attester, -, -, -, signed⟩ := constructSingleAttestation_spec singleMade
  rw [attester]
  exact signed pq

/-- From PQ, an honest single attestation is the vote of its attester, made at its leaf.

The leaf is that of the attester for the target epoch of the data. -/
theorem signedAt_of_honestCommitteeAggregate (pq : .pq ≤ fork)
    {honest : Finset ValidatorIndex} {key : ValidatorIndex → Signatures.SecretKey}
    {prover : XMSSProver} {xmssKey : ValidatorIndex → Since .pq fork Bytes32}
    {xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64} {data : AttestationData}
    {committeeIndex : CommitteeIndex} {singles : List (SingleAttestation fork)}
    {aggregate : Attestation preset fork} {single : SingleAttestation fork}
    (built : honestCommitteeAggregate config state honest key prover xmssKey xmssLeaf data
      committeeIndex = .ok (singles, aggregate))
    (member : single ∈ singles) :
    (XmssDuty.attestation data.target.epoch).SignedAt config state prover
      (xmssKey single.attesterIndex pq) (xmssLeaf single.attesterIndex data.target.epoch pq)
      (single.xmssSignature pq) :=
  ⟨data, rfl, getAttestationXmssSignature_of_honestCommitteeAggregate pq built member⟩

/-- From PQ, an honest single attestation is the signature of its attester at its leaf.

The leaf is that of the attester for the target epoch of the data.

It signs a signing root padded to 36 bytes. -/
theorem xmssSignature_of_honestCommitteeAggregate (pq : .pq ≤ fork)
    {honest : Finset ValidatorIndex} {key : ValidatorIndex → Signatures.SecretKey}
    {prover : XMSSProver} {xmssKey : ValidatorIndex → Since .pq fork Bytes32}
    {xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64} {data : AttestationData}
    {committeeIndex : CommitteeIndex} {singles : List (SingleAttestation fork)}
    {aggregate : Attestation preset fork} {single : SingleAttestation fork}
    (built : honestCommitteeAggregate config state honest key prover xmssKey xmssLeaf data
      committeeIndex = .ok (singles, aggregate))
    (member : single ∈ singles) :
    ∃ root, single.xmssSignature pq = prover.sign (xmssKey single.attesterIndex pq)
      (xmssLeaf single.attesterIndex data.target.epoch pq) (padToMessage root) :=
  (signedAt_of_honestCommitteeAggregate pq built member).signs

/-- From PQ, the leaves that one signer run releases for two target epochs of a validator differ.

The leaves of the epochs, in the order of their draws, are among those that one run releases.

The run may crash, restart and persist its counter between the draws. -/
theorem xmssLeaf_ne_of_run (pq : .pq ≤ fork)
    {xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64} {index : ValidatorIndex}
    {epochs : List Epoch} {signer last : XmssSigner} {released : List UInt64}
    (run : XmssSignerRun signer released last)
    (drawn : (epochs.map fun epoch => xmssLeaf index epoch pq).Sublist released)
    {epoch other : Epoch} (listed : epoch ∈ epochs) (otherListed : other ∈ epochs)
    (apart : epoch ≠ other) : xmssLeaf index epoch pq ≠ xmssLeaf index other pq :=
  run.leaf_ne drawn listed otherListed apart

/-- From PQ, an honest vote and any other duty drawn from one signer run use two different leaves.

The leaf of a vote for a target epoch is the attestation leaf of the validator for that epoch.

The vote is an honest single attestation of the validator, which its signer makes at that leaf.

A leaf then signs one message only if the validator signs one message per duty, not proved here. -/
theorem leaf_ne_of_honestCommitteeAggregate (pq : .pq ≤ fork)
    {honest : Finset ValidatorIndex} {key : ValidatorIndex → Signatures.SecretKey}
    {prover : XMSSProver} {xmssKey : ValidatorIndex → Since .pq fork Bytes32}
    {xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64} {index : ValidatorIndex}
    {signer last : XmssSigner} {released : List UInt64}
    (run : XmssSignerRun signer released last) {duties : List XmssDuty}
    {leafOf : XmssDuty → UInt64} (drawn : (duties.map leafOf).Sublist released)
    (attestationLeaf : ∀ epoch, leafOf (.attestation epoch) = xmssLeaf index epoch pq)
    {data : AttestationData} {committeeIndex : CommitteeIndex}
    {singles : List (SingleAttestation fork)} {aggregate : Attestation preset fork}
    {single : SingleAttestation fork}
    (built : honestCommitteeAggregate config state honest key prover xmssKey xmssLeaf data
      committeeIndex = .ok (singles, aggregate))
    (member : single ∈ singles) (attester : single.attesterIndex = index)
    (listed : .attestation data.target.epoch ∈ duties) {other : XmssDuty}
    (otherListed : other ∈ duties) (apart : .attestation data.target.epoch ≠ other) :
    (XmssDuty.attestation data.target.epoch).SignedAt config state prover (xmssKey index pq)
        (leafOf (.attestation data.target.epoch)) (single.xmssSignature pq) ∧
      leafOf (.attestation data.target.epoch) ≠ leafOf other := by
  have signed := signedAt_of_honestCommitteeAggregate pq built member
  rw [attester] at signed
  exact ⟨by rw [attestationLeaf]; exact signed,
    XmssDuty.leaf_ne run drawn listed otherListed apart⟩

end EthLib.Consensus
