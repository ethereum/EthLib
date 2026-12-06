module

public import EthLib.Consensus.Proofs.HonestAggregateSignatures
public import EthLib.Consensus.Proofs.Transition.AttestationAccepted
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

From Altair to Heze, the attestation step of a block in the inclusion window accepts it.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls

variable {preset : Preset} {fork : Base.Fork} {config : Config} {state : BeaconState preset fork}

/-- The members of a committee that are in an honest set, each named once. -/
def honestSigners (honest : Finset ValidatorIndex) (committee : Array ValidatorIndex) :
    List ValidatorIndex :=
  (committee.toList.filter (· ∈ honest)).dedup

/-- The honest attestation of one committee on some data.

It is the aggregate that an honest aggregator builds once it holds the vote of each honest member.

So it assumes that those votes reach the aggregator in time.

From Electra it names one committee, as [EIP-7549] specifies.

[EIP-7549]: https://eips.ethereum.org/EIPS/eip-7549#consensus-layer
-/
def honestAttestation (config : Config) (state : BeaconState preset fork)
    (honest : Finset ValidatorIndex) (key : ValidatorIndex → Signatures.SecretKey)
    (data : AttestationData) (committeeIndex : CommitteeIndex) :
    Except ValidatorDutyError (Attestation preset fork) :=
  if electra : .pectra ≤ fork then do
    -- From Electra the committee is the given one.
    let committee ← (getBeaconCommittee config state data.slot committeeIndex).mapError .accessor
    -- Each honest member of the committee signs the data of its slot with its key.
    --
    -- Each member sends a single attestation that names its committee.
    --
    -- The model signs with BLS keys.
    --
    -- From PQ its leanXMSS signatures are those of no prover, at leaf 0.
    let singles ← (honestSigners honest committee).mapM fun index =>
      constructSingleAttestation config state .zero data committeeIndex index (fun _ => key index)
        (fun _ => default) fun _ => 0
    -- The aggregate joins those, and marks that one committee in its committee bits.
    constructAggregateOfSingleAttestations config state data committeeIndex singles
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
        (Signatures.sign key (packBytes root)).mapError .bls := by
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
            xmssSignature := fun _ => prover.sign (xmssKey pq) (leafIndex pq) root }, ?_⟩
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
    {committeeIndex : CommitteeIndex} {signers : List ValidatorIndex}
    {key : ValidatorIndex → Signatures.SecretKey} {singles : List (SingleAttestation fork)}
    {prover : XMSSProver} {xmssKey : ValidatorIndex → Since .pq fork Bytes32}
    {leafIndex : ValidatorIndex → Since .pq fork UInt64}
    (made : List.Forall₂ (fun index single =>
      constructSingleAttestation config state prover data committeeIndex index (fun _ => key index)
        (xmssKey index) (leafIndex index) = .ok single) signers singles) :
    committeeSingles data committeeIndex singles = singles := by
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

/-- The honest attestation of a committee is built when the committee has an honest member.

Before Electra the data names the committee.

The committee has a value, and before Gloas it fits the bits of an attestation.

From Electra its index is below the largest number of committees of a slot.

Before PQ the honest members' signatures of the data do not aggregate to the point at infinity.

From PQ each honest member signs the data, at leaf 0, which the model gives every member. -/
theorem honestAttestation_exists_ok {honest : Finset ValidatorIndex}
    {key : ValidatorIndex → Signatures.SecretKey} {data : AttestationData}
    {committeeIndex : CommitteeIndex} {committee : Array ValidatorIndex}
    (indexed : ¬.pectra ≤ fork → data.index = committeeIndex)
    (committeeOk : getBeaconCommittee config state data.slot committeeIndex = .ok committee)
    (fits : fork < .glamsterdam → committee.size ≤ maxAttesters preset fork)
    (below : .pectra ≤ fork → committeeIndex < maxCommitteesPerSlot preset fork)
    (someSigner : honestSigners honest committee ≠ [])
    (apart : fork < .pq → ∀ domain root,
      getDomain config state DOMAIN_BEACON_ATTESTER (some data.target.epoch) = .ok domain →
      computeSigningRoot data domain = .ok root →
        Signatures.Apart ((honestSigners honest committee).map key) (packBytes root)) :
    ∃ attestation,
      honestAttestation config state honest key data committeeIndex = .ok attestation := by
  obtain ⟨domain, root, domained, rooted, signs⟩ := getAttestationSignature_eq config state data
  have apart := fun before : fork < .pq => apart before domain root domained rooted
  -- The message that every key signs.
  generalize packBytes root = message at signs apart
  have nonempty : (honestSigners honest committee).map key ≠ [] := by
    simpa using someSigner
  -- Each key signs the data, since the message has a signature by any key.
  have signed : ∀ index, ∃ signature,
      getAttestationSignature config state data (key index) = .ok signature := fun index => by
    obtain ⟨signature, made⟩ := Signatures.sign_ok (key index) message
    exact ⟨signature, by rw [signs, made]; rfl⟩
  unfold honestAttestation
  by_cases electra : .pectra ≤ fork
  · rw [dite_eq_left electra]
    obtain ⟨singles, mapped⟩ := mapM_exists_ok (xs := honestSigners honest committee)
      (f := fun index =>
        constructSingleAttestation config state .zero data committeeIndex index
          (fun _ => key index) (fun _ => default) fun _ => 0)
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
      rcases fault with ⟨single, member, outside⟩ | ⟨earlier, above⟩ |
        ⟨before, error, failedAggregate⟩ | ⟨before, infinity⟩
      · -- The attester of a single attestation is an honest member of the committee.
        obtain ⟨index, signer, made⟩ := exists_mem_of_forall₂ made.flip member
        obtain ⟨attester, -⟩ := constructSingleAttestation_spec made
        exact outside (attester ▸ (mem_honestSigners.mp signer).1)
      · exact Nat.not_le_of_lt above (fits earlier)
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
  · rw [dite_eq_right electra]
    have before : fork < .pectra := Nat.lt_of_not_le electra
    have beforePq : fork < .pq := Nat.lt_trans before (by decide)
    have apart := apart beforePq
    -- Before Electra the data names the committee, and the committee fits the bits.
    have committeeOk' : getBeaconCommittee config state data.slot data.index = .ok committee :=
      indexed electra ▸ committeeOk
    have fitted : committee.size ≤ maxAttesters preset fork :=
      fits (Nat.lt_trans before (by decide))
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
  obtain ⟨signature, signs⟩ := Signatures.sign_ok secret (packBytes root)
  exact ⟨signature, by simp [getAttestationSignature, signAtEpoch, domained, rooted, signs,
    Except.mapError, bind, Except.bind]⟩

/-- From Electra, the honest attestation of a committee, from what it is built of.

Its committee bits name the committee alone, and it holds the given data.

It has one bit for each member of the committee, set when that member is honest.

Before PQ its signature is the aggregate of the signatures of the honest signers on the data.

The signatures are in order. -/
theorem honestAttestation_spec (electra : .pectra ≤ fork) {honest : Finset ValidatorIndex}
    {key : ValidatorIndex → Signatures.SecretKey} {data : AttestationData}
    {committeeIndex : CommitteeIndex} {attestation : Attestation preset fork}
    (built : honestAttestation config state honest key data committeeIndex = .ok attestation) :
    ∃ committee, getBeaconCommittee config state data.slot committeeIndex = .ok committee ∧
      getCommitteeIndices (attestation.committeeBits electra) = [committeeIndex] ∧
      attestation.data = data ∧
      attestation.aggregationBits.bits =
        Array.ofFn (fun seat : Fin committee.size => decide (committee[seat] ∈ honest)) ∧
      ∃ signatures, List.Forall₂ (fun index signature =>
          getAttestationSignature config state data (key index) = .ok signature)
        (honestSigners honest committee) signatures ∧
        ∀ before : fork < .pq,
          Signatures.aggregate signatures.toArray = .ok (attestation.signature before) := by
  unfold honestAttestation at built
  rw [dite_eq_left electra] at built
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

/-- Before Electra, the honest attestation of a committee holds its data.

Each of its signers is an honest member of the committee that the data names. -/
theorem honestAttestation_signers (before : ¬.pectra ≤ fork)
    {honest : Finset ValidatorIndex}
    {key : ValidatorIndex → Signatures.SecretKey} {data : AttestationData}
    {committeeIndex : CommitteeIndex} {attestation : Attestation preset fork}
    (built : honestAttestation config state honest key data committeeIndex = .ok attestation) :
    attestation.data = data ∧ ∀ indices, getAttestingIndices config state attestation =
      .ok indices →
      ∀ index ∈ indices, index ∈ honest ∧ ∃ committee,
        getBeaconCommittee config state data.slot data.index = .ok committee ∧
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

/-- From Altair to Heze, the honest attestation of a committee is accepted.

Each honest member of the committee then holds the timely target flag.

That needs the state to hold the target root for the first slot of the target epoch.

The data and the state meet the checks of the attestation step, and the state is within a budget.

The committee index is below the count of committees of a slot in the target epoch.

The registry holds the key of each honest member, and their secret keys must not sum to zero.

From Gloas the index of the data is the payload vote, 0 for a vote at its own slot.

From Gloas the committee is at most the largest number of attesters, and each payment has room.

From Gloas the buffer of block roots reaches two epochs back.

The signature check is that of BLS. -/
theorem processAttestation_honestAttestation {budget scoreBound : Nat}
    (altair : .altair ≤ fork) (beforePq : fork < .pq)
    {honest : Finset ValidatorIndex} {key : ValidatorIndex → Signatures.SecretKey}
    {data : AttestationData} {committeeIndex : CommitteeIndex} {committee : Array ValidatorIndex}
    {attestation : Attestation preset fork} (parentSlot : Slot)
    (roots : preset.RootsReachPreviousEpoch)
    (gloasRoots : .glamsterdam ≤ fork →
      2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    (slotRoom : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    (holds : WithinBudget budget scoreBound state)
    (participation : ParticipationMatches state)
    (paid : PaymentRoom state)
    (room : budget + state.validators.data.size * (64 * preset.baseRewardCeiling) < 2 ^ 64)
    (recent : data.target.epoch = getPreviousEpoch state ∨
      data.target.epoch = getCurrentEpoch state)
    (slotEpoch : data.target.epoch = computeEpochAtSlot preset data.slot)
    (past : data.slot.toNat < state.slot.toNat)
    (early : data.slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat ≤ state.slot.toNat)
    (deadline : fork < .dencun → state.slot.toNat ≤ data.slot.toNat + preset.SLOTS_PER_EPOCH.toNat)
    (indexed : if .glamsterdam ≤ fork then
        data.index < 2 ∧ (isAttestationSameSlot state data = .ok true → data.index = 0)
      else data.index = if .pectra ≤ fork then 0 else committeeIndex)
    (below : committeeIndex < getCommitteeCountPerSlot config state data.target.epoch)
    (committeeOk : getBeaconCommittee config state data.slot committeeIndex = .ok committee)
    (bounded : .glamsterdam ≤ fork → committee.size ≤ maxAttesters preset fork)
    (source : data.source = if data.target.epoch = getCurrentEpoch state then
        state.currentJustifiedCheckpoint
      else state.previousJustifiedCheckpoint)
    (registered : ∀ index ∈ honestSigners honest committee, ∃ validator,
      getValidator state index = .ok validator ∧ validator.pubkey = Signatures.skToPk (key index))
    (sum : (((honestSigners honest committee).map key).map (·.val)).sum ≠ 0)
    (proposer : ∃ index, getBeaconProposerIndex state = .ok index ∧
      index.toNat < state.validators.data.size)
    (built : honestAttestation config state honest key data committeeIndex = .ok attestation) :
    ∃ after, processAttestation config .bls state parentSlot attestation = .ok after ∧
      (getBlockRoot state data.target.epoch = .ok data.target.root →
        ∀ index ∈ committee, index ∈ honest → TargetFlagAt (recentParticipation after altair
          (data.target.epoch == getCurrentEpoch state)) index.toNat) := by
  have signer := List.exists_mem_of_ne_nil _ (honestSigners_ne_nil sum)
  -- From Gloas a vote for the block of its own slot has index 0.
  have payloadIndex : .glamsterdam ≤ fork →
      isAttestationSameSlot state data = .ok true → data.index = 0 := fun gloas same => by
    rw [ite_eq_left gloas] at indexed
    exact indexed.2 same
  -- The honest signers are members of the committee, each named once.
  have signersLe : (honestSigners honest committee).length ≤ committee.size :=
    ((List.dedup_sublist _).length_le.trans (List.length_filter_le _ _)).trans (by simp)
  have described := fun electra => honestAttestation_spec (config := config) electra built
  unfold honestAttestation at built
  by_cases electra : .pectra ≤ fork
  · -- The bits of the committee are set exactly at its honest members.
    obtain ⟨other, otherOk, -, -, bits, -⟩ := described electra
    rw [committeeOk, Except.ok.injEq] at otherOk
    subst otherOk
    rw [dite_eq_left electra] at built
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
    -- The aggregate passes its signature check, since the filter keeps every single attestation.
    have never : ∀ pq : .pq ≤ fork, False := fun pq => Nat.not_lt_of_le pq beforePq
    have valid := (isValidIndexedAttestation_constructAggregateOfSingleAttestations
      (aggregator := .zero) (checks := .rejectAll) (proof := .absent beforePq) electra
      (by rw [kept]; exact made) (fun _ => List.nodup_dedup _) (fun _ => registered)
      (fun _ => sum) (fun _ gloas => signersLe.trans (bounded gloas))
      (fun pq => (never pq).elim) (fun pq => (never pq).elim) built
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
    obtain ⟨after, processed, flags⟩ := processAttestation_exists_ok altair beforePq parentSlot
      roots
      gloasRoots slotRoom increment scaled holds participation room recent slotEpoch past early
      deadline committees source payloadIndex paid valid proposer
    refine ⟨after, processed, fun rooted index member honestMember =>
      flags indices computed rooted index ?_⟩
    -- An honest member of the committee signs a single attestation, so it attests.
    obtain ⟨single, singleMember, singleMade⟩ :=
      exists_mem_of_forall₂ made (mem_honestSigners.mpr ⟨member, honestMember⟩)
    obtain ⟨attester, singleData, singleIndex, -⟩ := constructSingleAttestation_spec singleMade
    exact (members index).mpr ⟨single, singleMember, singleData, singleIndex, attester⟩
  · rw [dite_eq_right electra] at built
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
    have valid := isValidIndexedAttestation_constructAggregate (by rw [kept]; exact made)
      (List.nodup_dedup _) registered sum built
    -- The count of committees has a value, the index is below it, and the bits fit.
    have committees : checkAttestationCommittees config state attestation = .ok () := by
      unfold checkAttestationCommittees
      have sized : attestation.aggregationBits.bits.size = committee.size := by simp [bits]
      rw [dite_eq_right electra, sameData]
      -- The count and the committee are replaced by their values before any step is unfolded.
      rw [getCommitteeCountPerSlotChecked_of_within holds.within, indexEq, committeeOk]
      simp only [liftAccessor, mapError_ok_bind, ensure, below, ↓reduceIte, ok_bind, sized]
    subst sameData
    obtain ⟨after, processed, flags⟩ := processAttestation_exists_ok altair beforePq parentSlot
      roots
      gloasRoots slotRoom increment scaled holds participation room recent slotEpoch past early
      deadline committees source payloadIndex paid valid proposer
    refine ⟨after, processed, fun rooted index member honestMember =>
      flags indices computed rooted index ?_⟩
    -- An honest member of the committee signs an attestation, whose only attester it is.
    obtain ⟨single, singleMember, singleMade⟩ :=
      exists_mem_of_forall₂ made (mem_honestSigners.mpr ⟨member, honestMember⟩)
    exact (members index).mpr ⟨single, singleMember,
      (constructAttestation_spec singleMade).choose_spec.2.2.2.1, [index],
      getAttestingIndices_constructAttestation singleMade, List.mem_singleton_self _⟩

end EthLib.Consensus
