module

public import EthLib.Consensus.Proofs.HonestAggregateSignatures
public import EthLib.Consensus.Proofs.Transition.AttestationAccepted
import EthLib.Base.Proofs.Forall2
import EthLib.Consensus.Proofs.Accessors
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
    let committee ← (getBeaconCommittee state data.slot committeeIndex).mapError .accessor
    -- Each honest member of the committee signs the data of its slot with its key.
    --
    -- Each member sends a single attestation that names its committee.
    let singles ← (honestSigners honest committee).mapM fun index =>
      constructSingleAttestation config state data committeeIndex index (key index)
    -- The aggregate joins those, and marks that one committee in its committee bits.
    constructAggregateOfSingleAttestations state data committeeIndex singles
  else do
    have before : fork < .pectra := Nat.lt_of_not_le electra
    -- Before Electra the committee is that of the index of the data.
    --
    -- The given index is not read.
    let committee ← (getBeaconCommittee state data.slot data.index).mapError .accessor
    -- Each honest member of the committee signs the data of its slot with its key.
    --
    -- Each member sends an attestation with its one bit.
    let singles ← (honestSigners honest committee).mapM fun index =>
      constructAttestation config state before data index (key index)
    -- The aggregate joins them, with a bit for each signer.
    constructAggregate state before data singles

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

/-- A single attestation is built whenever the signature of the data is. -/
private theorem constructSingleAttestation_exists_ok {config : Config} {data : AttestationData}
    {committeeIndex : CommitteeIndex} {index : ValidatorIndex} {key : Signatures.SecretKey}
    {signature : BLSSignature}
    (signed : getAttestationSignature config state data key = .ok signature) :
    ∃ single, constructSingleAttestation config state data committeeIndex index key = .ok single :=
  ⟨{ committeeIndex, attesterIndex := index, data, signature },
    by rw [constructSingleAttestation, signed, ok_bind]; rfl⟩

/-- Before Electra, the attestation of a member of the committee of the data is built.

The committee must fit the bits of an attestation. -/
private theorem constructAttestation_exists_ok {config : Config} {before : fork < .pectra}
    {data : AttestationData} {index : ValidatorIndex} {key : Signatures.SecretKey}
    {committee : Array ValidatorIndex} {signature : BLSSignature}
    (committeeOk : getBeaconCommittee state data.slot data.index = .ok committee)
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
    {key : ValidatorIndex → Signatures.SecretKey} {singles : List SingleAttestation}
    -- The singles are, in order, those that the signers build on the data and the committee.
    (made : List.Forall₂ (fun index single =>
      constructSingleAttestation config state data committeeIndex index (key index) = .ok single)
        signers singles) :
    -- The filter on the data and the committee keeps every single.
    singles.filter (fun single =>
      single.data = data ∧ single.committeeIndex = committeeIndex) = singles := by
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
    {key : ValidatorIndex → Signatures.SecretKey} {data : AttestationData}
    -- The committee index `committeeIndex` and committee `committee`.
    {committeeIndex : CommitteeIndex} {committee : Array ValidatorIndex}
    -- Before Electra the data names the committee.
    (indexed : ¬.pectra ≤ fork → data.index = committeeIndex)
    -- The committee of the index at the slot of the data has a value.
    (committeeOk : getBeaconCommittee state data.slot committeeIndex = .ok committee)
    -- The committee fits the bits of an attestation.
    (fits : committee.size ≤ maxAttesters preset fork)
    -- From Electra the committee index is below the largest number of committees of a slot.
    (below : .pectra ≤ fork → committeeIndex < preset.MAX_COMMITTEES_PER_SLOT)
    -- The committee has an honest member.
    (someSigner : honestSigners honest committee ≠ [])
    -- The signatures of the data by the honest members do not aggregate to the point at infinity.
    (apart : ∀ domain root,
      getDomain config state DOMAIN_BEACON_ATTESTER (some data.target.epoch) = .ok domain →
      computeSigningRoot data domain = .ok root →
        Signatures.Apart ((honestSigners honest committee).map key) (bytesOfVector root)) :
    -- The honest attestation is built.
    ∃ attestation,
      honestAttestation config state honest key data committeeIndex = .ok attestation := by
  obtain ⟨domain, root, domained, rooted, signs⟩ := getAttestationSignature_eq config state data
  have apart := apart domain root domained rooted
  -- The message that every key signs.
  generalize bytesOfVector root = message at signs apart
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
        constructSingleAttestation config state data committeeIndex index (key index))
      fun index _ => constructSingleAttestation_exists_ok (signed index).choose_spec
    have made := List.mapM_eq_ok_iff_forall₂.mp mapped
    have kept := filter_singles_eq made
    have aggregated : ∃ aggregate : Attestation preset fork,
        constructAggregateOfSingleAttestations state data committeeIndex singles =
          .ok aggregate := by
      refine exists_ok_of_not_error fun failed => ?_
      rcases exists_constructAggregateOfSingleAttestations_eq_error_iff.mp failed with
        outside | ⟨error, failedCommittee⟩ | ⟨other, otherOk, fault⟩
      · exact absurd (below electra) (UInt64.not_lt.mpr outside)
      · rw [committeeOk] at failedCommittee
        cases failedCommittee
      rw [committeeOk, Except.ok.injEq] at otherOk
      subst otherOk
      rw [kept] at fault
      -- The signatures are those of one message by the keys.
      have keysSigned : List.Forall₂
          (fun secret signature => Signatures.sign secret message = .ok signature)
          ((honestSigners honest committee).map key) (singles.map (·.signature)) := by
        rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
        exact made.imp fun index single made => mapError_ok_iff.mp
          ((signs _).symm.trans (constructSingleAttestation_spec made).2.2.2)
      rcases fault with ⟨single, member, outside⟩ | above | ⟨error, failedAggregate⟩ | infinity
      · -- The attester of a single attestation is an honest member of the committee.
        obtain ⟨index, signer, made⟩ := exists_mem_of_forall₂ made.flip member
        obtain ⟨attester, -⟩ := constructSingleAttestation_spec made
        exact outside (attester ▸ (mem_honestSigners.mp signer).1)
      · exact Nat.not_le_of_lt above fits
      · -- So they aggregate.
        obtain ⟨signature, aggregated⟩ := Signatures.aggregate_sign_exists_ok keysSigned nonempty
        rw [aggregated] at failedAggregate
        cases failedAggregate
      · -- And they do not aggregate to the point at infinity.
        exact apart _ keysSigned infinity
    obtain ⟨aggregate, aggregated⟩ := aggregated
    exact ⟨aggregate, bind_ok_iff.mpr ⟨committee, mapError_ok_iff.mpr committeeOk,
      bind_ok_iff.mpr ⟨singles, List.mapM_eq_ok_iff_forall₂.mpr made, aggregated⟩⟩⟩
  · rw [dite_eq_right electra]
    have before : fork < .pectra := Nat.lt_of_not_le electra
    -- Before Electra the data names the committee, and the committee fits the bits.
    have committeeOk' : getBeaconCommittee state data.slot data.index = .ok committee :=
      indexed electra ▸ committeeOk
    have fitted : committee.size ≤ maxAttesters preset fork := fits
    obtain ⟨attestations, mapped⟩ := mapM_exists_ok (xs := honestSigners honest committee)
      (f := fun index => constructAttestation config state before data index (key index))
      fun index signer => constructAttestation_exists_ok committeeOk'
        (mem_honestSigners.mp signer).1 fitted (signed index).choose_spec
    have made := List.mapM_eq_ok_iff_forall₂.mp mapped
    have kept := filter_attestations_eq made
    have aggregated : ∃ aggregate,
        constructAggregate state before data attestations = .ok aggregate := by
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
          ((honestSigners honest committee).map key) (attestations.map (·.signature)) := by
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

/-- From Electra, the honest attestation of a committee, from what it is built of. -/
theorem honestAttestation_spec
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The honest set `honest`.
    {honest : Finset ValidatorIndex}
    -- The secret key `key` of each validator index, and data `data`.
    {key : ValidatorIndex → Signatures.SecretKey} {data : AttestationData}
    -- The committee index `committeeIndex` and attestation `attestation`.
    {committeeIndex : CommitteeIndex} {attestation : Attestation preset fork}
    -- The honest attestation of the committee on the data is `attestation`.
    (built : honestAttestation config state honest key data committeeIndex = .ok attestation) :
    -- The index names a committee at the slot of the data.
    ∃ committee, getBeaconCommittee state data.slot committeeIndex = .ok committee ∧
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
        -- The signature of the attestation is the aggregate of those signatures.
        Signatures.aggregate signatures.toArray = .ok attestation.signature := by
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
  refine ⟨committee, committeeOk,
    getCommitteeIndices_constructAggregateOfSingleAttestations electra built, sameData, ?_,
    singles.map (·.signature), ?_, by rw [kept] at aggregated; exact aggregated⟩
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
  · rw [List.forall₂_map_right_iff]
    exact made.imp fun _ _ singleMade => (constructSingleAttestation_spec singleMade).2.2.2

/-- Before Electra, the honest attestation of a committee holds its data and honest signers. -/
theorem honestAttestation_signers
    -- The fork is before Electra.
    (before : ¬.pectra ≤ fork)
    -- The honest set `honest`.
    {honest : Finset ValidatorIndex}
    -- The secret key `key` of each validator index, and data `data`.
    {key : ValidatorIndex → Signatures.SecretKey} {data : AttestationData}
    -- The committee index `committeeIndex` and attestation `attestation`.
    {committeeIndex : CommitteeIndex} {attestation : Attestation preset fork}
    -- The honest attestation of the committee on the data is `attestation`.
    (built : honestAttestation config state honest key data committeeIndex = .ok attestation) :
    -- The attestation holds the data.
    attestation.data = data ∧
      -- Each of its attesters is honest.
      ∀ indices, getAttestingIndices state attestation = .ok indices →
        ∀ index ∈ indices, index ∈ honest ∧
          -- The data names a committee of its slot.
          ∃ committee, getBeaconCommittee state data.slot data.index = .ok committee ∧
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
    (early : data.slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat ≤ state.slot.toNat)
    -- Before Deneb, the slot of the state is at most one epoch after the slot of the data.
    (deadline : fork < .dencun → state.slot.toNat ≤ data.slot.toNat + preset.SLOTS_PER_EPOCH.toNat)
    -- The index of the data follows the rule of its fork.
    (indexed : if .glamsterdam ≤ fork then
        -- From Gloas the index is below 2.
        data.index < 2 ∧
          -- From Gloas a vote at its own slot has index 0.
          (isAttestationSameSlot state data = .ok true → data.index = 0)
        -- Before Gloas the index is 0 from Electra, and the committee index before Electra.
      else data.index = if .pectra ≤ fork then 0 else committeeIndex)
    -- The committee index is below the count of committees of a slot in the target epoch.
    (below : committeeIndex < getCommitteeCountPerSlot state data.target.epoch)
    -- The index names the committee `committee` at the slot of the data.
    (committeeOk : getBeaconCommittee state data.slot committeeIndex = .ok committee)
    -- The source is the justified checkpoint of the epoch of the target.
    (source : data.source = if data.target.epoch = getCurrentEpoch state then
        state.currentJustifiedCheckpoint
      else state.previousJustifiedCheckpoint)
    -- The registry holds each honest member, with the public key of its secret key.
    (registered : ∀ index ∈ honestSigners honest committee, ∃ validator,
      -- The registry holds a validator `validator` at that index.
      getValidator state index = .ok validator ∧
        -- The public key of `validator` is that of the secret key of that index.
        validator.pubkey = Signatures.skToPk (key index))
    -- The secret keys of the honest members do not sum to zero.
    (sum : (((honestSigners honest committee).map key).map (·.val)).sum ≠ 0)
    -- The state has a proposer, inside the registry.
    (proposer : ∃ index, getBeaconProposerIndex state = .ok index ∧
      index.toNat < state.validators.data.size)
    -- The honest attestation of the committee on the data is `attestation`.
    (built : honestAttestation config state honest key data committeeIndex = .ok attestation) :
    -- The attestation step accepts the attestation.
    ∃ after, processAttestation config .bls state parentSlot attestation = .ok after ∧
      -- If the state holds the target root for its first slot, the flags below hold.
      (getBlockRoot state data.target.epoch = .ok data.target.root →
        -- Each honest member of the committee then holds the timely target flag in that epoch.
        ∀ index ∈ committee, index ∈ honest → TargetFlagAt (recentParticipation after altair
          (data.target.epoch == getCurrentEpoch state)) index.toNat) := by
  have signer := List.exists_mem_of_ne_nil _ (honestSigners_ne_nil sum)
  -- From Gloas a vote for the block of its own slot has index 0.
  have payloadIndex : .glamsterdam ≤ fork →
      isAttestationSameSlot state data = .ok true → data.index = 0 := fun gloas same => by
    rw [ite_eq_left gloas] at indexed
    exact indexed.2 same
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
    have valid := isValidIndexedAttestation_constructAggregateOfSingleAttestations electra
      (by rw [kept]; exact made) (List.nodup_dedup _) registered sum built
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
    have committees : checkAttestationCommittees state attestation = .ok () := by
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
    have committees : checkAttestationCommittees state attestation = .ok () := by
      unfold checkAttestationCommittees
      have sized : attestation.aggregationBits.bits.size = committee.size := by simp [bits]
      rw [dite_eq_right electra, sameData]
      -- The count and the committee are replaced by their values before any step is unfolded.
      rw [getCommitteeCountPerSlotChecked_of_within holds.within, indexEq, committeeOk]
      simp only [liftAccessor, mapError_ok_bind, ensure, below, ↓reduceIte, ok_bind, sized]
    subst sameData
    obtain ⟨after, processed, flags⟩ := processAttestation_exists_ok altair parentSlot roots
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
