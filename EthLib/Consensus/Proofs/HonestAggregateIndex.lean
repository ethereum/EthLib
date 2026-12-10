module

public import EthLib.Consensus.Proofs.HonestAggregation
public import EthLib.Consensus.Proofs.HonestValidator
public import EthLib.Consensus.Proofs.Transition.ActiveKept

/-!
# Proofs: an honest aggregate names a committee of its slot

The lookup of a committee does not check its index against the count of committees of a slot.

Neither does the construction of an aggregate, which takes the index as an argument.

An honest aggregator takes that index from its committee assignment.

That index is below the count of committees of a slot, in the state of the assignment.

Block processing reads the count in its own state.

The count is the same in both states when chain steps reach them from one state.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork}

/-- Attestation data built at the slot of an assignment has the epoch of that assignment as target.

The state of the data must be at the slot of the assignment. -/
theorem target_epoch_eq_of_getCommitteeAssignment {dutyState state : BeaconState preset fork}
    {epoch : Epoch} {validatorIndex : ValidatorIndex} {committee : Array ValidatorIndex}
    {index : CommitteeIndex} {slot : Slot} {headRoot : Root} {headSlot : Slot}
    {committeeIndex : CommitteeIndex} {payloadStatus : PayloadStatus} {data : AttestationData}
    (assigned :
      getCommitteeAssignment dutyState epoch validatorIndex = .ok (some (committee, index, slot)))
    (atSlot : state.slot = slot)
    (made : getAttestationData state headRoot headSlot committeeIndex payloadStatus = .ok data) :
    data.target.epoch = epoch := by
  rw [target_epoch_eq_of_getAttestationData made, (getAttestationData_eq_ok_iff.mp made).2.2.1,
    atSlot, (getCommitteeAssignment_sound assigned).1]

/-- Before Electra, an aggregate on the data of an assignment has its index below the count.

The count is the number of committees of a slot.

The data is built at the slot of the assignment, with the index of the assignment.

The count is that of the state of the assignment, in the target epoch of the aggregate.

Block processing checks the index against this count, read in its own state. -/
theorem index_lt_of_constructAggregate_getCommitteeAssignment
    {dutyState state aggregateState : BeaconState preset fork} {before : fork < .pectra}
    {epoch : Epoch} {validatorIndex : ValidatorIndex} {committee : Array ValidatorIndex}
    {index : CommitteeIndex} {slot : Slot} {headRoot : Root} {headSlot : Slot}
    {payloadStatus : PayloadStatus} {data : AttestationData}
    {attestations : List (Attestation preset fork)} {aggregate : Attestation preset fork}
    (assigned :
      getCommitteeAssignment dutyState epoch validatorIndex = .ok (some (committee, index, slot)))
    (atSlot : state.slot = slot)
    (made : getAttestationData state headRoot headSlot index payloadStatus = .ok data)
    (built : constructAggregate aggregateState before data attestations = .ok aggregate) :
    aggregate.data.target.epoch = epoch ∧
      aggregate.data.index < getCommitteeCountPerSlot dutyState aggregate.data.target.epoch := by
  obtain ⟨-, below, -⟩ := getCommitteeAssignment_sound assigned
  obtain ⟨-, -, -, -, -, sameData, -⟩ := constructAggregate_spec built
  obtain ⟨indexed, -⟩ := getAttestationData_eq_ok_iff.mp made
  rw [attestationDataIndex_of_lt_pectra before, Except.ok.injEq] at indexed
  have targetEpoch := target_epoch_eq_of_getCommitteeAssignment assigned atSlot made
  rw [sameData, targetEpoch, ← indexed]
  exact ⟨rfl, below⟩

/-- From Electra, an aggregate for the committee of an assignment names indices below the count.

The count is the number of committees of a slot, and the aggregate names one committee.

Its data is built at the slot of the assignment, and its committee index is that of the assignment.

The count is that of the state of the assignment, in the target epoch of the aggregate.

Block processing checks each named index against this count, read in its own state. -/
theorem lt_of_mem_getCommitteeIndices_constructAggregateOfSingleAttestations
    {dutyState state aggregateState : BeaconState preset fork} (electra : .pectra ≤ fork)
    {epoch : Epoch} {validatorIndex : ValidatorIndex} {committee : Array ValidatorIndex}
    {index : CommitteeIndex} {slot : Slot} {headRoot : Root} {headSlot : Slot}
    {committeeIndex : CommitteeIndex} {payloadStatus : PayloadStatus} {data : AttestationData}
    {singles : List SingleAttestation} {aggregate : Attestation preset fork}
    (assigned :
      getCommitteeAssignment dutyState epoch validatorIndex = .ok (some (committee, index, slot)))
    (atSlot : state.slot = slot)
    (made : getAttestationData state headRoot headSlot committeeIndex payloadStatus = .ok data)
    (built : constructAggregateOfSingleAttestations aggregateState data index singles =
      .ok aggregate) :
    aggregate.data.target.epoch = epoch ∧
      ∀ named ∈ getCommitteeIndices (aggregate.committeeBits electra),
        named < getCommitteeCountPerSlot dutyState aggregate.data.target.epoch := by
  obtain ⟨-, below, -⟩ := getCommitteeAssignment_sound assigned
  obtain ⟨-, -, -, -, -, sameData, -⟩ := constructAggregateOfSingleAttestations_spec built
  have targetEpoch := target_epoch_eq_of_getCommitteeAssignment assigned atSlot made
  rw [getCommitteeIndices_constructAggregateOfSingleAttestations electra built, sameData,
    targetEpoch]
  refine ⟨rfl, fun named member => ?_⟩
  rw [List.mem_singleton.mp member]
  exact below

/-- Two states that chain steps reach from one state have the same count of committees per slot.

The epoch must be at most the current epoch of the common state plus `MAX_SEED_LOOKAHEAD`.
-/
theorem getCommitteeCountPerSlot_eq_of_chainSteps {config : Config} {checks : SignatureChecks}
    {base duty last : ForkedBeaconState preset} {epoch : Epoch}
    (fixed : epoch ≤ activityFixedEpoch base.state)
    (toDuty : Relation.ReflTransGen (ChainStep config checks) base duty)
    (toLast : Relation.ReflTransGen (ChainStep config checks) base last) :
    getCommitteeCountPerSlot last.state epoch = getCommitteeCountPerSlot duty.state epoch :=
  ((activeKept_of_chainSteps toLast).getCommitteeCountPerSlot_eq fixed).trans
    ((activeKept_of_chainSteps toDuty).getCommitteeCountPerSlot_eq fixed).symm

/-- Before Electra, an honest aggregate has its index below the count in a later state of its chain.

The count is the number of committees of a slot, in the target epoch of the aggregate.

Chain steps reach the state of the assignment and that later state from one state.

The target epoch must be at most the current epoch of that state plus `MAX_SEED_LOOKAHEAD`.
-/
theorem index_lt_of_constructAggregate_of_chainSteps {config : Config}
    {checks : SignatureChecks} {dutyState state aggregateState : BeaconState preset fork}
    {base last : ForkedBeaconState preset} {before : fork < .pectra} {epoch : Epoch}
    {validatorIndex : ValidatorIndex} {committee : Array ValidatorIndex} {index : CommitteeIndex}
    {slot : Slot} {headRoot : Root} {headSlot : Slot} {payloadStatus : PayloadStatus}
    {data : AttestationData} {attestations : List (Attestation preset fork)}
    {aggregate : Attestation preset fork}
    (assigned :
      getCommitteeAssignment dutyState epoch validatorIndex = .ok (some (committee, index, slot)))
    (atSlot : state.slot = slot)
    (made : getAttestationData state headRoot headSlot index payloadStatus = .ok data)
    (built : constructAggregate aggregateState before data attestations = .ok aggregate)
    (fixed : epoch ≤ activityFixedEpoch base.state)
    (toDuty : Relation.ReflTransGen (ChainStep config checks) base ⟨fork, dutyState⟩)
    (toLast : Relation.ReflTransGen (ChainStep config checks) base last) :
    aggregate.data.index < getCommitteeCountPerSlot last.state aggregate.data.target.epoch := by
  obtain ⟨target, below⟩ :=
    index_lt_of_constructAggregate_getCommitteeAssignment assigned atSlot made built
  rw [target] at below ⊢
  rwa [getCommitteeCountPerSlot_eq_of_chainSteps fixed toDuty toLast]

/-- From Electra, an honest aggregate names indices below the count in a later state of its chain.

The count is the number of committees of a slot, in the target epoch of the aggregate.

Chain steps reach the state of the assignment and that later state from one state.

The target epoch must be at most the current epoch of that state plus `MAX_SEED_LOOKAHEAD`.
-/
theorem lt_of_mem_getCommitteeIndices_constructAggregateOfSingleAttestations_of_chainSteps
    {config : Config} {checks : SignatureChecks}
    {dutyState state aggregateState : BeaconState preset fork}
    {base last : ForkedBeaconState preset} (electra : .pectra ≤ fork) {epoch : Epoch}
    {validatorIndex : ValidatorIndex} {committee : Array ValidatorIndex} {index : CommitteeIndex}
    {slot : Slot} {headRoot : Root} {headSlot : Slot} {committeeIndex : CommitteeIndex}
    {payloadStatus : PayloadStatus} {data : AttestationData} {singles : List SingleAttestation}
    {aggregate : Attestation preset fork}
    (assigned :
      getCommitteeAssignment dutyState epoch validatorIndex = .ok (some (committee, index, slot)))
    (atSlot : state.slot = slot)
    (made : getAttestationData state headRoot headSlot committeeIndex payloadStatus = .ok data)
    (built : constructAggregateOfSingleAttestations aggregateState data index singles =
      .ok aggregate)
    (fixed : epoch ≤ activityFixedEpoch base.state)
    (toDuty : Relation.ReflTransGen (ChainStep config checks) base ⟨fork, dutyState⟩)
    (toLast : Relation.ReflTransGen (ChainStep config checks) base last) :
    ∀ named ∈ getCommitteeIndices (aggregate.committeeBits electra),
      named < getCommitteeCountPerSlot last.state aggregate.data.target.epoch := by
  obtain ⟨target, below⟩ := lt_of_mem_getCommitteeIndices_constructAggregateOfSingleAttestations
    electra assigned atSlot made built
  rw [target] at below ⊢
  rwa [getCommitteeCountPerSlot_eq_of_chainSteps fixed toDuty toLast]

end EthLib.Consensus
