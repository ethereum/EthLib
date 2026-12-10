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

Block processing reads the count in its own state, the same on a chain from the assignment.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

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

/-- An assignment is for an epoch at most one after the current epoch of its state. -/
theorem epoch_le_of_getCommitteeAssignment {state : BeaconState preset fork} {epoch : Epoch}
    {validatorIndex : ValidatorIndex} {assignment : Array ValidatorIndex × CommitteeIndex × Slot}
    (assigned : getCommitteeAssignment state epoch validatorIndex = .ok (some assignment)) :
    epoch.toNat ≤ (getCurrentEpoch state).toNat + 1 := by
  rw [getCommitteeAssignment_eq] at assigned
  obtain ⟨next, nextOk, rest⟩ := bind_ok_iff.mp assigned
  obtain ⟨-, sum⟩ := addChecked_ok_iff.mp (mapError_ok_iff.mp nextOk)
  split at rest
  · rename_i within
    have := UInt64.le_iff_toNat_le.mp within
    simp at sum
    omega
  · cases rest

/-- Along a chain from the state of an assignment, the count of committees of its epoch stays.

The count is the number of committees of a slot.

An activation or an exit lands after the current epoch plus `MAX_SEED_LOOKAHEAD`.

The epoch of an assignment is at most one after the current epoch, so no step changes its count.
-/
theorem getCommitteeCountPerSlot_eq_of_getCommitteeAssignment {config : Config}
    {checks : SignatureChecks} {first last : ForkedBeaconState preset} {epoch : Epoch}
    {validatorIndex : ValidatorIndex} {assignment : Array ValidatorIndex × CommitteeIndex × Slot}
    (lookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (assigned : getCommitteeAssignment first.state epoch validatorIndex = .ok (some assignment))
    (steps : Relation.ReflTransGen (ChainStep config checks) first last) :
    getCommitteeCountPerSlot last.state epoch = getCommitteeCountPerSlot first.state epoch := by
  have near := epoch_le_of_getCommitteeAssignment assigned
  have fixed : epoch ≤ activityFixedEpoch first.state := by
    rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat]
    have := epoch.toNat_lt
    omega
  rw [getCommitteeCountPerSlot, getCommitteeCountPerSlot,
    (activeKept_of_chainSteps steps).getActiveValidatorIndices_eq fixed]

/-- Before Electra, an honest aggregate has its index below the count of every state on its chain.

The count is the number of committees of a slot, in the target epoch of the aggregate.

The chain starts at the state of the assignment, so block processing on it reads the same count.
-/
theorem index_lt_of_constructAggregate_of_chainSteps {config : Config}
    {checks : SignatureChecks} {dutyState state aggregateState : BeaconState preset fork}
    {last : ForkedBeaconState preset} {before : fork < .pectra} {epoch : Epoch}
    {validatorIndex : ValidatorIndex} {committee : Array ValidatorIndex} {index : CommitteeIndex}
    {slot : Slot} {headRoot : Root} {headSlot : Slot} {payloadStatus : PayloadStatus}
    {data : AttestationData} {attestations : List (Attestation preset fork)}
    {aggregate : Attestation preset fork}
    (lookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (assigned :
      getCommitteeAssignment dutyState epoch validatorIndex = .ok (some (committee, index, slot)))
    (atSlot : state.slot = slot)
    (made : getAttestationData state headRoot headSlot index payloadStatus = .ok data)
    (built : constructAggregate aggregateState before data attestations = .ok aggregate)
    (steps : Relation.ReflTransGen (ChainStep config checks) ⟨fork, dutyState⟩ last) :
    aggregate.data.index < getCommitteeCountPerSlot last.state aggregate.data.target.epoch := by
  obtain ⟨target, below⟩ :=
    index_lt_of_constructAggregate_getCommitteeAssignment assigned atSlot made built
  rw [target] at below ⊢
  rw [getCommitteeCountPerSlot_eq_of_getCommitteeAssignment (first := ⟨fork, dutyState⟩)
    lookahead assigned steps]
  exact below

/-- From Electra, an honest aggregate names indices below the count of every state on its chain.

The count is the number of committees of a slot, in the target epoch of the aggregate.

The chain starts at the state of the assignment, so block processing on it reads the same count.
-/
theorem lt_of_mem_getCommitteeIndices_constructAggregateOfSingleAttestations_of_chainSteps
    {config : Config} {checks : SignatureChecks}
    {dutyState state aggregateState : BeaconState preset fork} {last : ForkedBeaconState preset}
    (electra : .pectra ≤ fork) {epoch : Epoch} {validatorIndex : ValidatorIndex}
    {committee : Array ValidatorIndex} {index : CommitteeIndex} {slot : Slot} {headRoot : Root}
    {headSlot : Slot} {committeeIndex : CommitteeIndex} {payloadStatus : PayloadStatus}
    {data : AttestationData} {singles : List SingleAttestation}
    {aggregate : Attestation preset fork}
    (lookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (assigned :
      getCommitteeAssignment dutyState epoch validatorIndex = .ok (some (committee, index, slot)))
    (atSlot : state.slot = slot)
    (made : getAttestationData state headRoot headSlot committeeIndex payloadStatus = .ok data)
    (built : constructAggregateOfSingleAttestations aggregateState data index singles =
      .ok aggregate)
    (steps : Relation.ReflTransGen (ChainStep config checks) ⟨fork, dutyState⟩ last) :
    ∀ named ∈ getCommitteeIndices (aggregate.committeeBits electra),
      named < getCommitteeCountPerSlot last.state aggregate.data.target.epoch := by
  obtain ⟨target, below⟩ := lt_of_mem_getCommitteeIndices_constructAggregateOfSingleAttestations
    electra assigned atSlot made built
  rw [target] at below ⊢
  rw [getCommitteeCountPerSlot_eq_of_getCommitteeAssignment (first := ⟨fork, dutyState⟩)
    lookahead assigned steps]
  exact below

end EthLib.Consensus
