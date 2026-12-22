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

variable {preset : Preset} {fork : Base.Fork} {config : Config}

/-- Attestation data built at the slot of an assignment targets the epoch of that assignment. -/
theorem target_epoch_eq_of_getCommitteeAssignment {dutyState state : BeaconState preset fork}
    -- The epoch `epoch`, validator index `validatorIndex` and committee `committee`.
    {epoch : Epoch} {validatorIndex : ValidatorIndex} {committee : Array ValidatorIndex}
    -- The committee index `index`, slot `slot`, and the head `headRoot` at `headSlot`.
    {index : CommitteeIndex} {slot : Slot} {headRoot : Root} {headSlot : Slot}
    -- The committee index `committeeIndex`, payload status `payloadStatus` and data `data`.
    {committeeIndex : CommitteeIndex} {payloadStatus : PayloadStatus} {data : AttestationData}
    -- In the epoch, the validator is assigned to `committee`, of index `index`, at `slot`.
    (assigned :
      getCommitteeAssignment config dutyState epoch validatorIndex =
        .ok (some { committee, committeeIndex := index, slot }))
    -- The state of the data is at the slot of the assignment.
    (atSlot : state.slot = slot)
    -- The data is built in that state.
    (made : getAttestationData state headRoot headSlot committeeIndex payloadStatus = .ok data) :
    -- The target of the data has the epoch of the assignment.
    data.target.epoch = epoch := by
  rw [target_epoch_eq_of_getAttestationData made, (getAttestationData_eq_ok_iff.mp made).2.2.1,
    atSlot, (getCommitteeAssignment_sound assigned).1]

/-- Before Electra, an aggregate on the data of an assignment has its index below the count. -/
theorem index_lt_of_constructAggregate_getCommitteeAssignment
    -- The states `dutyState`, `state` and `aggregateState`, and the fork is before Electra.
    {dutyState state aggregateState : BeaconState preset fork} {before : fork < .pectra}
    -- The epoch `epoch`, validator index `validatorIndex` and committee `committee`.
    {epoch : Epoch} {validatorIndex : ValidatorIndex} {committee : Array ValidatorIndex}
    -- The committee index `index`, slot `slot`, and the head `headRoot` at `headSlot`.
    {index : CommitteeIndex} {slot : Slot} {headRoot : Root} {headSlot : Slot}
    -- The head payload status `payloadStatus` and data `data`.
    {payloadStatus : PayloadStatus} {data : AttestationData}
    -- The attestations `attestations` and aggregate `aggregate`.
    {attestations : List (Attestation preset fork)} {aggregate : Attestation preset fork}
    -- In the epoch, the validator is assigned to `committee`, of index `index`, at `slot`.
    (assigned :
      getCommitteeAssignment config dutyState epoch validatorIndex =
        .ok (some { committee, committeeIndex := index, slot }))
    -- The state of the data is at the slot of the assignment.
    (atSlot : state.slot = slot)
    -- The data is built in that state, with the committee index of the assignment.
    (made : getAttestationData state headRoot headSlot index payloadStatus = .ok data)
    -- The aggregate is built on the data from some attestations.
    (built : constructAggregate config aggregateState before data attestations = .ok aggregate) :
    -- The target of the aggregate has the epoch of the assignment.
    aggregate.data.target.epoch = epoch ∧
      aggregate.data.index <
      -- Its index is below the count of committees per slot of the assignment state, in that epoch.
        getCommitteeCountPerSlot config dutyState aggregate.data.target.epoch := by
  -- Block processing checks the index against this count, read in its own state.
  obtain ⟨-, below, -⟩ := getCommitteeAssignment_sound assigned
  obtain ⟨-, -, -, -, -, sameData, -⟩ := constructAggregate_spec built
  obtain ⟨indexed, -⟩ := getAttestationData_eq_ok_iff.mp made
  rw [attestationDataIndex_of_lt_pectra before, Except.ok.injEq] at indexed
  have targetEpoch := target_epoch_eq_of_getCommitteeAssignment assigned atSlot made
  rw [sameData, targetEpoch, ← indexed]
  exact ⟨rfl, below⟩

/-- From Electra, an aggregate for the committee of an assignment names indices below the count. -/
theorem lt_of_mem_getCommitteeIndices_constructAggregateOfSingleAttestations
    -- The states `dutyState`, `state` and `aggregateState`, and the fork is Electra or later.
    {dutyState state aggregateState : BeaconState preset fork} (electra : .pectra ≤ fork)
    -- The epoch `epoch`, validator index `validatorIndex` and committee `committee`.
    {epoch : Epoch} {validatorIndex : ValidatorIndex} {committee : Array ValidatorIndex}
    -- The committee index `index`, slot `slot`, and the head `headRoot` at `headSlot`.
    {index : CommitteeIndex} {slot : Slot} {headRoot : Root} {headSlot : Slot}
    -- The committee index `committeeIndex`, payload status `payloadStatus` and data `data`.
    {committeeIndex : CommitteeIndex} {payloadStatus : PayloadStatus} {data : AttestationData}
    -- The singles `singles` and aggregate `aggregate`.
    {singles : List (SingleAttestation fork)} {aggregate : Attestation preset fork}
    -- In the epoch, the validator is assigned to `committee`, of index `index`, at `slot`.
    (assigned :
      getCommitteeAssignment config dutyState epoch validatorIndex =
        .ok (some { committee, committeeIndex := index, slot }))
    -- The state of the data is at the slot of the assignment.
    (atSlot : state.slot = slot)
    -- The data is built in that state.
    (made : getAttestationData state headRoot headSlot committeeIndex payloadStatus = .ok data)
    -- The aggregate is built on the data from single attestations, for the committee `index`.
    (built : constructAggregateOfSingleAttestations config aggregateState data index singles =
      .ok aggregate) :
    -- The target of the aggregate has the epoch of the assignment.
    aggregate.data.target.epoch = epoch ∧
      -- Each committee index it names is below the count of committees of a slot.
      ∀ named ∈ getCommitteeIndices (aggregate.committeeBits electra),
        -- The count is that of the state of the assignment, in the target epoch.
        named < getCommitteeCountPerSlot config dutyState aggregate.data.target.epoch := by
  -- Block processing checks each named index against this count, read in its own state.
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

Neither run may cross into PQ, whose upgrade changes the registry and the rule of the count.
-/
theorem getCommitteeCountPerSlot_eq_of_chainSteps {config : Config} {checks : SignatureChecks}
    {base duty last : ForkedBeaconState preset} {epoch : Epoch}
    -- The epoch is at most the current epoch of the common state plus `MAX_SEED_LOOKAHEAD`.
    (fixed : epoch ≤ activityFixedEpoch base.state)
    -- Chain steps reach the duty state from the common state.
    (toDuty : Relation.ReflTransGen (ChainStep config checks) base duty)
    -- Chain steps reach the later state from the common state.
    (toLast : Relation.ReflTransGen (ChainStep config checks) base last)
    -- The run to the duty state does not cross into PQ.
    (dutyWithin : PqUncrossed base.fork duty.fork)
    -- The run to the later state does not cross into PQ.
    (lastWithin : PqUncrossed base.fork last.fork) :
    getCommitteeCountPerSlot config last.state epoch =
      getCommitteeCountPerSlot config duty.state epoch := by
  -- Both states are before PQ, or both are from PQ, so the two forks give one rule of the count.
  have rules : getCommitteeCountPerSlot config last.state epoch =
      getCommitteeCountPerSlot config last.state epoch duty.fork := by
    by_cases late : Fork.pq ≤ duty.fork
    · have lastLate : Fork.pq ≤ last.fork := Nat.le_trans
        (dutyWithin.resolve_left (Nat.not_lt.mpr late)) (fork_le_of_chainSteps toLast)
      simp only [getCommitteeCountPerSlot, committeeCountOf, late, lastLate, ↓reduceIte]
    · have lastEarly : ¬Fork.pq ≤ last.fork := fun lastLate => late (Nat.le_trans
        (lastWithin.resolve_left (Nat.not_lt.mpr lastLate)) (fork_le_of_chainSteps toDuty))
      simp only [getCommitteeCountPerSlot, committeeCountOf, late, lastEarly, ↓reduceIte]
  rw [rules]
  have keptLast := activeKept_of_chainSteps toLast lastWithin
  have keptDuty := activeKept_of_chainSteps toDuty dutyWithin
  exact (keptLast.getCommitteeCountPerSlot_eq fixed duty.fork).trans
    (keptDuty.getCommitteeCountPerSlot_eq fixed duty.fork).symm

/-- Before Electra, an honest aggregate has its index below the count in a later state of its chain.

The count is the number of committees of a slot, in the target epoch of the aggregate.

Chain steps reach the state of the assignment and that later state from one state.

The target epoch must be at most the current epoch of that state plus `MAX_SEED_LOOKAHEAD`.

The later state must be before PQ.
-/
theorem index_lt_of_constructAggregate_of_chainSteps {config : Config}
    -- The checks `checks`, and the states `dutyState`, `state` and `aggregateState`.
    {checks : SignatureChecks} {dutyState state aggregateState : BeaconState preset fork}
    -- The common state `base`, later state `last` and epoch `epoch`, with a fork before Electra.
    {base last : ForkedBeaconState preset} {before : fork < .pectra} {epoch : Epoch}
    -- The validator index `validatorIndex`, committee `committee` and committee index `index`.
    {validatorIndex : ValidatorIndex} {committee : Array ValidatorIndex} {index : CommitteeIndex}
    -- The slot `slot`, the head `headRoot` at `headSlot`, and its payload status `payloadStatus`.
    {slot : Slot} {headRoot : Root} {headSlot : Slot} {payloadStatus : PayloadStatus}
    -- The data `data` and attestations `attestations`.
    {data : AttestationData} {attestations : List (Attestation preset fork)}
    -- The aggregate `aggregate`.
    {aggregate : Attestation preset fork}
    -- In the epoch, the validator is assigned to `committee`, of index `index`, at `slot`.
    (assigned :
      getCommitteeAssignment config dutyState epoch validatorIndex =
        .ok (some { committee, committeeIndex := index, slot }))
    -- The state of the data is at the slot of the assignment.
    (atSlot : state.slot = slot)
    -- The data is built in that state, with the committee index of the assignment.
    (made : getAttestationData state headRoot headSlot index payloadStatus = .ok data)
    -- The aggregate is built on the data from some attestations.
    (built : constructAggregate config aggregateState before data attestations = .ok aggregate)
    -- The epoch is at most the current epoch of the common state plus `MAX_SEED_LOOKAHEAD`.
    (fixed : epoch ≤ activityFixedEpoch base.state)
    -- Chain steps reach the state of the assignment from the common state.
    (toDuty : Relation.ReflTransGen (ChainStep config checks) base ⟨fork, dutyState⟩)
    -- Chain steps reach the later state from the common state.
    (toLast : Relation.ReflTransGen (ChainStep config checks) base last)
    (lastBefore : last.fork < .pq) :
    aggregate.data.index <
    -- The index is below the count of committees of a slot of the later state, in the target epoch.
      getCommitteeCountPerSlot config last.state aggregate.data.target.epoch := by
  obtain ⟨target, below⟩ :=
    index_lt_of_constructAggregate_getCommitteeAssignment assigned atSlot made built
  rw [target] at below ⊢
  rwa [getCommitteeCountPerSlot_eq_of_chainSteps fixed toDuty toLast
    (.of_lt_pq (Nat.lt_trans before (by decide))) (.of_lt_pq lastBefore)]

/-- From Electra, an honest aggregate names indices below the count in a later state of its chain.

The count is the number of committees of a slot, in the target epoch of the aggregate.

Chain steps reach the state of the assignment and that later state from one state.

The target epoch must be at most the current epoch of that state plus `MAX_SEED_LOOKAHEAD`.

Neither run may cross into PQ.
-/
theorem lt_of_mem_getCommitteeIndices_constructAggregateOfSingleAttestations_of_chainSteps
    -- The configuration `config` and checks `checks`.
    {config : Config} {checks : SignatureChecks}
    -- The assignment state `dutyState`, state `state` and aggregate state `aggregateState`.
    {dutyState state aggregateState : BeaconState preset fork}
    -- The common state `base`, the later state `last`, the epoch `epoch`, and a fork from Electra.
    {base last : ForkedBeaconState preset} (electra : .pectra ≤ fork) {epoch : Epoch}
    -- The validator index `validatorIndex`, committee `committee` and committee index `index`.
    {validatorIndex : ValidatorIndex} {committee : Array ValidatorIndex} {index : CommitteeIndex}
    -- The slot `slot`, the head `headRoot` at `headSlot`, and committee index `committeeIndex`.
    {slot : Slot} {headRoot : Root} {headSlot : Slot} {committeeIndex : CommitteeIndex}
    -- The head payload status `payloadStatus`, data `data` and singles `singles`.
    {payloadStatus : PayloadStatus} {data : AttestationData}
    {singles : List (SingleAttestation fork)}
    -- The aggregate `aggregate`.
    {aggregate : Attestation preset fork}
    -- In the epoch, the validator is assigned to `committee`, of index `index`, at `slot`.
    (assigned :
      getCommitteeAssignment config dutyState epoch validatorIndex =
        .ok (some { committee, committeeIndex := index, slot }))
    -- The state of the data is at the slot of the assignment.
    (atSlot : state.slot = slot)
    -- The data is built in that state.
    (made : getAttestationData state headRoot headSlot committeeIndex payloadStatus = .ok data)
    -- The aggregate is built on the data from single attestations, for the committee `index`.
    (built : constructAggregateOfSingleAttestations config aggregateState data index singles =
      .ok aggregate)
    -- The epoch is at most the current epoch of the common state plus `MAX_SEED_LOOKAHEAD`.
    (fixed : epoch ≤ activityFixedEpoch base.state)
    -- Chain steps reach the state of the assignment from the common state.
    (toDuty : Relation.ReflTransGen (ChainStep config checks) base ⟨fork, dutyState⟩)
    -- Chain steps reach the later state from the common state.
    (toLast : Relation.ReflTransGen (ChainStep config checks) base last)
    -- The run to the state of the assignment does not cross into PQ.
    (dutyWithin : PqUncrossed base.fork fork)
    -- The run to the later state does not cross into PQ.
    (lastWithin : PqUncrossed base.fork last.fork) :
    -- Each committee index that the aggregate names is below a count of the later state.
    ∀ named ∈ getCommitteeIndices (aggregate.committeeBits electra),
      -- The count is that of the committees of a slot, in the target epoch of the aggregate.
      named < getCommitteeCountPerSlot config last.state aggregate.data.target.epoch := by
  obtain ⟨target, below⟩ := lt_of_mem_getCommitteeIndices_constructAggregateOfSingleAttestations
    electra assigned atSlot made built
  rw [target] at below ⊢
  rwa [getCommitteeCountPerSlot_eq_of_chainSteps fixed toDuty toLast dutyWithin lastWithin]

end EthLib.Consensus
