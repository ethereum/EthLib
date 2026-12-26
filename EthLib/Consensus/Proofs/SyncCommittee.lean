module

public import EthLib.Base.Except
public import EthLib.Base.Proofs.MapM
public import EthLib.Base.Proofs.Uint64
public import EthLib.Consensus.Proofs.PayloadTimeliness
public import EthLib.Consensus.SyncCommittee

/-!
# Proofs: the sync committee

Each member of the next sync committee is active in the epoch after the epoch of the state.

The committee has the size of the preset by its type, and may hold a validator more than once.

The draw returns a committee exactly when it draws indices, finds each validator and aggregates.

That committee holds their keys, in the order of the draw, and the aggregate of those keys.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork}

/-- A successful draw selects members of the checked active registry in the next epoch. -/
theorem getNextSyncCommitteeIndices_checked {state : BeaconState preset fork}
    {result : Vector ValidatorIndex preset.SYNC_COMMITTEE_SIZE.toNat}
    (computed : getNextSyncCommitteeIndices state = .ok result) :
    ∃ indices, getActiveValidatorIndicesChecked state (getCurrentEpoch state + 1) = .ok indices ∧
      ∀ index ∈ result.toList, index ∈ indices := by
  simp only [getNextSyncCommitteeIndices, bind_ok_iff, liftArith, mapError_ok_iff] at computed
  obtain ⟨epoch, next, _, _, indices, checked, selected⟩ := computed
  have epochEq : epoch = getCurrentEpoch state + 1 := by
    obtain ⟨fits, value⟩ := addChecked_ok_iff.mp next
    apply UInt64.toNat_inj.mp
    rw [value, toNat_add_of_lt (by simpa using fits)]
  subst epochEq
  refine ⟨indices, checked, ?_⟩
  intro index member
  simpa using mem_of_computeBalanceWeightedSelection selected index member

/-- Each member of the next sync committee is active in the next epoch. -/
theorem mem_getNextSyncCommitteeIndices {state : BeaconState preset fork}
    {result : Vector ValidatorIndex preset.SYNC_COMMITTEE_SIZE.toNat}
    (computed : getNextSyncCommitteeIndices state = .ok result) :
    ∀ index ∈ result.toList,
      index ∈ getActiveValidatorIndices state (getCurrentEpoch state + 1) := by
  obtain ⟨indices, checked, selected⟩ := getNextSyncCommitteeIndices_checked computed
  rw [← getActiveValidatorIndicesChecked_ok checked]
  exact selected

/-- The next sync committee is the selection in turn over the active validators shuffled once.

The next epoch, its seed and its active validators are those of the draw. -/
theorem getNextSyncCommitteeIndices_eq_preshuffled {state : BeaconState preset fork}
    {seed : Bytes32} {active : List ValidatorIndex} {shuffled : Array UInt64}
    -- The current epoch plus one is below `2^64`.
    (room : (getCurrentEpoch state).toNat + 1 < 2 ^ 64)
    -- The seed of the next epoch for sync committees is `seed`.
    (seedOk : getSeed state (getCurrentEpoch state + 1) DOMAIN_SYNC_COMMITTEE = .ok seed)
    -- The validators active in the next epoch are `active`.
    (checked : getActiveValidatorIndicesChecked state (getCurrentEpoch state + 1) = .ok active)
    -- The shuffle of all their positions with the seed is `shuffled`.
    (shuffleOk : computeShuffledPermutation preset active.length.toUInt64 seed = .ok shuffled) :
    -- The committee is the selection in turn over the active validators in shuffled order.
    getNextSyncCommitteeIndices state = computeBalanceWeightedSelection state
      ((List.range active.length).map fun place =>
        active.toArray.getD (shuffled.getD place 0).toNat 0).toArray
      seed preset.SYNC_COMMITTEE_SIZE false := by
  have next : addChecked (getCurrentEpoch state) 1 = .ok (getCurrentEpoch state + 1) :=
    Base.Uint64.addChecked_of_lt (by simpa using room)
  simp only [getNextSyncCommitteeIndices, liftArith, next, seedOk, checked, Except.mapError, bind,
    Except.bind]
  -- Each active validator has a record in the registry.
  refine computeBalanceWeightedSelection_eq_preshuffled (fun index member => ?_)
    (by simpa using shuffleOk)
  obtain ⟨validator, read, _⟩ :=
    (mem_iff_of_getActiveValidatorIndicesChecked_ok checked).mp (by simpa using member)
  exact ⟨validator, by unfold getValidator; rw [read]⟩

/-- The draw of the next sync committee returns a committee exactly when the facts below hold. -/
theorem getNextSyncCommittee_eq_ok_iff {state : BeaconState preset fork}
    {committee : SyncCommittee preset} :
    -- The draw returns `committee` exactly when the facts below hold.
    getNextSyncCommittee state = .ok committee ↔
      -- The draw of indices succeeds.
      ∃ indices, getNextSyncCommitteeIndices state = .ok indices ∧
        (∀ i : Fin preset.SYNC_COMMITTEE_SIZE.toNat, ∃ validator,
          -- Each validator of the draw exists.
          getValidator state indices[i] = .ok validator ∧
          -- Member `i` of the committee has the key of the validator at position `i` of the draw.
          committee.pubkeys[i] = validator.pubkey) ∧
        -- The aggregate of the committee is the aggregate of its keys.
        aggregatePubkeys committee.pubkeys.toArray = .ok committee.aggregatePubkey := by
  unfold getNextSyncCommittee
  simp only [bind_ok_iff, pure, Except.pure]
  constructor
  · rintro ⟨indices, indicesOk, pubkeys, pubkeysOk, aggregate, aggregateOk, rest⟩
    cases rest
    refine ⟨indices, indicesOk, fun i => ?_, aggregateOk⟩
    -- Each key comes from the read of the validator at the same position.
    obtain ⟨validator, found, key⟩ :=
      bind_ok_iff.mp (vector_mapM_ok_getElem pubkeysOk i.val i.isLt)
    exact ⟨validator, found, (Except.ok.inj key).symm⟩
  · rintro ⟨indices, indicesOk, keys, aggregateOk⟩
    refine ⟨indices, indicesOk, committee.pubkeys, vector_mapM_eq_ok_iff.mpr fun i hi => ?_,
      committee.aggregatePubkey, aggregateOk, rfl⟩
    -- Each read of a drawn validator returns the key at the same position.
    obtain ⟨validator, found, key⟩ := keys ⟨i, hi⟩
    exact bind_ok_iff.mpr ⟨validator, found, congrArg Except.ok key.symm⟩

end EthLib.Consensus
