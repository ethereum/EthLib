module

public import EthLib.Consensus.BeaconApi.Committees
public import EthLib.Consensus.Gossip.SyncCommittee
public import EthLib.Consensus.Proofs.Accessors
public import EthLib.Consensus.Proofs.PayloadTimeliness
public import EthLib.Consensus.Proofs.ShufflePermutation
public import EthLib.Consensus.Proofs.Time
public import EthLib.Consensus.Proofs.BeaconApi.Responses
public import EthLib.Serialization.Proofs.Ssz.Typed.Collections
public import EthLib.Serialization.Proofs.Ssz.Typed.Container
import EthLib.Consensus.Proofs.BeaconApi.Encoding
import EthLib.Consensus.Proofs.BeaconApi.Registries
import EthLib.Consensus.Proofs.Preset
import EthLib.Serialization.Proofs.Ssz.Typed.Bounds

/-!
# Proofs: the committee answers of the Beacon API

The beacon, sync and payload timeliness committee answers: what each holds, and when each refuses.
-/

@[expose] public section

namespace EthLib.Consensus.BeaconApi

open Base

variable {preset : Preset} {fork : Fork} {config : Config}

/-! ## Beacon committees -/

/-- For a slot of the epoch of a shuffle, the beacon committee is cut from that shuffle. -/
private theorem getBeaconCommittee_of_shuffle {state : BeaconState preset fork} {epoch : Epoch}
    {active : Array ValidatorIndex} {shuffled : Array UInt64}
    (shuffleOk : attesterShuffle state epoch = .ok (active, shuffled)) {slot : Slot}
    (slotEpoch : computeEpochAtSlot preset slot = epoch) (index : CommitteeIndex) :
    getBeaconCommittee config state slot index =
      beaconCommitteeOf preset slot index (getCommitteeCountPerSlot config state epoch) active
        shuffled := by
  subst slotEpoch
  exact getBeaconCommittee_eq_of_attesterShuffle shuffleOk index

/-- The positions of the rows of a grid, row after row, are the positions below its size. -/
private theorem flatMap_range_rows (rows width : Nat) :
    (List.range rows).flatMap (fun row => (List.range width).map (row * width + ·)) =
      List.range (rows * width) := by
  induction rows with
  | zero => simp
  | succ rows ih =>
    rw [List.range_succ, List.flatMap_append, ih, List.flatMap_singleton, Nat.succ_mul,
      List.range_add]

/-- A committee is in the answer exactly when it is a beacon committee of the epoch that matches. -/
theorem epochCommittees_mem {state : BeaconState preset fork} {epoch : Epoch}
    {index : Option CommitteeIndex} {slot : Option Slot} {committees : List Committee}
    -- The committees of the epoch that match the index and slot filters.
    (computed : epochCommittees config state epoch index slot = .ok committees)
    {committee : Committee} :
    -- The committee is in the answer exactly when the rest holds.
    committee ∈ committees ↔
      -- Its slot is in the epoch.
      computeEpochAtSlot preset committee.slot = epoch ∧
      -- Its index is below the count of committees of a slot.
      committee.index < getCommitteeCountPerSlot config state epoch ∧
      -- It matches the index filter, if any.
      (∀ named ∈ index, named = committee.index) ∧ (∀ named ∈ slot, named = committee.slot) ∧
      -- Its members are those of the beacon committee of its slot and index.
      getBeaconCommittee config state committee.slot committee.index =
        .ok committee.validators := by
  simp only [epochCommittees, bind_ok_iff, liftArith, mapError_ok_iff] at computed
  obtain ⟨slots, slotsOk, ⟨active, shuffled⟩, shuffleOk, mapped⟩ := computed
  constructor
  · intro mem
    obtain ⟨⟨s, i⟩, posMem, made⟩ := mapM_ok_mem mapped committee mem
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at made
    obtain ⟨validators, validatorsOk, rfl⟩ := made
    simp only [List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_range,
      Prod.mk.injEq] at posMem
    obtain ⟨s', ⟨sMem, sFilter⟩, i', ⟨⟨n, nLt, rfl⟩, iFilter⟩, rfl, rfl⟩ := posMem
    have sEpoch := mem_epochSlots slotsOk sMem
    refine ⟨sEpoch, ?_, ?_, ?_,
      by rw [getBeaconCommittee_of_shuffle shuffleOk sEpoch]; exact validatorsOk⟩
    · have := (getCommitteeCountPerSlot config state epoch).toNat_lt
      simp only [UInt64.lt_iff_toNat_lt, Nat.toUInt64_eq, UInt64.toNat_ofNat']
      rw [Nat.mod_eq_of_lt (by omega)]
      exact nLt
    · cases index <;> simp_all
    · cases slot <;> simp_all
  · rintro ⟨sEpoch, iLt, iFilter, sFilter, committeeOk⟩
    -- A committee with a value comes from a positive count, so an epoch has a slot.
    have positive : preset.SLOTS_PER_EPOCH ≠ 0 := by
      intro zero
      obtain ⟨_, _, count, _, _, countEq, countOk⟩ := getBeaconCommittee_ok committeeOk
      apply count_ne_zero_of_computeCommittee countOk
      apply UInt64.toNat_inj.mp
      rw [countEq, zero]
      simp
    have sMem := mem_epochSlots_of_epoch positive slotsOk sEpoch
    have iNat : committee.index.toNat.toUInt64 = committee.index := by simp
    have posMem : (committee.slot, committee.index) ∈
        (slots.filter fun s => slot.all (· == s)).flatMap fun s =>
          (((List.range (getCommitteeCountPerSlot config state epoch).toNat).map
              Nat.toUInt64).filter
            fun i => index.all (· == i)).map (s, ·) := by
      simp only [List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_range, Prod.mk.injEq]
      refine ⟨committee.slot, ⟨sMem, ?_⟩, committee.index,
        ⟨⟨committee.index.toNat, UInt64.lt_iff_toNat_lt.mp iLt, iNat⟩, ?_⟩, rfl, rfl⟩
      · cases slot <;> simp_all
      · cases index <;> simp_all
    obtain ⟨found, foundMem, made⟩ := exists_mem_of_mapM_ok mapped posMem
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at made
    obtain ⟨validators, validatorsOk, rfl⟩ := made
    rw [getBeaconCommittee_of_shuffle shuffleOk sEpoch, validatorsOk, Except.ok.injEq]
      at committeeOk
    rw [committeeOk] at foundMem
    exact foundMem

/-- Without a filter, the committee members of a successful answer permute the active validators.

The committee counts of the configuration must be valid, though only PQ reads them. -/
theorem epochCommittees_partition (valid : config.CommitteeCountsValid preset)
    {state : BeaconState preset fork} {epoch : Epoch}
    {committees : List Committee}
    (computed : epochCommittees config state epoch none none = .ok committees) :
    -- The members of the committees, put end to end, are a permutation of the active validators.
    (committees.flatMap (·.validators.toList)).Perm (getActiveValidatorIndices state epoch) := by
  simp only [epochCommittees, bind_ok_iff, liftArith, mapError_ok_iff] at computed
  obtain ⟨slots, slotsOk, ⟨active, shuffled⟩, shuffleOk, mapped⟩ := computed
  have keepAll : ∀ {α : Type} (list : List α), list.filter (fun _ => true) = list :=
    fun _ => List.filter_eq_self.mpr fun _ _ => rfl
  simp only [Option.all_none, keepAll] at mapped
  obtain ⟨seed, seedOk, permuted, rfl⟩ := attesterShuffle_ok shuffleOk
  have rounds := (computeShuffledPermutation_ok permuted).2.1
  -- Each position of the epoch gives the committee that its place in the epoch numbers.
  have atPosition : ∀ x ∈ slots.flatMap (fun s =>
      ((List.range (getCommitteeCountPerSlot config state epoch).toNat).map Nat.toUInt64).map
        (s, ·)),
      ∃ validators position count,
        beaconCommitteeOf preset x.1 x.2 (getCommitteeCountPerSlot config state epoch)
          (getActiveValidatorIndices state epoch).toArray shuffled = .ok validators ∧
        position.toNat = (x.1 % preset.SLOTS_PER_EPOCH).toNat *
          (getCommitteeCountPerSlot config state epoch).toNat + x.2.toNat ∧
        count.toNat = (getCommitteeCountPerSlot config state epoch).toNat *
          preset.SLOTS_PER_EPOCH.toNat ∧
        computeCommittee preset (getActiveValidatorIndices state epoch).toArray seed position
          count = .ok validators := by
    intro x member
    obtain ⟨committee, _, made⟩ := exists_mem_of_mapM_ok mapped member
    simp only [bind_ok_iff, pure, Except.pure] at made
    obtain ⟨validators, validatorsOk, _⟩ := made
    have xEpoch : computeEpochAtSlot preset x.1 = epoch := by
      simp only [List.mem_flatMap, List.mem_map] at member
      obtain ⟨s, sMem, _, _, rfl⟩ := member
      exact mem_epochSlots slotsOk sMem
    have viaGet := validatorsOk
    rw [← getBeaconCommittee_of_shuffle shuffleOk xEpoch] at viaGet
    obtain ⟨seed', position, count, seedOk', positionEq, countEq, committeeOk⟩ :=
      getBeaconCommittee_ok viaGet
    rw [xEpoch, seedOk, Except.ok.injEq] at seedOk'
    subst seedOk'
    rw [xEpoch] at positionEq countEq committeeOk
    exact ⟨validators, position, count, validatorsOk, positionEq, countEq, committeeOk⟩
  obtain ⟨slotsFit, slotsEq⟩ := epochSlots_eq_ok_iff.mp slotsOk
  have lengthPos := preset.slotsPerEpoch_toNat_pos
  have perPos : 0 < (getCommitteeCountPerSlot config state epoch).toNat :=
    UInt64.le_iff_toNat_le.mp (one_le_getCommitteeCountPerSlot valid state epoch)
  -- The first committee of the epoch fixes the count and bounds the active validators.
  have firstMem : (epoch * preset.SLOTS_PER_EPOCH + (0 : Nat).toUInt64, (0 : Nat).toUInt64) ∈
      slots.flatMap (fun s =>
        ((List.range (getCommitteeCountPerSlot config state epoch).toNat).map Nat.toUInt64).map
          (s, ·)) := by
    rw [slotsEq]
    simp only [List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
    exact ⟨_, ⟨0, lengthPos, rfl⟩, _, ⟨0, perPos, rfl⟩, rfl, rfl⟩
  obtain ⟨_, _, count, _, _, countEq, first⟩ := atPosition _ firstMem
  have countFits :
      (getCommitteeCountPerSlot config state epoch).toNat * preset.SLOTS_PER_EPOCH.toNat <
        2 ^ 64 := countEq ▸ count.toNat_lt
  -- The last committee, at the last slot and index, bounds the slices of the shuffle.
  have offsetLt : preset.SLOTS_PER_EPOCH.toNat - 1 < preset.SLOTS_PER_EPOCH.toNat := by omega
  have indexLt : (getCommitteeCountPerSlot config state epoch).toNat - 1 <
      (getCommitteeCountPerSlot config state epoch).toNat := by omega
  have lastMem : (epoch * preset.SLOTS_PER_EPOCH + (preset.SLOTS_PER_EPOCH.toNat - 1).toUInt64,
      ((getCommitteeCountPerSlot config state epoch).toNat - 1).toUInt64) ∈
      slots.flatMap (fun s =>
        ((List.range (getCommitteeCountPerSlot config state epoch).toNat).map Nat.toUInt64).map
          (s, ·)) := by
    rw [slotsEq]
    simp only [List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
    exact ⟨_, ⟨_, offsetLt, rfl⟩, _, ⟨_, indexLt, rfl⟩, rfl, rfl⟩
  obtain ⟨_, position, _, _, positionEq, _, last⟩ := atPosition _ lastMem
  have positionNext : position.toNat + 1 =
      (getCommitteeCountPerSlot config state epoch).toNat * preset.SLOTS_PER_EPOCH.toNat := by
    rw [positionEq, UInt64.toNat_mod, toNat_epochSlot slotsFit offsetLt, Nat.mul_comm epoch.toNat,
      Nat.mul_add_mod, Nat.mod_eq_of_lt offsetLt, Nat.toUInt64_eq, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt
        (Nat.lt_trans indexLt (getCommitteeCountPerSlot config state epoch).toNat_lt),
      Nat.add_assoc, Nat.sub_add_cancel perPos, ← Nat.succ_mul, Nat.succ_eq_add_one,
      Nat.sub_add_cancel lengthPos, Nat.mul_comm]
  have fits : (getActiveValidatorIndices state epoch).length *
      ((getCommitteeCountPerSlot config state epoch).toNat * preset.SLOTS_PER_EPOCH.toNat) <
        2 ^ 64 := by
    obtain ⟨_, ⟨_, fits⟩, _, _⟩ := exists_computeCommittee_eq_ok_iff.mp ⟨_, last⟩
    simpa [positionNext] using fits
  have sizeFits : (getActiveValidatorIndices state epoch).toArray.size < 2 ^ 64 := by
    have : 1 ≤ (getCommitteeCountPerSlot config state epoch).toNat * preset.SLOTS_PER_EPOCH.toNat :=
      Nat.mul_pos perPos lengthPos
    simp only [List.size_toArray]
    exact Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ this) fits
  -- The shuffle of the epoch has a value, so it bounds the active validators or has no round.
  have small := (computeShuffledPermutation_ok permuted).1
  rw [UInt64.toNat_ofNat_of_lt' sizeFits] at small
  have sliceFits : (getActiveValidatorIndices state epoch).toArray.size * count.toNat < 2 ^ 64 := by
    simpa [countEq] using fits
  -- Each committee is the slice of the shuffle at its place in the epoch.
  have sliceAt : ∀ x ∈ slots.flatMap (fun s =>
      ((List.range (getCommitteeCountPerSlot config state epoch).toNat).map Nat.toUInt64).map
        (s, ·)),
      (do
        let validators ← beaconCommitteeOf preset x.1 x.2
          (getCommitteeCountPerSlot config state epoch)
          (getActiveValidatorIndices state epoch).toArray shuffled
        pure { index := x.2, slot := x.1, validators := validators } :
          Except AccessorError Committee) =
        .ok { index := x.2, slot := x.1, validators := (Shuffle.committeeSlice preset
          (getActiveValidatorIndices state epoch).toArray seed count.toNat
          ((x.1 % preset.SLOTS_PER_EPOCH).toNat *
              (getCommitteeCountPerSlot config state epoch).toNat +
            x.2.toNat)).toArray } := by
    intro x member
    obtain ⟨validators, position, count', validatorsOk, positionEq, countEq', committeeOk⟩ :=
      atPosition x member
    have sameCount : count' = count := UInt64.toNat_inj.mp (countEq'.trans countEq.symm)
    subst sameCount
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at member
    obtain ⟨s, _, _, ⟨n, nLt, rfl⟩, rfl⟩ := member
    have nNat : n.toUInt64.toNat = n := by
      have := (getCommitteeCountPerSlot config state epoch).toNat_lt
      simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']
      exact Nat.mod_eq_of_lt (by omega)
    have modLt : (s % preset.SLOTS_PER_EPOCH).toNat < preset.SLOTS_PER_EPOCH.toNat := by
      rw [UInt64.toNat_mod]
      exact Nat.mod_lt _ lengthPos
    have positionLt : position.toNat < count'.toNat := by
      rw [positionEq, countEq', nNat]
      calc (s % preset.SLOTS_PER_EPOCH).toNat *
            (getCommitteeCountPerSlot config state epoch).toNat + n
          < ((s % preset.SLOTS_PER_EPOCH).toNat + 1) *
              (getCommitteeCountPerSlot config state epoch).toNat := by rw [Nat.succ_mul]; omega
        _ ≤ preset.SLOTS_PER_EPOCH.toNat * (getCommitteeCountPerSlot config state epoch).toNat :=
          Nat.mul_le_mul_right _ modLt
        _ = _ := Nat.mul_comm _ _
    have sliceOk := computeCommittee_of_mem (preset := preset) (seed := seed) small rounds
      sliceFits _ (List.mem_range.mpr positionLt)
    rw [UInt64.ofNat_toNat, committeeOk, Except.ok.injEq] at sliceOk
    rw [validatorsOk, ← positionEq, sliceOk]
    rfl
  have committeesEq := (mapM_eq_ok_map sliceAt).symm.trans mapped
  rw [Except.ok.injEq] at committeesEq
  subst committeesEq
  rw [List.flatMap_map]
  -- The places of the committees, in order, are all the places of the epoch.
  have placesEq : (slots.flatMap (fun s =>
      ((List.range (getCommitteeCountPerSlot config state epoch).toNat).map Nat.toUInt64).map
        (s, ·))).map (fun x : Slot × CommitteeIndex =>
          (x.1 % preset.SLOTS_PER_EPOCH).toNat *
              (getCommitteeCountPerSlot config state epoch).toNat +
            x.2.toNat) = List.range count.toNat := by
    rw [slotsEq, List.map_flatMap, List.flatMap_map, countEq, Nat.mul_comm,
      ← flatMap_range_rows, List.flatMap_def, List.flatMap_def]
    congr 1
    apply List.map_congr_left
    intro offset offsetMem
    rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro n nMem
    have offsetLt := List.mem_range.mp offsetMem
    have nLt := List.mem_range.mp nMem
    have perSmall := (getCommitteeCountPerSlot config state epoch).toNat_lt
    simp only [Function.comp_apply, UInt64.toNat_mod, toNat_epochSlot slotsFit offsetLt,
      Nat.mul_comm epoch.toNat, Nat.mul_add_mod, Nat.mod_eq_of_lt offsetLt, Nat.toUInt64_eq,
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans nLt perSmall)]
  have partition := computeCommittee_partition (preset := preset) (seed := seed)
    (UInt64.lt_iff_toNat_lt.mpr (by rw [countEq]; exact Nat.mul_pos perPos lengthPos))
    (computeCommittee_mapM small rounds sliceFits)
  rw [List.flatMap_map, ← placesEq, List.flatMap_map] at partition
  simpa using partition

/-- An epoch after the next one gives the error with code 400. -/
theorem committeesResponse_epoch_bound {state : BeaconState preset fork} {epoch : Epoch}
    (late : (getCurrentEpoch state).toNat + 1 < epoch.toNat)
    (index : Option CommitteeIndex) (slot : Option Slot) :
    ∃ message, committeesResponse config state (some epoch) index slot =
      .error { code := 400, message } := by
  simp only [committeesResponse, Option.getD_some, Nat.not_le.mpr late]
  exact ⟨_, rfl⟩

/-- An epoch whose RANDAO mix the state no longer holds gives the error with code 400.

Its mix is read from the buffer of the state.

The epoch plus the length of that buffer is at most the next epoch plus the lookahead of seeds. -/
theorem committeesResponse_epoch_old {state : BeaconState preset fork} {epoch : Epoch}
    (old : epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat ≤
      (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1)
    (index : Option CommitteeIndex) (slot : Option Slot) :
    ∃ message, committeesResponse config state (some epoch) index slot =
      .error { code := 400, message } := by
  by_cases late : (getCurrentEpoch state).toNat + 1 < epoch.toNat
  · exact committeesResponse_epoch_bound late index slot
  · simp only [committeesResponse, Option.getD_some, Nat.not_lt.mp late, Nat.not_lt.mpr old]
    exact ⟨_, rfl⟩

/-! ## Sync committees -/

/-- Each seat of the answer holds the first validator whose key is the key of the seat. -/
theorem epochSyncCommittees_validators {state : BeaconState preset fork}
    -- The fork is Altair or later.
    {altair : .altair ≤ fork} {epoch : Epoch} {answer : SyncCommitteeIndices}
    {committee : SyncCommittee preset}
    -- The keys are those of the sync committee of the period of the epoch.
    (committeeOk : syncCommitteeOf state altair epoch = .ok committee)
    -- The sync committees endpoint answers for that epoch.
    (computed : epochSyncCommittees state altair epoch = .ok answer) :
    -- The answer has one validator for each seat of the committee.
    answer.validators.length = preset.SYNC_COMMITTEE_SIZE.toNat ∧
      -- The validator at each seat is the first of the registry that holds the key of the seat.
      ∀ seat (seatLt : seat < preset.SYNC_COMMITTEE_SIZE.toNat),
        answer.validators[seat]? = resolveValidatorId state (.pubkey committee.pubkeys[seat]) := by
  simp only [epochSyncCommittees, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨found, foundOk, validators, validatorsOk, rfl⟩ := computed
  rw [committeeOk, Except.ok.injEq] at foundOk
  subst foundOk
  have length := mapM_ok_length validatorsOk
  simp only [Vector.length_toList] at length
  refine ⟨length, fun seat seatLt => ?_⟩
  have step := mapM_ok_getElem validatorsOk seat (by simpa using seatLt)
  simp only [Vector.getElem_toList] at step
  split at step <;> simp_all

/-- The slices of a committee are the key lists of its subcommittees, in order. -/
theorem syncAggregates_pubkeys (committee : SyncCommittee preset) :
    syncAggregates preset committee.pubkeys.toList =
      (List.range Networking.Enr.SYNC_COMMITTEE_SUBNET_COUNT).map
        (syncSubcommitteePubkeys committee) := rfl

/-- The slices of the answer, put end to end, give back the indices of the seats.

The count of subnets must divide the size of a sync committee. -/
theorem epochSyncCommittees_aggregates {state : BeaconState preset fork}
    {altair : .altair ≤ fork} {epoch : Epoch} {answer : SyncCommitteeIndices}
    (computed : epochSyncCommittees state altair epoch = .ok answer)
    (divides : Networking.Enr.SYNC_COMMITTEE_SUBNET_COUNT ∣ preset.SYNC_COMMITTEE_SIZE.toNat) :
    answer.validatorAggregates.flatten = answer.validators := by
  simp only [epochSyncCommittees, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨committee, _, validators, validatorsOk, rfl⟩ := computed
  have length := mapM_ok_length validatorsOk
  simp only [Vector.length_toList] at length
  -- The slices are those of the bounds at the multiples of the size of a slice.
  have slices := Shuffle.flatMap_slices validators (· * syncSubcommitteeSize preset)
    (Nat.zero_mul _) (fun part => Nat.mul_le_mul_right _ (Nat.le_succ part))
    Networking.Enr.SYNC_COMMITTEE_SUBNET_COUNT
  simp only [Nat.succ_mul, Nat.add_sub_cancel_left] at slices
  have whole : Networking.Enr.SYNC_COMMITTEE_SUBNET_COUNT * syncSubcommitteeSize preset =
      validators.length := by
    rw [length, syncSubcommitteeSize, Nat.mul_div_cancel' divides]
  rw [whole, List.take_length] at slices
  simp only [syncAggregates, ← List.flatMap_def]
  exact slices

/-- The period lookup selects the committee of the current period or the one of the next.

It selects one only before PQ, which has no sync committee. -/
theorem syncCommitteeOf_ok {state : BeaconState preset fork} {altair : .altair ≤ fork}
    {epoch : Epoch} {committee : SyncCommittee preset}
    (committeeOk : syncCommitteeOf state altair epoch = .ok committee) :
    ∃ early : fork < .pq, committee = (state.currentSyncCommittee ⟨altair, early⟩).value ∨
      committee = (state.nextSyncCommittee ⟨altair, early⟩).value := by
  unfold syncCommitteeOf at committeeOk
  split at committeeOk
  · rename_i found
    cases committeeOk
    unfold syncCommitteeOfPeriod at found
    split at found
    · rename_i early
      refine ⟨early, ?_⟩
      dsimp only at found
      split at found
      · exact .inl (Option.some.inj found).symm
      split at found
      · exact .inr (Option.some.inj found).symm
      cases found
    · cases found
  · cases committeeOk

/-- Every error of the period lookup has code 400. -/
theorem syncCommitteeOf_error_code {state : BeaconState preset fork} {altair : .altair ≤ fork}
    {epoch : Epoch} {error : ErrorMessage}
    (failed : syncCommitteeOf state altair epoch = .error error) : error.code = 400 := by
  unfold syncCommitteeOf at failed
  split at failed
  · cases failed
  · cases failed
    rfl

/-- The answer for an epoch has a value when the period lookup selects a committee.

It needs a validator of the registry to hold each key of that committee. -/
theorem epochSyncCommittees_ok_of_keys {state : BeaconState preset fork}
    {altair : .altair ≤ fork} {epoch : Epoch} {committee : SyncCommittee preset}
    (committeeOk : syncCommitteeOf state altair epoch = .ok committee)
    (held : ∀ key ∈ committee.pubkeys.toList,
      ∃ validator ∈ state.validators.data, validator.pubkey = key) :
    ∃ answer, epochSyncCommittees state altair epoch = .ok answer := by
  simp only [epochSyncCommittees, committeeOk, bind, Except.bind, pure, Except.pure]
  split
  · rename_i message failed
    -- A failed lookup has a key that names no validator, against the hypothesis.
    obtain ⟨key, member, bad⟩ := exists_mem_of_mapM_error failed
    -- A committee exists only before PQ, where a key names the first validator that holds it.
    obtain ⟨early, -⟩ := syncCommitteeOf_ok committeeOk
    obtain ⟨index, found⟩ := Option.isSome_iff_exists.mp
      (resolveValidatorId_pubkey_isSome (Nat.not_le.mpr early) (held key member))
    simp only [found, reduceCtorEq] at bad
  · exact ⟨_, rfl⟩

/-- Every error of the sync committees answer has code 400 when validators hold the keys. -/
theorem syncCommitteesResponse_error_code_of_keys {state : BeaconState preset fork}
    -- From Altair, the registry holds each key of both committees; a lookup takes the first holder.
    (held : ∀ altair : .altair ≤ fork ∧ fork < .pq,
      -- A validator of the registry holds each key of the current committee.
      (∀ key ∈ (state.currentSyncCommittee altair).value.pubkeys.toList,
        ∃ validator ∈ state.validators.data, validator.pubkey = key) ∧
      -- A validator of the registry holds each key of the next committee.
      (∀ key ∈ (state.nextSyncCommittee altair).value.pubkeys.toList,
        ∃ validator ∈ state.validators.data, validator.pubkey = key))
    {epoch : Option Epoch} {error : ErrorMessage}
    -- The sync committees endpoint fails, for the requested epoch or that of the state.
    (failed : syncCommitteesResponse state epoch = .error error) : error.code = 400 := by
  unfold syncCommitteesResponse at failed
  split at failed
  · rename_i altair
    rcases bind_eq_error failed with refused | ⟨_, -, failed⟩
    case inr => cases failed
    cases committeeOk : syncCommitteeOf state altair (epoch.getD (getCurrentEpoch state)) with
    | error outside =>
      -- Outside the current and the next period, the lookup refuses with code 400.
      simp only [epochSyncCommittees, committeeOk, bind, Except.bind] at refused
      cases refused
      exact syncCommitteeOf_error_code committeeOk
    | ok committee =>
      -- The selected committee is one of the two, so the answer has a value.
      have keys : ∀ key ∈ committee.pubkeys.toList,
          ∃ validator ∈ state.validators.data, validator.pubkey = key := by
        obtain ⟨early, chosen⟩ := syncCommitteeOf_ok committeeOk
        rcases chosen with rfl | rfl
        · exact (held ⟨altair, early⟩).1
        · exact (held ⟨altair, early⟩).2
      obtain ⟨answer, answerOk⟩ := epochSyncCommittees_ok_of_keys committeeOk keys
      rw [answerOk] at refused
      cases refused
  -- Before Altair the state holds no sync committee, and the answer gets code 400.
  · cases failed
    rfl

/-- A current committee key outside the registry makes a request with no epoch get code 500. -/
theorem syncCommitteesResponse_code_500_of_missing_key {state : BeaconState preset fork}
    -- The state is from Altair to Heze.
    (during : .altair ≤ fork ∧ fork < .pq)
    {key : Cryptography.Bls.BLSPubkey}
    -- The key belongs to the current sync committee.
    (member : key ∈ (state.currentSyncCommittee during).value.pubkeys.toList)
    -- No validator of the registry holds the key.
    (missing : ∀ validator ∈ state.validators.data, validator.pubkey ≠ key) :
    -- A request with no epoch, which reads the current epoch, fails with code 500.
    ∃ error, syncCommitteesResponse state none = .error error ∧ error.code = 500 := by
  have selected : syncCommitteeOf state during.1 (getCurrentEpoch state) =
      .ok (state.currentSyncCommittee during).value := by
    unfold syncCommitteeOf syncCommitteeOfPeriod
    simp only [during.2, ↓reduceDIte, ↓reduceIte]
  have unresolved : resolveValidatorId state (.pubkey key) = none := by
    cases found : resolveValidatorId state (.pubkey key) with
    | none => rfl
    | some _ =>
      obtain ⟨_, validator, read, keyed, -⟩ :=
        (resolveValidatorId_pubkey (Nat.not_le_of_lt during.2)).mp found
      exact absurd keyed (missing validator (Array.mem_of_getElem? read))
  cases answer : epochSyncCommittees state during.1 (getCurrentEpoch state) with
  | ok value =>
    obtain ⟨length, seats⟩ := epochSyncCommittees_validators selected answer
    obtain ⟨seat, inside, equal⟩ := List.getElem_of_mem member
    have seatLt : seat < preset.SYNC_COMMITTEE_SIZE.toNat := by simpa using inside
    have read := seats seat seatLt
    have keyEq : (state.currentSyncCommittee during).value.pubkeys[seat] = key := by
      simpa using equal
    rw [keyEq, unresolved] at read
    have present : seat < value.validators.length := by omega
    rw [List.getElem?_eq_getElem present] at read
    cases read
  | error failure =>
    have code : failure.code = 500 := by
      unfold epochSyncCommittees at answer
      rcases bind_eq_error answer with lookup | ⟨_, lookupOk, rest⟩
      · rw [selected] at lookup; cases lookup
      · rw [selected] at lookupOk; cases lookupOk
        rcases bind_eq_error rest with mapped | ⟨_, _, done⟩
        · obtain ⟨pubkey, _, bad⟩ := exists_mem_of_mapM_error mapped
          cases resolved : resolveValidatorId state (.pubkey pubkey) with
          | some _ => rw [resolved] at bad; cases bad
          | none => rw [resolved] at bad; cases bad; rfl
        · cases done
    refine ⟨failure, ?_, code⟩
    unfold syncCommitteesResponse
    simp only [during.1, ↓reduceDIte]
    exact bind_eq_error_iff.mpr (.inl answer)

/-! ## Payload timeliness committees -/

/-- The window has no position for a slot before the fork, too old, or past the lookahead. -/
private theorem ptcWindowPosition_error_of {config : Config} {state : BeaconState preset fork}
    {slot : Slot}
    -- The last epoch of the lookahead fits in 64 bits.
    (fits : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    -- Either the epoch of the slot is before the Gloas fork epoch.
    (outside : computeEpochAtSlot preset slot < config.GLOAS_FORK_EPOCH ∨
      -- Or it is two or more epochs before the current epoch.
      (computeEpochAtSlot preset slot).toNat + 1 < (getCurrentEpoch state).toNat ∨
      -- Or it is past the last epoch of the lookahead.
      (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat <
        (computeEpochAtSlot preset slot).toNat) :
    -- The window has no position for the slot.
    ∃ error, ptcWindowPosition config state slot = .error error := by
  by_cases forkLe : config.GLOAS_FORK_EPOCH ≤ computeEpochAtSlot preset slot
  case neg =>
    simp only [ptcWindowPosition, forkLe]
    exact ⟨_, rfl⟩
  rcases outside with before | old | late
  · exact absurd forkLe (UInt64.not_le.mpr before)
  · -- An epoch two or more before that of the state.
    have lt : computeEpochAtSlot preset slot < getCurrentEpoch state :=
      UInt64.lt_iff_toNat_lt.mpr (by omega)
    have ne : computeEpochAtSlot preset slot + 1 ≠ getCurrentEpoch state := by
      intro same
      have sameNat := congrArg UInt64.toNat same
      rw [Uint64.toNat_add_of_lt (by simp; omega)] at sameNat
      simp at sameNat
      omega
    simp only [ptcWindowPosition, committeeWindowPosition, forkLe, lt, ne]
    exact ⟨_, rfl⟩
  · -- An epoch past the lookahead.
    have notLt : ¬computeEpochAtSlot preset slot < getCurrentEpoch state :=
      fun lt => by have := UInt64.lt_iff_toNat_lt.mp lt; omega
    have notLe :
        ¬computeEpochAtSlot preset slot ≤ getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD :=
      fun le => by
        have := UInt64.le_iff_toNat_le.mp le
        rw [Uint64.toNat_add_of_lt fits] at this
        omega
    simp only [ptcWindowPosition, committeeWindowPosition, forkLe, notLt, liftArith,
      Uint64.addChecked_of_lt fits, Except.mapError, bind, Except.bind, notLe, ite_true, ite_false]
    exact ⟨_, rfl⟩

/-- From Gloas, an answer is the committee that the window of the state holds for the slot. -/
theorem statePtc_ok_iff {config : Config} {state : BeaconState preset fork}
    (gloas : .glamsterdam ≤ fork) {slot : Option Slot} {answer : PtcResponse preset fork} :
    statePtc config state slot = .ok answer ↔
      answer.slot = slot.getD state.slot ∧
      getPtc config state gloas answer.slot = .ok answer.validators := by
  simp only [statePtc, gloas, dite_true]
  constructor
  · intro answered
    split at answered
    · rename_i validators committeeOk
      cases answered
      exact ⟨rfl, committeeOk⟩
    · cases answered
  · rintro ⟨slotEq, committeeOk⟩
    rw [← slotEq, committeeOk]
    rfl

/-- The PTC answer is an error exactly when one of four conditions holds. -/
theorem statePtc_error_iff {config : Config} {state : BeaconState preset fork} {slot : Option Slot}
    -- An epoch must have at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The last epoch of the lookahead must fit in 64 bits.
    (fits : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    -- The length of the window must fit in 64 bits.
    (windowFits :
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64) :
    -- The PTC answer is an error exactly when one of the conditions below holds.
    (∃ error, statePtc config state slot = .error error) ↔
      -- The state is before Gloas, or the epoch of the slot is before the Gloas fork epoch.
      ¬.glamsterdam ≤ fork ∨
      computeEpochAtSlot preset (slot.getD state.slot) < config.GLOAS_FORK_EPOCH ∨
      -- Or the epoch of the slot is before the current epoch minus one, or past the lookahead.
      (computeEpochAtSlot preset (slot.getD state.slot)).toNat + 1 <
        (getCurrentEpoch state).toNat ∨
      (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat <
        (computeEpochAtSlot preset (slot.getD state.slot)).toNat := by
  by_cases gloas : .glamsterdam ≤ fork
  case neg =>
    simp only [statePtc, gloas, dite_false, not_false_eq_true, true_or, iff_true]
    exact ⟨_, rfl⟩
  simp only [statePtc, gloas, dite_true, not_true_eq_false, false_or]
  generalize slot.getD state.slot = slot
  constructor
  · rintro ⟨error, failed⟩
    split at failed
    · cases failed
    rename_i fault committeeFailed
    -- Inside the window, the position has an entry, so the committee has a value.
    refine Classical.byContradiction fun inside => ?_
    simp only [not_or, UInt64.not_lt, Nat.not_lt] at inside
    obtain ⟨forkLe, recent, lookahead⟩ := inside
    obtain ⟨_, committeeOk⟩ := getPtc_exists gloas positive fits windowFits forkLe recent lookahead
    rw [committeeOk] at committeeFailed
    cases committeeFailed
  · intro outside
    obtain ⟨fault, positionFailed⟩ := ptcWindowPosition_error_of fits outside
    have committeeFailed : getPtc config state gloas slot = .error fault := by
      simp only [getPtc, positionFailed, bind, Except.bind]
    rw [committeeFailed]
    exact ⟨_, rfl⟩

/-- Every error of the PTC answer has code 400. -/
theorem statePtc_error_code {config : Config} {state : BeaconState preset fork}
    {slot : Option Slot} {error : ErrorMessage}
    (failed : statePtc config state slot = .error error) : error.code = 400 := by
  unfold statePtc at failed
  split at failed
  · simp only at failed
    split at failed
    · cases failed
    · cases failed
      rfl
  · cases failed
    rfl

/-! ## The PTC response -/

-- The two field names differ, and the vector of members is lawful once the PTC is not empty.
instance [NeZero (ptcSize preset fork).toNat] :
    Serialization.Ssz.LawfulSszType (PtcResponse preset fork) :=
  .container ⟨rfl, by simp, by decide⟩ (fun _ => rfl) (fun _ => rfl)

/-- The PTC response in JSON refuses exactly when the answer does, with the same error.

It needs a committee that is not empty at the fork of the state. -/
theorem ptcResponse_eq_error_iff [NeZero (ptcSize preset fork).toNat] {config : Config}
    {state : BeaconState preset fork} {slot : Option Slot} {error : ErrorMessage} :
    ptcResponse config state slot = .error error ↔ statePtc config state slot = .error error := by
  unfold ptcResponse
  exact apiJsonOr500_bind_eq_error_iff fun answer _ => toApiJson_total answer

/-- Every error of the PTC response in JSON has code 400.

It needs a committee that is not empty at the fork of the state. -/
theorem ptcResponse_error_code [NeZero (ptcSize preset fork).toNat] {config : Config}
    {state : BeaconState preset fork} {slot : Option Slot} {error : ErrorMessage}
    (failed : ptcResponse config state slot = .error error) : error.code = 400 :=
  statePtc_error_code (ptcResponse_eq_error_iff.mp failed)

/-- The PTC answer in SSZ refuses exactly when the answer does, with the same error.

It needs a committee that is not empty at the fork, and an answer below `2^32` bytes. -/
theorem ptcSsz_eq_error_iff [NeZero (ptcSize preset fork).toNat]
    -- The answer has 8 bytes for the slot and 8 bytes for each member.
    (small : 8 + (ptcSize preset fork).toNat * 8 < 2 ^ 32) {config : Config}
    {state : BeaconState preset fork} {slot : Option Slot} {error : ErrorMessage} :
    ptcSsz config state slot = .error error ↔ statePtc config state slot = .error error := by
  unfold ptcSsz
  -- Every part of the answer has a fixed size, so its largest encoding is its only one.
  exact apiSszOr500_bind_eq_error_iff fun answer _ =>
    Serialization.Ssz.SszType.serialize_exists_ok_of_maxSize answer rfl small

/-- Every error of the PTC answer in SSZ has code 400.

It needs a committee that is not empty at the fork, and an answer below `2^32` bytes. -/
theorem ptcSsz_error_code [NeZero (ptcSize preset fork).toNat]
    (small : 8 + (ptcSize preset fork).toNat * 8 < 2 ^ 32) {config : Config}
    {state : BeaconState preset fork} {slot : Option Slot} {error : ErrorMessage}
    (failed : ptcSsz config state slot = .error error) : error.code = 400 :=
  statePtc_error_code ((ptcSsz_eq_error_iff small).mp failed)

end EthLib.Consensus.BeaconApi
