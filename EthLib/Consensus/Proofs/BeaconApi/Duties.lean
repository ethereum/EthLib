module

public import EthLib.Consensus.BeaconApi.Duties
public import EthLib.Consensus.Proofs.HonestValidator
public import EthLib.Consensus.Proofs.Transition.StateTransition
public import EthLib.Consensus.Proofs.Transition.Totality.ProposerLookahead
import EthLib.Consensus.Proofs.BeaconApi.Registries

/-!
# Proofs: the duty answers of the Beacon API

This file proves what the attester, proposer, sync and PTC duty answers return.

It also proves the code of each refusal.
-/

@[expose] public section

namespace EthLib.Consensus.BeaconApi

open Base Cryptography.Bls

variable {preset : Preset} {fork : Fork} {config : Config}

/-- The validator ID reader recovers the registry key from its duty text at each fork. -/
theorem parseValidatorId_dutyPubkey (fork : Fork) (validator : Validator) :
    parseValidatorId fork (dutyPubkey fork validator).text =
      .ok (if .pq ≤ fork then .xmssPubkey validator.xmssPubkey else .pubkey validator.pubkey) := by
  unfold dutyPubkey
  split
  · rename_i pq
    exact parseValidatorId_xmssPubkey pq _
  · exact parseValidatorId_pubkey _

/-- The text of a duty key names the first validator in the registry with that key. -/
theorem resolveValidatorId_dutyPubkey {state : BeaconState preset fork} {index : ValidatorIndex}
    {validator : Validator} :
    ((parseValidatorId fork (dutyPubkey fork validator).text).toOption.bind
        (resolveValidatorId state) = some index) ↔
      ∃ position holder, state.validators.data[position]? = some holder ∧
        dutyPubkey fork holder = dutyPubkey fork validator ∧
        (∀ j < position, ∀ other, state.validators.data[j]? = some other →
          dutyPubkey fork other ≠ dutyPubkey fork validator) ∧
        index = UInt64.ofNat position := by
  by_cases pq : .pq ≤ fork
  · simp only [dutyPubkey, pq, ↓reduceIte, ne_eq, DutyPubkey.xmss.injEq]
    exact resolveValidatorId_parse_xmssPubkey pq
  · rw [parseValidatorId_dutyPubkey]
    simp only [dutyPubkey, pq, ↓reduceIte, ne_eq, DutyPubkey.bls.injEq]
    exact resolveValidatorId_pubkey pq

/-- Looking up a duty key returns its validator index when no earlier validator holds the key. -/
theorem resolveValidatorId_dutyPubkey_of_first {state : BeaconState preset fork}
    {index : ValidatorIndex} {validator : Validator}
    (read : getValidator state index = .ok validator)
    (first : ∀ j < index.toNat, ∀ other, state.validators.data[j]? = some other →
      dutyPubkey fork other ≠ dutyPubkey fork validator) :
    (parseValidatorId fork (dutyPubkey fork validator).text).toOption.bind
      (resolveValidatorId state) = some index :=
  resolveValidatorId_dutyPubkey.mpr
    ⟨index.toNat, validator, getValidator_eq_ok_iff.mp read, rfl, first, by simp⟩

/-- An attester duty comes from the committee assignment of its validator. -/
private theorem attesterDuty_some {state : BeaconState preset fork} {epoch : Epoch}
    {index : ValidatorIndex} {duty : AttesterDuty}
    (computed : attesterDuty config state epoch index = .ok (some duty)) :
    ∃ committee, getCommitteeAssignment config state epoch index =
        .ok (some { committee, committeeIndex := duty.committeeIndex, slot := duty.slot }) ∧
      -- The duty names the validator.
      duty.validatorIndex = index ∧
      -- The duty has the length of the committee.
      duty.committeeLength = committee.size.toUInt64 ∧
      -- The position of the duty is the first place of the validator in the committee.
      duty.validatorCommitteeIndex = (committee.idxOf index).toUInt64 ∧
      -- The duty has the count of committees of a slot in the epoch.
      duty.committeesAtSlot = getCommitteeCountPerSlot config state epoch ∧
      ∃ validator, getValidator state duty.validatorIndex = .ok validator ∧
        duty.pubkey = dutyPubkey fork validator := by
  unfold attesterDuty at computed
  obtain ⟨validator, read, computed⟩ := bind_ok_iff.mp computed
  unfold requestedValidator at read
  rw [mapError_ok_iff] at read
  obtain ⟨assignment, assigned, computed⟩ := bind_ok_iff.mp computed
  rw [mapError_ok_iff] at assigned
  match assignment, computed with
  | some { committee, committeeIndex, slot }, computed =>
    simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at computed
    subst computed
    exact ⟨committee, assigned, rfl, rfl, rfl, rfl, validator, read, rfl⟩

/-- Attester duties pass the epoch check and keep the duties of the requested validators. -/
private theorem attesterDuties_ok {state : BeaconState preset fork} {epoch : Epoch}
    {indices : List ValidatorIndex} {duties : List AttesterDuty}
    (computed : attesterDuties config state epoch indices = .ok duties) :
    checkDutyEpoch state epoch = .ok () ∧ ∃ found,
      indices.mapM (attesterDuty config state epoch) = .ok found ∧ duties = found.filterMap id := by
  unfold attesterDuties at computed
  by_cases empty : indices.isEmpty
  · simp [empty, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at computed
  · simp only [empty, Bool.false_eq_true, ↓reduceIte] at computed
    obtain ⟨_, checked, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨found, mapped, computed⟩ := bind_ok_iff.mp computed
    simp only [pure, Except.pure, Except.ok.injEq] at computed
    exact ⟨checked, found, mapped, computed.symm⟩

/-- Each attester duty comes from a requested validator. -/
private theorem attesterDuties_mem {state : BeaconState preset fork} {epoch : Epoch}
    {indices : List ValidatorIndex} {duties : List AttesterDuty}
    (computed : attesterDuties config state epoch indices = .ok duties) {duty : AttesterDuty}
    (mem : duty ∈ duties) :
    ∃ index ∈ indices, attesterDuty config state epoch index = .ok (some duty) := by
  obtain ⟨-, found, mapped, rfl⟩ := attesterDuties_ok computed
  obtain ⟨_, member, rfl⟩ := List.mem_filterMap.mp mem
  exact mapM_ok_mem mapped _ member

/-- Each attester duty gives the registry key of the validator at its index. -/
theorem attesterDuties_pubkey {state : BeaconState preset fork} {epoch : Epoch}
    {indices : List ValidatorIndex} {duties : List AttesterDuty}
    (computed : attesterDuties config state epoch indices = .ok duties) {duty : AttesterDuty}
    (mem : duty ∈ duties) :
    ∃ validator, getValidator state duty.validatorIndex = .ok validator ∧
      duty.pubkey = dutyPubkey fork validator := by
  obtain ⟨_, -, made⟩ := attesterDuties_mem computed mem
  obtain ⟨_, -, -, -, -, -, key⟩ := attesterDuty_some made
  exact key

/-- Each attester duty names a committee of its slot that holds the validator. -/
theorem attesterDuties_committee {state : BeaconState preset fork} {epoch : Epoch}
    {indices : List ValidatorIndex} {duties : List AttesterDuty}
    -- The attester duties of the requested validators in the epoch.
    (computed : attesterDuties config state epoch indices = .ok duties) {duty : AttesterDuty}
    -- The duty is one of them.
    (mem : duty ∈ duties) :
    -- The committee at the slot and the index of the duty, and a position in it.
    ∃ (committee : Array ValidatorIndex) (position : Nat),
      getBeaconCommittee config state duty.slot duty.committeeIndex = .ok committee ∧
      -- The committee has the length of the duty.
      duty.committeeLength = committee.size.toUInt64 ∧
      -- The duty gives that position.
      duty.validatorCommitteeIndex = position.toUInt64 ∧
      -- The validator of the duty sits at that position.
      committee[position]? = some duty.validatorIndex := by
  obtain ⟨index, -, made⟩ := attesterDuties_mem computed mem
  obtain ⟨committee, assigned, named, length, position, -⟩ := attesterDuty_some made
  obtain ⟨-, -, read, member⟩ := getCommitteeAssignment_sound assigned
  refine ⟨committee, committee.idxOf index, read, length, position, ?_⟩
  rw [named]
  rcases committee with ⟨members⟩
  simp only [List.idxOf_toArray, List.getElem?_toArray]
  exact List.getElem?_idxOf (List.mem_toArray.mp member)

/-- A requested validator in a committee of the epoch has exactly one duty. -/
theorem attesterDuties_complete {state : BeaconState preset fork} {epoch : Epoch}
    {indices : List ValidatorIndex} {duties : List AttesterDuty}
    -- The attester duties of the requested validators in the epoch.
    (computed : attesterDuties config state epoch indices = .ok duties)
    -- The request does not repeat an index.
    (distinct : indices.Nodup)
    -- The validator `index` is requested.
    {index : ValidatorIndex} (requested : index ∈ indices) {committee : Array ValidatorIndex}
    {committeeIndex : CommitteeIndex} {slot : Slot}
    -- The validator sits in a committee of the epoch.
    (assigned :
      getCommitteeAssignment config state epoch index =
        .ok (some { committee, committeeIndex, slot })) :
    -- Exactly one duty names the validator.
    (duties.filter (·.validatorIndex = index)).length = 1 := by
  obtain ⟨-, found, mapped, rfl⟩ := attesterDuties_ok computed
  clear computed
  induction indices generalizing found with
  | nil => simp at requested
  | cons first rest ih =>
    obtain ⟨head, tail, headOk, tailOk, rfl⟩ := mapM_cons_ok.mp mapped
    obtain ⟨absent, distinct⟩ := List.nodup_cons.mp distinct
    by_cases same : first = index
    · subst same
      -- The requested validator has a duty, and no later index names it.
      obtain ⟨validator, validatorOk, headOk⟩ := bind_ok_iff.mp headOk
      rw [assigned] at headOk
      simp only [Except.mapError, bind, Except.bind, pure, Except.pure,
        Except.ok.injEq] at headOk
      subst headOk
      have none : (tail.filterMap id).filter (·.validatorIndex = first) = [] := by
        refine List.filter_eq_nil_iff.mpr fun duty member named => ?_
        obtain ⟨_, member, rfl⟩ := List.mem_filterMap.mp member
        obtain ⟨other, otherMem, made⟩ := mapM_ok_mem tailOk _ member
        obtain ⟨_, -, otherNamed, -⟩ := attesterDuty_some made
        have named := of_decide_eq_true named
        exact absent (by rw [← named, otherNamed]; exact otherMem)
      rw [List.filterMap_cons_some (f := id) rfl, List.filter_cons_of_pos (by simp), none]
      rfl
    · have later : index ∈ rest := (List.mem_cons.mp requested).resolve_left (Ne.symm same)
      rw [← ih distinct later tail tailOk]
      cases head with
      | none => simp
      | some duty =>
        obtain ⟨_, -, named, -⟩ := attesterDuty_some headOk
        simp [named, same]

/-- The committee row at one slot and index, cut from a given shuffle. -/
private def committeeRow (perSlot : UInt64) (active : Array ValidatorIndex)
    (shuffled : Array UInt64) (position : Slot × CommitteeIndex) :
    Except AccessorError Committee := do
  let validators ← beaconCommitteeOf preset position.1 position.2 perSlot active shuffled
  return { index := position.2, slot := position.1, validators }

/-- The search over positions answers with the first committee row that holds the validator. -/
private theorem findCommitteeOf_eq_find?
    -- The committees per slot, active validators, shuffled indices and queried validator.
    (perSlot : UInt64) (active : Array ValidatorIndex) (shuffled : Array UInt64)
    (index : ValidatorIndex)
    -- The slot-index positions and the committee rows built from them.
    (positions : List (Slot × CommitteeIndex)) (rows : List Committee)
    -- Building the committee row at each position succeeds with `rows`.
    (rowsOk : positions.mapM (committeeRow (preset := preset) perSlot active shuffled) = .ok rows) :
    -- The search finds the first row in `rows` that holds the validator, if any.
    findCommitteeOf preset index perSlot active shuffled positions =
      .ok ((rows.find? (fun row => index ∈ row.validators)).map
        (fun row => ({
          committee := row.validators
          committeeIndex := row.index
          slot := row.slot
        } : CommitteeAssignment))) := by
  induction positions generalizing rows with
  | nil =>
    change Except.ok [] = .ok rows at rowsOk
    cases rowsOk
    rfl
  | cons first rest ih =>
    obtain ⟨slot, committeeIndex⟩ := first
    obtain ⟨row, tail, rowOk, tailOk, rfl⟩ := mapM_cons_ok.mp rowsOk
    obtain ⟨members, read, eq⟩ := bind_ok_iff.mp rowOk
    cases eq
    simp only [findCommitteeOf, read, Except.mapError, bind, Except.bind, List.find?_cons]
    by_cases member : index ∈ members <;> simp [member, ih _ tailOk, pure, Except.pure]

/-- A validator's committee assignment matches the first unfiltered committee row that holds it. -/
private theorem getCommitteeAssignment_of_epochCommittees {state : BeaconState preset fork}
    {epoch : Epoch} {rows : List Committee}
    -- The next epoch after the current epoch fits in 64 bits.
    (fits : (getCurrentEpoch state).toNat + 1 < 2 ^ 64)
    -- The requested epoch is at most the next epoch.
    (within : epoch.toNat ≤ (getCurrentEpoch state).toNat + 1)
    -- The unfiltered committee answer succeeds with `rows`.
    (rowsOk : epochCommittees config state epoch none none = .ok rows)
    -- The validator whose committee assignment is queried.
    (index : ValidatorIndex) :
    -- Its assignment is the first row in `rows` that holds it, if any.
    getCommitteeAssignment config state epoch index =
      .ok ((rows.find? (fun row => index ∈ row.validators)).map
        (fun row => ({
          committee := row.validators
          committeeIndex := row.index
          slot := row.slot
        } : CommitteeAssignment))) := by
  have nextOk :=
    Uint64.addChecked_of_lt (a := getCurrentEpoch state) (b := 1) (by simpa using fits)
  have withinLe : epoch ≤ getCurrentEpoch state + 1 := by
    rw [UInt64.le_iff_toNat_le, Uint64.toNat_add_of_lt (by simpa using fits), UInt64.toNat_one]
    exact within
  unfold epochCommittees at rowsOk
  obtain ⟨slots, slotsOk, rowsOk⟩ := bind_ok_iff.mp rowsOk
  obtain ⟨⟨active, shuffled⟩, shuffleOk, rowsOk⟩ := bind_ok_iff.mp rowsOk
  let positions := slots.flatMap (fun slot => (List.range
    (getCommitteeCountPerSlot config state epoch).toNat).map (fun committeeIndex =>
      (slot, committeeIndex.toUInt64)))
  have slotsOk := mapError_ok_iff.mp slotsOk
  have positionsOk : committeePositions config state epoch = .ok positions := by
    simp [committeePositions, positions, slotsOk, bind, Except.bind, Except.mapError,
      pure, Except.pure]
  have mapped : positions.mapM
      (committeeRow (preset := preset) (getCommitteeCountPerSlot config state epoch) active
        shuffled) = .ok rows := by
    unfold committeeRow
    simpa [positions, Option.all_none, List.filter_true, List.map_map,
      Function.comp_def, bind, Except.bind, pure, Except.pure, Functor.map, Except.map] using rowsOk
  unfold getCommitteeAssignment
  simp only [nextOk, Except.mapError, bind, Except.bind, withinLe, ↓reduceIte, positionsOk]
  cases h : positions with
  | nil =>
    rw [h] at mapped
    change Except.ok [] = .ok rows at mapped
    cases mapped
    rfl
  | cons head tail =>
    simpa [h, shuffleOk, Except.mapError, bind, Except.bind] using
      findCommitteeOf_eq_find? _ _ _ index positions rows mapped

/-- A validator with a committee assignment has one attester duty per time it is requested. -/
private theorem attesterDuties_count_of_assigned {state : BeaconState preset fork}
    {epoch : Epoch} {index : ValidatorIndex} {assignment : CommitteeAssignment}
    -- The validator `index` has a committee assignment in the epoch.
    (assigned : getCommitteeAssignment config state epoch index = .ok (some assignment))
    {indices : List ValidatorIndex} {found : List (Option AttesterDuty)}
    -- The duty of each requested validator, or none, succeeds with `found`.
    (mapped : indices.mapM (attesterDuty config state epoch) = .ok found) :
    -- The duties that name the validator are as many as its copies in the request.
    ((found.filterMap id).filter (·.validatorIndex = index)).length = indices.count index := by
  induction indices generalizing found with
  | nil =>
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at mapped
    simp [← mapped]
  | cons first rest ih =>
    obtain ⟨head, tail, headOk, tailOk, rfl⟩ := mapM_cons_ok.mp mapped
    by_cases same : first = index
    · subst same
      -- Each copy of the validator in the request gives it one duty.
      obtain ⟨validator, -, headOk⟩ := bind_ok_iff.mp headOk
      rw [assigned] at headOk
      simp only [Except.mapError, bind, Except.bind, pure, Except.pure,
        Except.ok.injEq] at headOk
      subst headOk
      rw [List.filterMap_cons_some (f := id) rfl, List.filter_cons_of_pos (by simp),
        List.length_cons, ih tailOk, List.count_cons_self]
    · cases head with
      | none => simpa [List.count_cons, same] using ih tailOk
      | some duty =>
        obtain ⟨_, -, named, -⟩ := attesterDuty_some headOk
        simpa [named, same, List.count_cons] using ih tailOk

/-- A validator of the unfiltered committees has one attester duty per request, others none. -/
theorem attesterDuties_count_of_epochCommittees {state : BeaconState preset fork}
    {epoch : Epoch} {indices : List ValidatorIndex} {rows : List Committee}
    {duties : List AttesterDuty}
    -- The unfiltered committee answer succeeds with `rows`.
    (committeesOk : epochCommittees config state epoch none none = .ok rows)
    -- The attester duties answer succeeds with `duties`.
    (dutiesOk : attesterDuties config state epoch indices = .ok duties)
    -- Any validator index.
    (index : ValidatorIndex) :
    -- One duty names it per request of it when it sits in a row of `rows`, and none otherwise.
    (duties.filter (·.validatorIndex = index)).length =
      if ∃ row ∈ rows, index ∈ row.validators then indices.count index else 0 := by
  obtain ⟨checked, found, mapped, listed⟩ := attesterDuties_ok dutiesOk
  by_cases requested : index ∈ indices
  · -- The duty of a requested validator succeeds, so the next epoch fits in 64 bits.
    obtain ⟨answer, -, made⟩ := exists_mem_of_mapM_ok mapped requested
    have fits : (getCurrentEpoch state).toNat + 1 < 2 ^ 64 := by
      unfold attesterDuty at made
      obtain ⟨_, -, made⟩ := bind_ok_iff.mp made
      obtain ⟨_, assigned, -⟩ := bind_ok_iff.mp made
      unfold getCommitteeAssignment at assigned
      obtain ⟨_, nextOk, -⟩ := bind_ok_iff.mp (mapError_ok_iff.mp assigned)
      simpa using (Uint64.addChecked_ok_iff.mp (mapError_ok_iff.mp nextOk)).1
    have within : epoch.toNat ≤ (getCurrentEpoch state).toNat + 1 := by
      by_contra far
      simp [checkDutyEpoch, far, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at checked
    have assigned := getCommitteeAssignment_of_epochCommittees fits within committeesOk index
    have memIff : (rows.find? (fun row => index ∈ row.validators)).isSome ↔
        ∃ row ∈ rows, index ∈ row.validators := by
      simp [List.find?_isSome]
    by_cases seated : ∃ row ∈ rows, index ∈ row.validators
    · rw [ite_eq_left seated]
      obtain ⟨row, foundRow⟩ := Option.isSome_iff_exists.mp (memIff.mpr seated)
      rw [foundRow] at assigned
      rw [listed]
      exact attesterDuties_count_of_assigned assigned mapped
    · rw [ite_eq_right seated]
      have noneFound : rows.find? (fun row => index ∈ row.validators) = none :=
        Option.eq_none_iff_forall_ne_some.mpr fun row eq => seated (memIff.mp (by simp [eq]))
      rw [noneFound] at assigned
      have empty : duties.filter (·.validatorIndex = index) = [] := by
        refine List.filter_eq_nil_iff.mpr fun duty mem named => ?_
        obtain ⟨other, -, otherMade⟩ := attesterDuties_mem dutiesOk mem
        obtain ⟨_, otherAssigned, otherNamed, -⟩ := attesterDuty_some otherMade
        have same : other = index := by rw [← otherNamed]; exact of_decide_eq_true named
        subst same
        rw [assigned] at otherAssigned
        cases otherAssigned
      simp [empty]
  · have unrequested : indices.count index = 0 := List.count_eq_zero_of_not_mem requested
    rw [unrequested, ite_self]
    have empty : duties.filter (·.validatorIndex = index) = [] := by
      refine List.filter_eq_nil_iff.mpr fun duty mem named => ?_
      obtain ⟨other, otherMem, otherMade⟩ := attesterDuties_mem dutiesOk mem
      obtain ⟨_, -, otherNamed, -⟩ := attesterDuty_some otherMade
      have same : other = index := by rw [← otherNamed]; exact of_decide_eq_true named
      exact requested (same ▸ otherMem)
    simp [empty]

/-- The epoch check refuses an epoch after the next one. -/
private theorem checkDutyEpoch_far {state : BeaconState preset fork} {epoch : Epoch}
    (far : (getCurrentEpoch state).toNat + 1 < epoch.toNat) :
    checkDutyEpoch state epoch = .error (invalidEpoch epoch) := by
  simp [checkDutyEpoch, Nat.not_le.mpr far, throw, throwThe, MonadExceptOf.throw, bind,
    Except.bind]

/-- The epoch check refuses an epoch too old for the mixes of the state to hold its seed. -/
private theorem checkDutyEpoch_seed_gone {state : BeaconState preset fork} {epoch : Epoch}
    (gone : epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat ≤
      (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1) :
    checkDutyEpoch state epoch = .error (invalidEpoch epoch) := by
  by_cases far : (getCurrentEpoch state).toNat + 1 < epoch.toNat
  · exact checkDutyEpoch_far far
  · simp [checkDutyEpoch, Nat.not_lt.mp far, Nat.not_lt.mpr gone, throw, throwThe,
      MonadExceptOf.throw]

/-- The epoch check passes an epoch at most the next one, whose seed the mixes still hold. -/
private theorem checkDutyEpoch_ok {state : BeaconState preset fork} {epoch : Epoch}
    (near : epoch.toNat ≤ (getCurrentEpoch state).toNat + 1)
    (seeded : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) :
    checkDutyEpoch state epoch = .ok () := by
  simp [checkDutyEpoch, near, seeded, pure, Except.pure]

/-- The epoch check passes, or gives the error of an invalid epoch. -/
private theorem checkDutyEpoch_cases (state : BeaconState preset fork) (epoch : Epoch) :
    checkDutyEpoch state epoch = .ok () ∨
      checkDutyEpoch state epoch = .error (invalidEpoch epoch) := by
  by_cases far : (getCurrentEpoch state).toNat + 1 < epoch.toNat
  · exact .inr (checkDutyEpoch_far far)
  by_cases gone : epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat ≤
      (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1
  · exact .inr (checkDutyEpoch_seed_gone gone)
  · exact .inl (checkDutyEpoch_ok (Nat.not_lt.mp far) (Nat.lt_of_not_le gone))

/-- A request for an epoch after the next one gets the error of an invalid epoch, code 400. -/
theorem attesterDuties_epoch_bound {state : BeaconState preset fork} {epoch : Epoch}
    {index : ValidatorIndex} {rest : List ValidatorIndex}
    (far : (getCurrentEpoch state).toNat + 1 < epoch.toNat) :
    attesterDuties config state epoch (index :: rest) = .error (invalidEpoch epoch) := by
  simp [attesterDuties, checkDutyEpoch_far far, bind, Except.bind]

/-- An attester request with no index gets the error of an empty request, code 400. -/
theorem attesterDuties_nil {state : BeaconState preset fork} {epoch : Epoch} :
    attesterDuties config state epoch [] = .error emptyIndicesError := by
  simp [attesterDuties, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-- An attester epoch whose seed is gone gets the error of an invalid epoch, code 400.

It needs at least one index, and an epoch too old for the mixes of the state to hold its seed. -/
theorem attesterDuties_seed_gone {state : BeaconState preset fork} {epoch : Epoch}
    {index : ValidatorIndex} {rest : List ValidatorIndex}
    (gone : epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat ≤
      (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1) :
    attesterDuties config state epoch (index :: rest) = .error (invalidEpoch epoch) := by
  simp [attesterDuties, checkDutyEpoch_seed_gone gone, bind, Except.bind]

/-- From Gloas, a PTC request for an epoch after the next one gets the error of an invalid epoch.
-/
theorem ptcDuties_epoch_bound {config : Config} {state : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {epoch : Epoch} {index : ValidatorIndex}
    {rest : List ValidatorIndex} (far : (getCurrentEpoch state).toNat + 1 < epoch.toNat) :
    ptcDuties config state gloas epoch (index :: rest) = .error (invalidEpoch epoch) := by
  simp [ptcDuties, checkDutyEpoch_far far, bind, Except.bind]

/-- From Gloas, the PTC duties of a request, against the current epoch of the state. -/
theorem ptcDuties_eq {config : Config} {state : BeaconState preset fork}
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork} {epoch : Epoch} {indices : List ValidatorIndex} :
    -- The PTC duties of the request are the answer below.
    ptcDuties config state gloas epoch indices =
      -- An empty request gets the error of an empty request, code 400.
      if indices = [] then .error emptyIndicesError
      -- The epoch must not be before the previous epoch.
      else if (getCurrentEpoch state).toNat ≤ epoch.toNat + 1 ∧
          -- It must be at most the next epoch.
          epoch.toNat ≤ (getCurrentEpoch state).toNat + 1 ∧
          -- It must not be before the Gloas fork epoch.
          config.GLOAS_FORK_EPOCH.toNat ≤ epoch.toNat ∧
          -- The mixes of the state must also still hold the seed of the epoch.
          (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
            epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat then
        -- The requested indices must be distinct.
        if indices.Nodup then
          -- It lists the PTC duties of the requested validators in order; a failing index ends it.
          (·.filterMap id) <$> indices.mapM (ptcDuty config state gloas epoch)
        -- For an epoch in that range, a repeated index gets code 400 too.
        else .error { code := 400, message := "Repeated validator index" }
      -- Any other epoch gets the error of an invalid epoch, code 400.
      else .error (invalidEpoch epoch) := by
  -- Near the current epoch, the mixes keep the seed if they outlast the lookahead by over 2 epochs.
  unfold ptcDuties checkDutyEpoch
  by_cases empty : indices = []
  · simp [empty, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  have notEmpty : indices.isEmpty = false := List.isEmpty_eq_false_iff.mpr empty
  simp only [empty, notEmpty, Bool.false_eq_true, ↓reduceIte, UInt64.lt_iff_toNat_lt]
  by_cases ahead : epoch.toNat ≤ (getCurrentEpoch state).toNat + 1 <;>
  by_cases seeded : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat <;>
  by_cases behind : epoch.toNat + 1 < (getCurrentEpoch state).toNat <;>
  by_cases early : epoch.toNat < config.GLOAS_FORK_EPOCH.toNat <;>
  by_cases distinct : indices.Nodup <;>
  simp [ahead, seeded, behind, early, distinct, throw, throwThe, MonadExceptOf.throw, bind,
    Except.bind, pure, Except.pure, Functor.map, Except.map]

/-- Each PTC duty gives the registry key of the validator at its index. -/
theorem ptcDuties_pubkey {state : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {epoch : Epoch} {indices : List ValidatorIndex} {duties : List PtcDuty}
    (computed : ptcDuties config state gloas epoch indices = .ok duties) {duty : PtcDuty}
    (mem : duty ∈ duties) :
    ∃ validator, getValidator state duty.validatorIndex = .ok validator ∧
      duty.pubkey = dutyPubkey fork validator := by
  rw [ptcDuties_eq] at computed
  split at computed
  · cases computed
  split at computed
  · split at computed
    · obtain ⟨_, mapped, rfl⟩ := map_ok_iff.mp computed
      obtain ⟨_, member, rfl⟩ := List.mem_filterMap.mp mem
      obtain ⟨_, -, made⟩ := mapM_ok_mem mapped _ member
      unfold ptcDuty at made
      obtain ⟨validator, read, made⟩ := bind_ok_iff.mp made
      unfold requestedValidator at read
      rw [mapError_ok_iff] at read
      obtain ⟨assignment, -, made⟩ := bind_ok_iff.mp made
      match assignment, made with
      | some slot, made =>
        simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at made
        subst made
        exact ⟨validator, read, rfl⟩
    · cases computed
  · cases computed

/-- Each attester duty is in the requested epoch, at a committee index below the count it gives.

That count is the number of committees per slot of the epoch. -/
theorem attesterDuties_epoch {state : BeaconState preset fork} {epoch : Epoch}
    {indices : List ValidatorIndex} {duties : List AttesterDuty}
    (computed : attesterDuties config state epoch indices = .ok duties) {duty : AttesterDuty}
    (mem : duty ∈ duties) :
    computeEpochAtSlot preset duty.slot = epoch ∧
      duty.committeesAtSlot = getCommitteeCountPerSlot config state epoch ∧
      duty.committeeIndex < duty.committeesAtSlot := by
  obtain ⟨index, -, made⟩ := attesterDuties_mem computed mem
  obtain ⟨committee, assigned, -, -, -, count, -⟩ := attesterDuty_some made
  obtain ⟨slotEpoch, below, -, -⟩ := getCommitteeAssignment_sound assigned
  exact ⟨slotEpoch, count, count ▸ below⟩

/-- Each proposer duty names the proposer at its offset, at that offset from the first slot. -/
private theorem proposerDuties_mem {state : BeaconState preset fork} {epoch : Epoch}
    -- The proposer duties of the epoch.
    {duties : List ProposerDuty} (computed : proposerDuties state epoch = .ok duties)
    -- The duty is one of them.
    {duty : ProposerDuty} (mem : duty ∈ duties) :
    -- The proposers of the epoch, its first slot `start`, and an offset.
    ∃ (proposers : List ValidatorIndex) (start : Slot) (offset : Nat),
      epochProposers state epoch = .ok proposers ∧
      computeStartSlotAtEpoch preset epoch = .ok start ∧
      -- The validator of the duty is the proposer at that offset.
      proposers[offset]? = some duty.validatorIndex ∧
      -- The slot of the duty is `start` plus the offset, with no overflow.
      Uint64.addChecked start offset.toUInt64 = .ok duty.slot ∧
      ∃ validator, getValidator state duty.validatorIndex = .ok validator ∧
        duty.pubkey = dutyPubkey fork validator := by
  unfold proposerDuties at computed
  obtain ⟨proposers, proposersOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨start, startOk, computed⟩ := bind_ok_iff.mp computed
  rw [mapError_ok_iff] at startOk
  obtain ⟨⟨proposer, offset⟩, member, made⟩ := mapM_ok_mem computed _ mem
  obtain ⟨inside, entry⟩ := List.mem_zipIdx' member
  obtain ⟨slot, slotOk, made⟩ := bind_ok_iff.mp made
  rw [mapError_ok_iff] at slotOk
  obtain ⟨validator, read, made⟩ := bind_ok_iff.mp made
  rw [mapError_ok_iff] at read
  simp only [pure, Except.pure, Except.ok.injEq] at made
  subst made
  refine ⟨proposers, start, offset, proposersOk, startOk, ?_, slotOk, validator, read, rfl⟩
  rw [List.getElem?_eq_getElem inside, ← entry]

/-- Each proposer duty gives the registry key of the validator at its index. -/
theorem proposerDuties_pubkey {state : BeaconState preset fork} {epoch : Epoch}
    {duties : List ProposerDuty} (computed : proposerDuties state epoch = .ok duties)
    {duty : ProposerDuty} (mem : duty ∈ duties) :
    ∃ validator, getValidator state duty.validatorIndex = .ok validator ∧
      duty.pubkey = dutyPubkey fork validator := by
  obtain ⟨_, _, _, -, -, -, -, key⟩ := proposerDuties_mem computed mem
  exact key

/-- Slot steps that reach no epoch start keep the registry, the RANDAO mixes and the lookahead. -/
private theorem advanceSlots_kept {config : Config} {checks : SignatureChecks} :
    ∀ (count : Nat) {state after : BeaconState preset fork},
      advanceSlots config checks count state = .ok after →
      (∀ step, 1 ≤ step → step ≤ count →
        (state.slot.toNat + step) % preset.SLOTS_PER_EPOCH.toNat ≠ 0) →
      after.validators = state.validators ∧ after.randaoMixes = state.randaoMixes ∧
        after.proposerLookahead = state.proposerLookahead
  | 0, _, _, computed, _ => by
    simp only [advanceSlots, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨rfl, rfl, rfl⟩
  | count + 1, state, _, computed, inside => by
    simp only [advanceSlots, bind_ok_iff] at computed
    obtain ⟨middle, first, rest⟩ := computed
    obtain ⟨run, middleEq⟩ := advanceSlot_steps first
    -- The next slot starts no epoch, so the step only caches the slot.
    have noEpoch : ¬run.next % preset.SLOTS_PER_EPOCH = 0 := by
      intro zero
      have natural := congrArg UInt64.toNat zero
      rw [UInt64.toNat_mod, run.next_toNat] at natural
      exact inside 1 le_rfl (by omega) natural
    have epochedEq := run.epochedOk
    rw [processEpochIfLastSlot_of_inside noEpoch, Except.ok.injEq] at epochedEq
    obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
    have middleSlot : middle.slot.toNat = state.slot.toNat + 1 := by
      rw [middleEq]
      exact run.next_toNat
    have kept := advanceSlots_kept (state := middle) count rest fun step low high => by
      have shifted := inside (step + 1) (by omega) (by omega)
      rwa [middleSlot, show state.slot.toNat + 1 + step = state.slot.toNat + (step + 1) by omega]
    refine ⟨kept.1.trans ?_, kept.2.1.trans ?_, kept.2.2.trans ?_⟩ <;>
      rw [middleEq, AdvanceSlotRun.result, ← epochedEq, cachedEq]

/-- A current proposer duty is in the epoch, and a state at its slot with that data names it. -/
private theorem proposerDuties_current {state : BeaconState preset fork}
    {duties : List ProposerDuty}
    -- The proposer duties of the current epoch of the state.
    (computed : proposerDuties state (getCurrentEpoch state) = .ok duties)
    -- The duty is one of them.
    {duty : ProposerDuty} (mem : duty ∈ duties) :
    -- The slot of the duty is in the current epoch.
    duty.slot.toNat / preset.SLOTS_PER_EPOCH.toNat = (getCurrentEpoch state).toNat ∧
      -- Take another state at the slot of the duty, with the same registry and RANDAO mixes.
      ∀ other : BeaconState preset fork, other.slot = duty.slot →
        other.validators = state.validators → other.randaoMixes = state.randaoMixes →
        -- It also has the same proposer lookahead.
        other.proposerLookahead = state.proposerLookahead →
        -- That state names the validator of the duty as its proposer.
        getBeaconProposerIndex other = .ok duty.validatorIndex := by
  obtain ⟨proposers, start, offset, proposersOk, startOk, entry, slotOk, -⟩ :=
    proposerDuties_mem computed mem
  obtain ⟨-, startNat⟩ := computeStartSlotAtEpoch_ok_iff.mp startOk
  unfold epochProposers at proposersOk
  -- The proposers of the current epoch are one per slot of the epoch, at most.
  have lt : offset < preset.SLOTS_PER_EPOCH.toNat := by
    by_cases fulu : .fusaka ≤ fork
    · simp [fulu, pure, Except.pure] at proposersOk
      subst proposersOk
      rw [List.getElem?_take] at entry
      split at entry
      · assumption
      · simp at entry
    · simp only [fulu, ↓reduceDIte, ↓reduceIte, bind_ok_iff, mapError_ok_iff, pure,
        Except.pure, Except.ok.injEq] at proposersOk
      obtain ⟨drawn, -, rfl⟩ := proposersOk
      simpa using (List.getElem?_eq_some_iff.mp entry).1
  have slotNat : duty.slot.toNat = start.toNat + offset := by
    obtain ⟨-, sum⟩ := Uint64.addChecked_ok_iff.mp slotOk
    have := preset.SLOTS_PER_EPOCH.toNat_lt
    rw [sum, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by omega
  have slotDiv :
      duty.slot.toNat / preset.SLOTS_PER_EPOCH.toNat = (getCurrentEpoch state).toNat := by
    rw [slotNat, startNat, Nat.mul_comm, Nat.mul_add_div positive, Nat.div_eq_of_lt lt]
    rfl
  have slotMod : duty.slot.toNat % preset.SLOTS_PER_EPOCH.toNat = offset := by
    rw [slotNat, startNat, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt lt]
  refine ⟨slotDiv, fun other otherSlot validators mixes lookahead => ?_⟩
  by_cases fulu : .fusaka ≤ fork
  · simp [fulu, pure, Except.pure] at proposersOk
    subst proposersOk
    have nonzero : preset.SLOTS_PER_EPOCH ≠ 0 := fun zero => by simp [zero] at positive
    have index : (other.slot % preset.SLOTS_PER_EPOCH).toNat = offset := by
      rw [UInt64.toNat_mod, otherSlot, slotMod]
    rw [List.getElem?_take_of_lt lt, Vector.getElem?_toList] at entry
    unfold getBeaconProposerIndex
    simp only [fulu, nonzero, ↓reduceDIte]
    simp only [lookahead, index, pure, Except.pure, Except.ok.injEq]
    exact (Vector.getElem?_eq_some_iff.mp entry).2
  · simp only [fulu, ↓reduceDIte, ↓reduceIte, bind_ok_iff, mapError_ok_iff, pure,
      Except.pure, Except.ok.injEq] at proposersOk
    obtain ⟨drawn, drawnOk, rfl⟩ := proposersOk
    have named : drawn[offset] = duty.validatorIndex := by
      simpa using (List.getElem?_eq_some_iff.mp entry).2
    have notGloas : ¬.glamsterdam ≤ fork := fun gloas =>
      fulu (Nat.le_trans (show Fork.fusaka.ctorIdx ≤ Fork.glamsterdam.ctorIdx by decide) gloas)
    -- The proposer at the offset is drawn from the active validators, with the seed of the slot.
    unfold getBeaconProposerIndices at drawnOk
    obtain ⟨active, activeOk, drawnOk⟩ := bind_ok_iff.mp drawnOk
    obtain ⟨seed, seedOk, drawnOk⟩ := bind_ok_iff.mp drawnOk
    unfold computeProposerIndices at drawnOk
    obtain ⟨start', startOk', drawnOk⟩ := bind_ok_iff.mp drawnOk
    rw [liftArith, mapError_ok_iff, startOk, Except.ok.injEq] at startOk'
    subst startOk'
    have drawnAt := vector_mapM_ok_getElem drawnOk offset lt
    simp only [Vector.getElem_range, liftArith, slotOk, Except.mapError, bind, Except.bind,
      computeSlotProposer, notGloas, ↓reduceIte, proposerCandidates, named] at drawnAt
    -- The other state reads the same epoch, seed, active validators and balances.
    have epoch : getCurrentEpoch other = getCurrentEpoch state := by
      rw [← UInt64.toNat_inj, getCurrentEpoch_toNat, otherSlot]
      exact slotDiv
    have seedOther : getSeed other (getCurrentEpoch state) DOMAIN_BEACON_PROPOSER =
        .ok seed := by
      rw [← seedOk]
      simp only [getSeed, getRandaoMix, mixes]
    have activeOther : getActiveValidatorIndicesChecked other (getCurrentEpoch state) =
        .ok active := by
      rw [← activeOk]
      simp only [getActiveValidatorIndicesChecked, validators]
    have drawOther : computeProposerIndex other active.toArray (proposerSlotSeed seed duty.slot) =
        .ok duty.validatorIndex := by
      rw [← drawnAt]
      simp only [computeProposerIndex, validators]
    unfold getBeaconProposerIndex
    simp only [fulu, ↓reduceDIte]
    simp only [epoch, seedOther, activeOther, bind, Except.bind]
    rw [← drawOther, otherSlot]
    rfl

/-- In the current epoch, each proposer duty after the slot of the state names its proposer.

The proposer is that of the state advanced to the slot of the duty. -/
theorem proposerDuties_beaconProposer {config : Config} {checks : SignatureChecks}
    {state after : BeaconState preset fork} {duties : List ProposerDuty}
    (computed : proposerDuties state (getCurrentEpoch state) = .ok duties)
    {duty : ProposerDuty} (mem : duty ∈ duties)
    (advanced : processSlots config checks state duty.slot = .ok after) :
    getBeaconProposerIndex after = .ok duty.validatorIndex := by
  obtain ⟨sameEpoch, named⟩ := proposerDuties_current computed mem
  obtain ⟨later, reached⟩ := processSlots_slot advanced
  have later := UInt64.lt_iff_toNat_lt.mp later
  have current := getCurrentEpoch_toNat state
  obtain ⟨_, advanced⟩ := processSlots_ok_iff.mp advanced
  -- Every slot passed lies strictly inside the epoch of the duty, so no epoch step runs.
  obtain ⟨validators, mixes, lookahead⟩ := advanceSlots_kept _ advanced fun step low high => by
    intro zero
    have split := Nat.div_add_mod (state.slot.toNat + step) preset.SLOTS_PER_EPOCH.toNat
    have below := Nat.div_add_mod state.slot.toNat preset.SLOTS_PER_EPOCH.toNat
    have quotient : (state.slot.toNat + step) / preset.SLOTS_PER_EPOCH.toNat =
        (getCurrentEpoch state).toNat := by
      refine Nat.le_antisymm ?_ ?_
      · rw [← sameEpoch]
        exact Nat.div_le_div_right (by omega)
      · rw [current]
        exact Nat.div_le_div_right (by omega)
    rw [quotient, zero] at split
    rw [← current] at below
    omega
  exact named after reached validators mixes lookahead

/-- The proposer duty at the slot of the state names the proposer of the state. -/
theorem proposerDuties_current_slot {state : BeaconState preset fork}
    {duties : List ProposerDuty}
    (computed : proposerDuties state (getCurrentEpoch state) = .ok duties)
    {duty : ProposerDuty} (mem : duty ∈ duties) (now : duty.slot = state.slot) :
    getBeaconProposerIndex state = .ok duty.validatorIndex :=
  (proposerDuties_current computed mem).2 state now.symm rfl rfl rfl

/-- The seats of a sync duty are those of its key in the committee of the period, in order. -/
theorem syncDuties_seats_eq_syncSeats {state : BeaconState preset fork}
    -- The fork is Altair or later.
    {altair : .altair ≤ fork}
    {epoch : Epoch} {indices : List ValidatorIndex} {duties : List SyncDuty}
    -- The sync duties of the requested validators in the epoch.
    (computed : syncDuties state altair epoch indices = .ok duties) {duty : SyncDuty}
    -- The duty is one of them.
    (mem : duty ∈ duties) :
    -- The sync committee of the period of the epoch.
    ∃ committee validator, syncCommitteeOf state altair epoch = .ok committee ∧
      -- The validator of the duty is in the registry.
      getValidator state duty.validatorIndex = .ok validator ∧
      -- The duty carries its key.
      duty.pubkey = validator.pubkey ∧
      -- The seats of the duty are those of the key in the committee, in order.
      duty.validatorSyncCommitteeIndices = syncSeats committee validator.pubkey ∧
      -- The key holds at least one seat.
      syncSeats committee validator.pubkey ≠ [] := by
  unfold syncDuties at computed
  by_cases empty : indices.isEmpty
  · simp [empty, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at computed
  simp only [empty, Bool.false_eq_true, ↓reduceIte] at computed
  obtain ⟨committee, committeeOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨found, mapped, computed⟩ := bind_ok_iff.mp computed
  simp only [pure, Except.pure, Except.ok.injEq] at computed
  subst computed
  obtain ⟨_, member, rfl⟩ := List.mem_filterMap.mp mem
  obtain ⟨index, -, made⟩ := mapM_ok_mem mapped _ member
  unfold syncDuty at made
  obtain ⟨validator, validatorOk, made⟩ := bind_ok_iff.mp made
  unfold requestedValidator at validatorOk
  rw [mapError_ok_iff] at validatorOk
  refine ⟨committee, validator, committeeOk, ?_⟩
  -- The seats are those of the key in the committee, and there is at least one.
  split at made
  · simp [pure, Except.pure] at made
  · rename_i seats nonempty
    simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at made
    subst made
    exact ⟨validatorOk, rfl, rfl, nonempty⟩

/-- Each seat of a sync duty holds the key of the validator, in the committee of the period. -/
theorem syncDuties_seats {state : BeaconState preset fork}
    -- The fork is Altair or later.
    {altair : .altair ≤ fork}
    {epoch : Epoch} {indices : List ValidatorIndex} {duties : List SyncDuty}
    -- The sync duties of the requested validators in the epoch.
    (computed : syncDuties state altair epoch indices = .ok duties) {duty : SyncDuty}
    -- The duty is one of them.
    (mem : duty ∈ duties) :
    -- The sync committee of the period of the epoch.
    ∃ committee validator, syncCommitteeOf state altair epoch = .ok committee ∧
      -- The validator of the duty is in the registry.
      getValidator state duty.validatorIndex = .ok validator ∧
      -- The duty carries its key.
      duty.pubkey = validator.pubkey ∧
      -- The duty has at least one seat.
      duty.validatorSyncCommitteeIndices ≠ [] ∧
      -- Each seat of the duty holds that key in the committee.
      ∀ seat ∈ duty.validatorSyncCommitteeIndices,
        committee.pubkeys.toList[seat.toNat]? = some validator.pubkey := by
  obtain ⟨committee, validator, committeeOk, validatorOk, key, seats, nonempty⟩ :=
    syncDuties_seats_eq_syncSeats computed mem
  refine ⟨committee, validator, committeeOk, validatorOk, key, seats ▸ nonempty,
    fun seat inside => ?_⟩
  rw [seats] at inside
  simp only [syncSeats, List.mem_map, List.mem_filter, beq_iff_eq] at inside
  obtain ⟨⟨pubkey, position⟩, ⟨within, same⟩, rfl⟩ := inside
  obtain ⟨inside, entry⟩ := List.mem_zipIdx' within
  have small : position < 2 ^ 64 := by
    have := preset.SYNC_COMMITTEE_SIZE.toNat_lt
    simp only [Vector.length_toList] at inside
    omega
  simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]
  rw [List.getElem?_eq_getElem inside, ← entry]
  exact congrArg some same

/-- From Altair, a sync request with no index gets the error of an empty request, code 400. -/
theorem syncDuties_nil {state : BeaconState preset fork} {altair : .altair ≤ fork}
    {epoch : Epoch} :
    syncDuties state altair epoch [] = .error emptyIndicesError := by
  simp [syncDuties, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-- In the first two epochs, the dependent root of a lag of one is the genesis root. -/
theorem dependentRoot_genesis {state : BeaconState preset fork} {epoch : Epoch}
    {genesisRoot : Root} (early : epoch.toNat ≤ 1) :
    dependentRoot state 1 epoch genesisRoot = .ok genesisRoot := by
  by_cases zero : epoch.toNat < 1
  · simp [dependentRoot, zero, pure, Except.pure]
  · have one : epoch = 1 := UInt64.toNat_inj.mp (by simp; omega)
    subst one
    have start : computeStartSlotAtEpoch preset 0 = .ok 0 :=
      computeStartSlotAtEpoch_ok_iff.mpr ⟨by simp, by simp⟩
    simp [dependentRoot, start, Except.mapError, bind, Except.bind, pure, Except.pure]

/-- In the first epoch, the dependent root without a lag is the genesis root. -/
theorem dependentRoot_genesis_zero {state : BeaconState preset fork} {genesisRoot : Root} :
    dependentRoot state 0 0 genesisRoot = .ok genesisRoot := by
  have start : computeStartSlotAtEpoch preset 0 = .ok 0 :=
    computeStartSlotAtEpoch_ok_iff.mpr ⟨by simp, by simp⟩
  simp [dependentRoot, start, Except.mapError, bind, Except.bind, pure, Except.pure]

/-- Past the underflow, the dependent root is the block root at the slot before the start.

The start is that of the epoch a lag before the given one, and must not be slot 0. -/
theorem dependentRoot_eq {state : BeaconState preset fork} {lag : Nat} {epoch : Epoch}
    {genesisRoot : Root} {start : Slot} (late : lag ≤ epoch.toNat)
    (started : computeStartSlotAtEpoch preset (epoch - lag.toUInt64) = .ok start)
    (positive : start ≠ 0) :
    dependentRoot state lag epoch genesisRoot =
      (getBlockRootAtSlot state (start - 1)).mapError (rootError epoch) := by
  simp [dependentRoot, Nat.not_lt.mpr late, started, positive, Except.mapError, bind,
    Except.bind]

/-- The first slot of the epoch a lag before the given one is that epoch times the epoch length.

It needs a lag of at most the given epoch, and that product to fit in 64 bits. -/
private theorem dependentRoot_start_exists {lag : Nat} {epoch : Epoch} (late : lag ≤ epoch.toNat)
    (fits : (epoch.toNat - lag) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64) :
    ∃ start, computeStartSlotAtEpoch preset (epoch - lag.toUInt64) = .ok start ∧
      start.toNat = (epoch.toNat - lag) * preset.SLOTS_PER_EPOCH.toNat := by
  have epochSmall := epoch.toNat_lt
  have lagNat : lag.toUInt64.toNat = lag := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have difference : (epoch - lag.toUInt64).toNat = epoch.toNat - lag := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), lagNat]
  obtain ⟨start, startNat⟩ := Uint64.exists_toNat_eq fits
  exact ⟨start, computeStartSlotAtEpoch_ok_iff.mpr
    ⟨by rw [difference]; exact fits, by rw [difference, startNat]⟩, startNat⟩

/-- A dependent root whose slot has left the block roots gives the error of an invalid epoch.

The error has code 400.

Its slot is the one before the start of the epoch a lag before the given one. -/
theorem dependentRoot_too_old {state : BeaconState preset fork} {lag : Nat} {epoch : Epoch}
    -- That start is after slot 0.
    {genesisRoot : Root} (started : 0 < (epoch.toNat - lag) * preset.SLOTS_PER_EPOCH.toNat)
    -- The slot of the state is at least that start plus the length of the buffer of roots.
    (old : (epoch.toNat - lag) * preset.SLOTS_PER_EPOCH.toNat +
      preset.SLOTS_PER_HISTORICAL_ROOT.toNat ≤ state.slot.toNat) :
    dependentRoot state lag epoch genesisRoot = .error (invalidEpoch epoch) := by
  have late : lag < epoch.toNat := by
    refine Nat.lt_of_not_le fun early => ?_
    simp [Nat.sub_eq_zero_of_le early] at started
  have slotSmall := state.slot.toNat_lt
  obtain ⟨start, startOk, startNat⟩ :=
    dependentRoot_start_exists (preset := preset) late.le (by omega)
  have nonzero : start.toNat ≠ 0 := by omega
  have positive : start ≠ 0 := fun zero => nonzero (by rw [zero, UInt64.toNat_zero])
  -- The slot before the start is before the slot of the state, by more than the buffer.
  have one : (1 : UInt64) ≤ start := by
    rw [UInt64.le_iff_toNat_le]
    show 1 ≤ _
    omega
  have previous : (start - 1).toNat = start.toNat - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ one]
    rfl
  have before : start - 1 < state.slot := UInt64.lt_iff_toNat_lt.mpr (by omega)
  have bound : Uint64.addChecked (start - 1) preset.SLOTS_PER_HISTORICAL_ROOT =
      .ok (start - 1 + preset.SLOTS_PER_HISTORICAL_ROOT) :=
    Uint64.addChecked_ok_iff.mpr
      ⟨by omega, by rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]⟩
  have beyond : ¬state.slot ≤ start - 1 + preset.SLOTS_PER_HISTORICAL_ROOT := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [dependentRoot_eq late.le startOk positive]
  simp [getBlockRootAtSlot, before, liftArith, bound, beyond, Except.mapError, rootError,
    throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-- The dependent root fails only with the error of an invalid epoch, code 400.

It needs the epoch a lag before the given one to start at a slot that fits in 64 bits.

It needs the slot of the state plus the length of the buffer of roots to be at most `2^64`. -/
theorem dependentRoot_error {state : BeaconState preset fork} {lag : Nat} {epoch : Epoch}
    {genesisRoot : Root} {error : ErrorMessage}
    (fits : (epoch.toNat - lag) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    (room : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat ≤ 2 ^ 64)
    (failed : dependentRoot state lag epoch genesisRoot = .error error) :
    error = invalidEpoch epoch := by
  by_cases early : epoch.toNat < lag
  · simp [dependentRoot, early, pure, Except.pure] at failed
  have late : lag ≤ epoch.toNat := Nat.le_of_not_lt early
  obtain ⟨start, startOk, -⟩ := dependentRoot_start_exists late fits
  by_cases zero : start = 0
  · simp [dependentRoot, early, startOk, zero, Except.mapError, bind, Except.bind, pure,
      Except.pure] at failed
  rw [dependentRoot_eq late startOk zero] at failed
  obtain ⟨fault, read, rfl⟩ := mapError_eq_error failed
  rw [getBlockRootAtSlot_error room read]
  rfl

/-- Before Altair, the sync answer is the error with code 400 that names Altair.

A request with no index gets that error too, not the error of an empty request. -/
theorem dutiesResponse_sync_of_lt_altair {config : Config} {state : BeaconState preset fork}
    {epoch : Epoch} {indices : List ValidatorIndex} {genesisRoot : Root}
    (early : fork < .altair) :
    dutiesResponse config state .sync epoch indices genesisRoot =
      .error (beforeForkError "sync duties" .altair) := by
  have notAltair : ¬.altair ≤ fork := Nat.not_le.2 early
  simp [dutiesResponse, notAltair]

/-- Before Gloas, the PTC answer is the error with code 400 that names Gloas.

A request with no index gets that error too, not the error of an empty request. -/
theorem dutiesResponse_ptc_of_lt_gloas {config : Config} {state : BeaconState preset fork}
    {epoch : Epoch} {indices : List ValidatorIndex} {genesisRoot : Root}
    (early : fork < .glamsterdam) :
    dutiesResponse config state .ptc epoch indices genesisRoot =
      .error (beforeForkError "PTC duties" .glamsterdam) := by
  have notGloas : ¬.glamsterdam ≤ fork := Nat.not_le.2 early
  simp [dutiesResponse, notGloas]

/-- An answer of the PTC duties carries the dependent root of its epoch.

At the Gloas fork epoch it is the root at the last slot before that epoch.

At any other epoch it is the root at the last slot before the epoch before.

When that slot does not exist, it is the genesis root. -/
theorem dutiesResponse_ptc_root {config : Config} {state : BeaconState preset fork}
    {epoch : Epoch} {indices : List ValidatorIndex} {genesisRoot : Root}
    {envelope : ApiEnvelope}
    (made : dutiesResponse config state .ptc epoch indices genesisRoot = .ok envelope) :
    ∃ root, dependentRoot state (if epoch = config.GLOAS_FORK_EPOCH then 0 else 1) epoch
        genesisRoot = .ok root ∧ envelope.dependentRoot = some root := by
  by_cases gloas : .glamsterdam ≤ fork
  · simp only [dutiesResponse, gloas, dite_true, bind, Except.bind, pure, Except.pure] at made
    rcases duties : ptcDuties config state gloas epoch indices with _ | list <;>
      rcases root : dependentRoot state (if epoch = config.GLOAS_FORK_EPOCH then 0 else 1) epoch
        genesisRoot with _ | found <;>
      simp only [duties, root, reduceCtorEq, Except.ok.injEq] at made
    exact ⟨found, rfl, by rw [← made]⟩
  · simp [dutiesResponse, gloas] at made

/-- An attester, sync or PTC request with no index gets an error with code 400. -/
theorem dutiesResponse_nil {config : Config} {state : BeaconState preset fork}
    {kind : DutyKind} {epoch : Epoch} {genesisRoot : Root}
    (indexed : kind = .attester ∨ kind = .sync ∨ kind = .ptc) :
    ∃ error, dutiesResponse config state kind epoch [] genesisRoot = .error error ∧
      error.code = 400 := by
  rcases indexed with rfl | rfl | rfl
  · exact ⟨emptyIndicesError, by simp [dutiesResponse, attesterDuties_nil, bind, Except.bind], rfl⟩
  · by_cases altair : .altair ≤ fork
    · exact ⟨emptyIndicesError, by simp [dutiesResponse, altair, syncDuties_nil, bind, Except.bind],
        rfl⟩
    · exact ⟨_, dutiesResponse_sync_of_lt_altair (Nat.lt_of_not_le altair), rfl⟩
  · by_cases gloas : .glamsterdam ≤ fork
    · exact ⟨emptyIndicesError, by simp [dutiesResponse, gloas, ptcDuties_eq, bind, Except.bind],
        rfl⟩
    · exact ⟨_, dutiesResponse_ptc_of_lt_gloas (Nat.lt_of_not_le gloas), rfl⟩

/-- The duty lookup of a validator of the state succeeds when its committee assignment does. -/
private theorem attesterDuty_exists {state : BeaconState preset fork} {epoch : Epoch}
    {index : ValidatorIndex} (known : ∃ validator, getValidator state index = .ok validator)
    (assigned : ∃ assignment, getCommitteeAssignment config state epoch index = .ok assignment) :
    ∃ duty, attesterDuty config state epoch index = .ok duty := by
  obtain ⟨validator, validatorOk⟩ := known
  obtain ⟨assignment, assignedOk⟩ := assigned
  rcases assignment with _ | ⟨committee, committeeIndex, slot⟩ <;>
    simp [attesterDuty, requestedValidator, validatorOk, assignedOk, Except.mapError, bind,
      Except.bind, pure, Except.pure]

/-- An attester epoch whose dependent root has left the block roots gets an invalid epoch error.

The error has code 400. -/
theorem dutiesResponse_attester_too_old {config : Config} {state : BeaconState preset fork}
    {epoch : Epoch} {index : ValidatorIndex} {rest : List ValidatorIndex} {genesisRoot : Root}
    -- It needs at least one index, each naming a validator of the state.
    (known : ∀ member ∈ index :: rest, ∃ validator, getValidator state member = .ok validator)
    -- The committee assignment of each requested validator succeeds.
    (assigned : ∀ member ∈ index :: rest, ∃ assignment,
      getCommitteeAssignment config state epoch member = .ok assignment)
    -- The epoch before the requested one starts after slot 0.
    (started : 0 < (epoch.toNat - 1) * preset.SLOTS_PER_EPOCH.toNat)
    -- The slot of the state is at least that start plus the length of the buffer of roots.
    (old : (epoch.toNat - 1) * preset.SLOTS_PER_EPOCH.toNat +
      preset.SLOTS_PER_HISTORICAL_ROOT.toNat ≤ state.slot.toNat) :
    -- The attester answer is the error of an invalid epoch.
    dutiesResponse config state .attester epoch (index :: rest) genesisRoot =
      .error (invalidEpoch epoch) := by
  rcases checkDutyEpoch_cases state epoch with checked | refused
  · obtain ⟨found, mapped⟩ := mapM_exists_ok (f := attesterDuty config state epoch)
      fun member inside => attesterDuty_exists (known member inside) (assigned member inside)
    simp [dutiesResponse, attesterDuties, checked, mapped, dependentRoot_too_old started old,
      bind, Except.bind, pure, Except.pure]
  · simp [dutiesResponse, attesterDuties, refused, bind, Except.bind]

/-- The lookup of an index that names no validator gets the error of an invalid index. -/
private theorem requestedValidator_unknown {state : BeaconState preset fork}
    {index : ValidatorIndex} (unknown : state.validators.data.size ≤ index.toNat) :
    requestedValidator state index = .error (invalidIndex index) := by
  simp [requestedValidator, getValidator, Array.getElem?_eq_none unknown, Except.mapError]

/-- An attester index that names no validator gets the error of an invalid index, code 400. -/
theorem dutiesResponse_attester_unknown {config : Config} {state : BeaconState preset fork}
    {epoch : Epoch} {before after : List ValidatorIndex} {index : ValidatorIndex}
    {genesisRoot : Root}
    -- The epoch is at most the next one.
    (near : epoch.toNat ≤ (getCurrentEpoch state).toNat + 1)
    -- The seed of the epoch is still in the mixes of the state.
    (seeded : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- Each earlier index names a validator.
    (known : ∀ member ∈ before, ∃ validator, getValidator state member = .ok validator)
    -- The committee assignment of each earlier index succeeds.
    (assigned : ∀ member ∈ before, ∃ assignment,
      getCommitteeAssignment config state epoch member = .ok assignment)
    -- The index `index` is past the end of the registry.
    (unknown : state.validators.data.size ≤ index.toNat) :
    -- The attester answer is the error of that invalid index.
    dutiesResponse config state .attester epoch (before ++ index :: after) genesisRoot =
      .error (invalidIndex index) := by
  obtain ⟨found, mapped⟩ := mapM_exists_ok (f := attesterDuty config state epoch)
    fun member inside => attesterDuty_exists (known member inside) (assigned member inside)
  have failed : attesterDuty config state epoch index = .error (invalidIndex index) := by
    simp [attesterDuty, requestedValidator_unknown unknown, bind, Except.bind]
  simp [dutiesResponse, attesterDuties, checkDutyEpoch_ok near seeded, mapped, failed, bind,
    Except.bind]

/-- Before PQ, the sync committee of the current or the next period of the state is found. -/
private theorem syncCommitteeOf_exists {state : BeaconState preset fork}
    (altair : .altair ≤ fork) (early : fork < .pq) {epoch : Epoch}
    (period : (computeSyncCommitteePeriod preset (getCurrentEpoch state)).toNat ≤
        (computeSyncCommitteePeriod preset epoch).toNat ∧
      (computeSyncCommitteePeriod preset epoch).toNat ≤
        (computeSyncCommitteePeriod preset (getCurrentEpoch state)).toNat + 1) :
    ∃ committee, syncCommitteeOf state altair epoch = .ok committee := by
  unfold syncCommitteeOf syncCommitteeOfPeriod
  by_cases same : computeSyncCommitteePeriod preset epoch =
      computeSyncCommitteePeriod preset (getCurrentEpoch state)
  · simp [early, same]
  · have next : (computeSyncCommitteePeriod preset epoch).toNat =
        (computeSyncCommitteePeriod preset (getCurrentEpoch state)).toNat + 1 := by
      have := mt UInt64.toNat_inj.mp same
      omega
    simp [early, same, next]

/-- The sync duty lookup of a validator of the state succeeds. -/
private theorem syncDuty_exists {state : BeaconState preset fork}
    {committee : SyncCommittee preset} {index : ValidatorIndex}
    (known : ∃ validator, getValidator state index = .ok validator) :
    ∃ duty, syncDuty state committee index = .ok duty := by
  obtain ⟨validator, validatorOk⟩ := known
  simp only [syncDuty, requestedValidator, validatorOk, Except.mapError, bind, Except.bind]
  split <;> exact ⟨_, rfl⟩

/-- A sync index that names no validator gets the error of an invalid index, code 400. -/
theorem dutiesResponse_sync_unknown {config : Config} {state : BeaconState preset fork}
    {epoch : Epoch} {before after : List ValidatorIndex} {index : ValidatorIndex}
    {genesisRoot : Root}
    -- The fork is Altair or later.
    (altair : .altair ≤ fork) (early : fork < .pq)
    -- The period of the epoch is the current period of the state or the next one.
    (period : (computeSyncCommitteePeriod preset (getCurrentEpoch state)).toNat ≤
        (computeSyncCommitteePeriod preset epoch).toNat ∧
      (computeSyncCommitteePeriod preset epoch).toNat ≤
        (computeSyncCommitteePeriod preset (getCurrentEpoch state)).toNat + 1)
    -- Each earlier index names a validator.
    (known : ∀ member ∈ before, ∃ validator, getValidator state member = .ok validator)
    -- The index `index` is past the end of the registry.
    (unknown : state.validators.data.size ≤ index.toNat) :
    -- The sync answer is the error of that invalid index.
    dutiesResponse config state .sync epoch (before ++ index :: after) genesisRoot =
      .error (invalidIndex index) := by
  obtain ⟨committee, committeeOk⟩ := syncCommitteeOf_exists altair early period
  obtain ⟨found, mapped⟩ := mapM_exists_ok (f := syncDuty state committee)
    fun member inside => syncDuty_exists (known member inside)
  have failed : syncDuty state committee index = .error (invalidIndex index) := by
    simp [syncDuty, requestedValidator_unknown unknown, bind, Except.bind]
  simp [dutiesResponse, altair, syncDuties, committeeOk, mapped, failed, bind, Except.bind]

/-- A sync epoch outside the current and next periods of the state gets the error with code 400. -/
theorem dutiesResponse_sync_outside {config : Config} {state : BeaconState preset fork}
    -- The request holds at least one index: `index`, then `rest`.
    {epoch : Epoch} {index : ValidatorIndex} {rest : List ValidatorIndex} {genesisRoot : Root}
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- The period of the epoch is before the current period of the state.
    (outside : (computeSyncCommitteePeriod preset epoch).toNat <
        (computeSyncCommitteePeriod preset (getCurrentEpoch state)).toNat ∨
      -- Or it is past the next period.
      (computeSyncCommitteePeriod preset (getCurrentEpoch state)).toNat + 1 <
        (computeSyncCommitteePeriod preset epoch).toNat) :
    -- The error says that the epoch is outside the sync committee period of the state.
    dutiesResponse config state .sync epoch (index :: rest) genesisRoot = .error
      { code := 400, message := "Epoch is outside the sync committee period of the state" } := by
  have other : computeSyncCommitteePeriod preset epoch ≠
      computeSyncCommitteePeriod preset (getCurrentEpoch state) := fun same => by
    rw [same] at outside
    omega
  have notNext : (computeSyncCommitteePeriod preset epoch).toNat ≠
      (computeSyncCommitteePeriod preset (getCurrentEpoch state)).toNat + 1 := by
    omega
  simp [dutiesResponse, altair, syncDuties, syncCommitteeOf, syncCommitteeOfPeriod, other, notNext,
    bind, Except.bind]

/-- Each refusal of the sync answer is one of four errors.

Two are the errors of a state before Altair and of an empty request.

The third is the error of an epoch outside the current and next periods of the state.

The fourth is the error of a requested index that names no validator of the state. -/
theorem dutiesResponse_sync_error {config : Config} {state : BeaconState preset fork}
    {epoch : Epoch} {indices : List ValidatorIndex} {genesisRoot : Root} {error : ErrorMessage}
    (failed : dutiesResponse config state .sync epoch indices genesisRoot = .error error) :
    error = beforeForkError "sync duties" .altair ∨ error = emptyIndicesError ∨
      error = { code := 400,
                message := "Epoch is outside the sync committee period of the state" } ∨
      ∃ index ∈ indices, error = invalidIndex index := by
  by_cases altair : .altair ≤ fork
  case neg =>
    rw [dutiesResponse_sync_of_lt_altair (Nat.lt_of_not_le altair)] at failed
    cases failed
    exact .inl rfl
  simp only [dutiesResponse, altair, ↓reduceDIte] at failed
  rcases bind_eq_error failed with refused | ⟨_, -, failed⟩
  case inr => cases failed
  unfold syncDuties at refused
  by_cases empty : indices.isEmpty
  · simp [empty, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at refused
    exact .inr (.inl refused.symm)
  simp only [empty, Bool.false_eq_true, ↓reduceIte] at refused
  rcases bind_eq_error refused with outside | ⟨committee, -, refused⟩
  · -- The committee of a period fails only outside the current and next periods, or from PQ.
    by_cases early : fork < .pq
    case neg =>
      simp [syncCommitteeOf, syncCommitteeOfPeriod, early] at outside
      exact .inr (.inr (.inl outside.symm))
    by_cases same : computeSyncCommitteePeriod preset epoch =
        computeSyncCommitteePeriod preset (getCurrentEpoch state)
    · simp [syncCommitteeOf, syncCommitteeOfPeriod, early, same] at outside
    by_cases next : (computeSyncCommitteePeriod preset epoch).toNat =
        (computeSyncCommitteePeriod preset (getCurrentEpoch state)).toNat + 1
    · simp [syncCommitteeOf, syncCommitteeOfPeriod, early, same, next] at outside
    simp [syncCommitteeOf, syncCommitteeOfPeriod, early, same, next] at outside
    exact .inr (.inr (.inl outside.symm))
  rcases bind_eq_error refused with unknown | ⟨_, -, refused⟩
  · -- Each duty fails only by an index that names no validator.
    obtain ⟨index, member, step⟩ := exists_mem_of_mapM_error unknown
    unfold syncDuty at step
    rcases bind_eq_error step with named | ⟨_, -, step⟩
    · obtain ⟨_, -, rfl⟩ := mapError_eq_error named
      exact .inr (.inr (.inr ⟨index, member, rfl⟩))
    · split at step <;> cases step
  · cases refused

/-- The sync answer fails only with code 400. -/
theorem dutiesResponse_sync_error_code {config : Config} {state : BeaconState preset fork}
    {epoch : Epoch} {indices : List ValidatorIndex} {genesisRoot : Root} {error : ErrorMessage}
    (failed : dutiesResponse config state .sync epoch indices genesisRoot = .error error) :
    error.code = 400 := by
  rcases dutiesResponse_sync_error failed with rfl | rfl | rfl | ⟨_, -, rfl⟩ <;> rfl

/-- The PTC duty lookup of a validator of the state succeeds when its PTC assignment does. -/
private theorem ptcDuty_exists {config : Config} {state : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {epoch : Epoch} {index : ValidatorIndex}
    (known : ∃ validator, getValidator state index = .ok validator)
    (assigned : ∃ slot, getPtcAssignment config state gloas epoch index = .ok slot) :
    ∃ duty, ptcDuty config state gloas epoch index = .ok duty := by
  obtain ⟨validator, validatorOk⟩ := known
  obtain ⟨slot, slotOk⟩ := assigned
  rcases slot with _ | slot <;>
    simp [ptcDuty, requestedValidator, validatorOk, slotOk, Except.mapError, bind, Except.bind,
      pure, Except.pure]

/-- A PTC index that names no validator gets the error of an invalid index, code 400. -/
theorem dutiesResponse_ptc_unknown {config : Config} {state : BeaconState preset fork}
    {epoch : Epoch} {before after : List ValidatorIndex} {index : ValidatorIndex}
    -- It needs a fork from Gloas.
    {genesisRoot : Root} (gloas : .glamsterdam ≤ fork)
    -- The epoch lies from the previous one to the next, and not before the Gloas fork epoch.
    (window : (getCurrentEpoch state).toNat ≤ epoch.toNat + 1 ∧
      epoch.toNat ≤ (getCurrentEpoch state).toNat + 1 ∧
      config.GLOAS_FORK_EPOCH.toNat ≤ epoch.toNat ∧
      -- The mixes of the state still hold its seed.
      (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
        epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- It needs no repeated index.
    (distinct : (before ++ index :: after).Nodup)
    -- Each earlier index names a validator of the state.
    (known : ∀ member ∈ before, ∃ validator, getValidator state member = .ok validator)
    -- The PTC assignment of each earlier index succeeds.
    (assigned : ∀ member ∈ before, ∃ slot,
      getPtcAssignment config state gloas epoch member = .ok slot)
    -- The index names no validator: it is at least the size of the registry.
    (unknown : state.validators.data.size ≤ index.toNat) :
    -- The PTC answer is the error of an invalid index.
    dutiesResponse config state .ptc epoch (before ++ index :: after) genesisRoot =
      .error (invalidIndex index) := by
  obtain ⟨found, mapped⟩ := mapM_exists_ok (f := ptcDuty config state gloas epoch)
    fun member inside => ptcDuty_exists (known member inside) (assigned member inside)
  have failed : ptcDuty config state gloas epoch index = .error (invalidIndex index) := by
    simp [ptcDuty, requestedValidator_unknown unknown, bind, Except.bind]
  have mappedAll : (before ++ index :: after).mapM (ptcDuty config state gloas epoch) =
      .error (invalidIndex index) := by
    simp [mapped, failed, bind, Except.bind]
  have nonempty : before ++ index :: after ≠ [] := by simp
  have refused : ptcDuties config state gloas epoch (before ++ index :: after) =
      .error (invalidIndex index) := by
    rw [ptcDuties_eq, ite_eq_right nonempty, ite_eq_left window, ite_eq_left distinct, mappedAll]
    rfl
  simp [dutiesResponse, gloas, refused, bind, Except.bind]

/-- A proposer epoch other than the current one gets the error of an invalid epoch, code 400.

It needs the first proposer answer, or the second on a fork before Fulu.

The first answer refuses the next epoch even from Fulu, where the lookahead holds its proposers. -/
theorem dutiesResponse_proposer_not_current {config : Config} {state : BeaconState preset fork}
    {kind : DutyKind} {epoch : Epoch} {indices : List ValidatorIndex} {genesisRoot : Root}
    (version : kind = .proposerV1 ∨ (kind = .proposerV2 ∧ fork < .fusaka))
    (other : epoch ≠ getCurrentEpoch state) :
    dutiesResponse config state kind epoch indices genesisRoot = .error (invalidEpoch epoch) := by
  rcases version with rfl | ⟨rfl, early⟩
  · simp [dutiesResponse, other, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  · have notFulu : ¬.fusaka ≤ fork := Nat.not_le.2 early
    simp [dutiesResponse, proposerDuties, epochProposers, notFulu, other, throw, throwThe,
      MonadExceptOf.throw, bind, Except.bind]

/-- The second proposer answer refuses an epoch before the current one or past the seed lookahead.

The error is that of an invalid epoch, code 400.

It holds on every fork, as before Fulu that answer serves the current epoch alone. -/
theorem dutiesResponse_proposer_outside {config : Config} {state : BeaconState preset fork}
    {epoch : Epoch} {indices : List ValidatorIndex} {genesisRoot : Root}
    (outside : epoch.toNat < (getCurrentEpoch state).toNat ∨
      (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < epoch.toNat) :
    dutiesResponse config state .proposerV2 epoch indices genesisRoot =
      .error (invalidEpoch epoch) := by
  by_cases fulu : .fusaka ≤ fork
  · rcases outside with behind | ahead
    · have notAfter : ¬getCurrentEpoch state ≤ epoch := by
        rw [UInt64.le_iff_toNat_le]
        omega
      simp [dutiesResponse, proposerDuties, epochProposers, fulu, notAfter, throw, throwThe,
        MonadExceptOf.throw, bind, Except.bind]
    · have far :
          ¬epoch.toNat ≤ (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat :=
        Nat.not_le.2 ahead
      simp [dutiesResponse, proposerDuties, epochProposers, fulu, far, throw, throwThe,
        MonadExceptOf.throw, bind, Except.bind]
  · have other : epoch ≠ getCurrentEpoch state := fun same => by
      rw [same] at outside
      omega
    exact dutiesResponse_proposer_not_current (.inr ⟨rfl, Nat.lt_of_not_le fulu⟩) other

/-- Both proposer answers read the duties of the epoch, then the dependent root at a lag. -/
private theorem dutiesResponse_proposer_eq_exists {config : Config}
    {state : BeaconState preset fork} {kind : DutyKind} {epoch : Epoch}
    {indices : List ValidatorIndex} {genesisRoot : Root}
    -- The answer is the first one at the current epoch, or the second one at any epoch.
    (version : kind = .proposerV1 ∧ epoch = getCurrentEpoch state ∨ kind = .proposerV2) :
    -- For some lag, the answer reads the duties of the epoch, then the root at that lag.
    ∃ lag, dutiesResponse config state kind epoch indices genesisRoot =
      (do
        -- The proposer duties of the epoch.
        let duties ← proposerDuties state epoch
        -- The dependent root at that lag, and the duties as JSON.
        return { dependentRoot := some (← dependentRoot state lag epoch genesisRoot),
                 data := .arr (duties.map ProposerDuty.toJson).toArray }) := by
  rcases version with ⟨rfl, rfl⟩ | rfl
  · exact ⟨0, by simp [dutiesResponse]⟩
  · exact ⟨_, rfl⟩

/-- Up to the Fulu fork epoch, the second proposer answer has the root at slot start(epoch) - 1. -/
theorem dutiesResponse_proposerV2_of_le_fulu {config : Config}
    {state : BeaconState preset fork} {epoch : Epoch} {indices : List ValidatorIndex}
    {genesisRoot : Root}
    -- The epoch is at most the Fulu fork epoch.
    (early : epoch ≤ config.FULU_FORK_EPOCH) :
    -- The second proposer answer reads the duties of the epoch, then the root at lag 0.
    dutiesResponse config state .proposerV2 epoch indices genesisRoot =
      (do
        -- The proposer duties of the epoch.
        let duties ← proposerDuties state epoch
        -- The root at lag 0: up to the fork epoch, the proposers are drawn after the epoch before.
        return { dependentRoot := some (← dependentRoot state 0 epoch genesisRoot),
                 data := .arr (duties.map ProposerDuty.toJson).toArray }) := by
  simp [dutiesResponse, early]

/-- After the Fulu fork epoch, the second proposer root is the one at slot start(epoch - 1) - 1. -/
theorem dutiesResponse_proposerV2_of_fulu_lt {config : Config}
    {state : BeaconState preset fork} {epoch : Epoch} {indices : List ValidatorIndex}
    {genesisRoot : Root}
    -- The epoch is after the Fulu fork epoch.
    (late : config.FULU_FORK_EPOCH < epoch) :
    -- The second proposer answer reads the duties of the epoch, then the root at lag 1.
    dutiesResponse config state .proposerV2 epoch indices genesisRoot =
      (do
        -- The proposer duties of the epoch.
        let duties ← proposerDuties state epoch
        -- The root at lag 1, since the proposers are drawn at the end of the epoch two before.
        return { dependentRoot := some (← dependentRoot state 1 epoch genesisRoot),
                 data := .arr (duties.map ProposerDuty.toJson).toArray }) := by
  simp [dutiesResponse, UInt64.not_le.mpr late]

/-- A failed draw of the current epoch gives both proposer answers an internal error, code 500.

That error says that there are no proposers.

It needs a fork before Fulu, where the answers draw the proposers. -/
private theorem dutiesResponse_proposer_draw_error {config : Config}
    {state : BeaconState preset fork} {kind : DutyKind} {indices : List ValidatorIndex}
    {genesisRoot : Root} {fault : AccessorError}
    (version : kind = .proposerV1 ∨ kind = .proposerV2) (early : fork < .fusaka)
    (failed : getBeaconProposerIndices state (getCurrentEpoch state) = .error fault) :
    dutiesResponse config state kind (getCurrentEpoch state) indices genesisRoot =
      .error (internalError "no proposers") := by
  have notFulu : ¬.fusaka ≤ fork := Nat.not_le.2 early
  rcases version with rfl | rfl <;>
    simp [dutiesResponse, proposerDuties, epochProposers, notFulu, failed, Except.mapError, bind,
      Except.bind]

/-- Both proposer answers give code 500 to a current epoch with no active validator.

The draw of its first slot has no candidate, so that epoch gets code 500, not code 400.

It needs a fork before Fulu, where the answers draw the proposers.

It needs an epoch of at least one slot. -/
theorem dutiesResponse_proposer_no_active {config : Config} {state : BeaconState preset fork}
    {kind : DutyKind} {indices : List ValidatorIndex} {genesisRoot : Root}
    (version : kind = .proposerV1 ∨ kind = .proposerV2) (early : fork < .fusaka)
    (positive : preset.SLOTS_PER_EPOCH ≠ 0)
    (idle : getActiveValidatorIndices state (getCurrentEpoch state) = []) :
    ∃ error, dutiesResponse config state kind (getCurrentEpoch state) indices genesisRoot =
      .error error ∧ error.code = 500 := by
  have notFulu : ¬.fusaka ≤ fork := Nat.not_le.2 early
  have notGloas : ¬.glamsterdam ≤ fork := fun gloas => notFulu (Nat.le_trans (by decide) gloas)
  -- The draw of the first slot has no candidate, so the proposers of the epoch fail.
  obtain ⟨fault, drawFailed⟩ :
      ∃ fault, getBeaconProposerIndices state (getCurrentEpoch state) = .error fault := by
    cases drawn : getBeaconProposerIndices state (getCurrentEpoch state) with
    | error fault => exact ⟨fault, rfl⟩
    | ok proposers =>
      unfold getBeaconProposerIndices computeProposerIndices at drawn
      obtain ⟨active, activeOk, drawn⟩ := bind_ok_iff.mp drawn
      obtain ⟨_, -, drawn⟩ := bind_ok_iff.mp drawn
      obtain ⟨_, -, drawn⟩ := bind_ok_iff.mp drawn
      have first := vector_mapM_ok_getElem drawn 0
        (Nat.pos_of_ne_zero fun zero => positive (UInt64.toNat_inj.mp (by simpa using zero)))
      obtain ⟨_, -, first⟩ := bind_ok_iff.mp first
      rw [getActiveValidatorIndicesChecked_ok activeOk, idle] at first
      simp [computeSlotProposer, notGloas, proposerCandidates, computeProposerIndex, throw,
        throwThe, MonadExceptOf.throw, bind, Except.bind] at first
  exact ⟨_, dutiesResponse_proposer_draw_error version early drawFailed, rfl⟩

/-- The proposer duties of the current epoch succeed once the draw of its proposers succeeds.

Each drawn proposer names an active validator, and the draw has computed the slot of each one.

It needs a fork before Fulu, where the duties draw the proposers. -/
private theorem proposerDuties_drawn_exists {state : BeaconState preset fork}
    {proposers : Vector ValidatorIndex preset.SLOTS_PER_EPOCH.toNat} (early : fork < .fusaka)
    (drawn : getBeaconProposerIndices state (getCurrentEpoch state) = .ok proposers) :
    ∃ duties, proposerDuties state (getCurrentEpoch state) = .ok duties := by
  have notFulu : ¬.fusaka ≤ fork := Nat.not_le.2 early
  have read : epochProposers state (getCurrentEpoch state) = .ok proposers.toList := by
    simp [epochProposers, notFulu, drawn, Except.mapError, bind, Except.bind, pure, Except.pure]
  have active := getBeaconProposerIndices_active drawn
  -- The draw has computed the start of the epoch and the slot of each offset.
  unfold getBeaconProposerIndices computeProposerIndices at drawn
  obtain ⟨_, -, drawn⟩ := bind_ok_iff.mp drawn
  obtain ⟨_, -, drawn⟩ := bind_ok_iff.mp drawn
  obtain ⟨start, startOk, drawn⟩ := bind_ok_iff.mp drawn
  rw [liftArith, mapError_ok_iff] at startOk
  cases dutiesOk : proposerDuties state (getCurrentEpoch state) with
  | ok duties => exact ⟨duties, rfl⟩
  | error error =>
    exfalso
    unfold proposerDuties at dutiesOk
    rcases bind_eq_error dutiesOk with bad | ⟨_, readOk, dutiesOk⟩
    · rw [read] at bad
      cases bad
    rw [read] at readOk
    obtain rfl := Except.ok.inj readOk
    rcases bind_eq_error dutiesOk with bad | ⟨_, startedOk, dutiesOk⟩
    · obtain ⟨_, bad, -⟩ := mapError_eq_error bad
      rw [startOk] at bad
      cases bad
    rw [mapError_ok_iff, startOk] at startedOk
    obtain rfl := Except.ok.inj startedOk
    obtain ⟨⟨proposer, offset⟩, member, step⟩ := exists_mem_of_mapM_error dutiesOk
    obtain ⟨inside, entry⟩ := List.mem_zipIdx' member
    dsimp only at step
    rcases bind_eq_error step with bad | ⟨_, -, step⟩
    · obtain ⟨_, bad, -⟩ := mapError_eq_error bad
      obtain ⟨_, slotOk, -⟩ :=
        bind_ok_iff.mp (vector_mapM_ok_getElem drawn offset (by simpa using inside))
      simp only [Vector.getElem_range, liftArith, mapError_ok_iff] at slotOk
      rw [bad] at slotOk
      cases slotOk
    rcases bind_eq_error step with bad | ⟨_, -, step⟩
    · obtain ⟨_, bad, -⟩ := mapError_eq_error bad
      obtain ⟨_, found, -⟩ := active proposer (by rw [entry]; exact List.getElem_mem inside)
      rw [getValidator_eq_ok_iff.mpr found] at bad
      cases bad
    · cases step

/-- After a draw that succeeds, a proposer answer fails only with the error of an invalid epoch.

The draw and the answer are those of the current epoch. -/
private theorem dutiesResponse_proposer_drawn_error {config : Config}
    {state : BeaconState preset fork} {kind : DutyKind} {indices : List ValidatorIndex}
    {genesisRoot : Root} {proposers : Vector ValidatorIndex preset.SLOTS_PER_EPOCH.toNat}
    -- It needs one of the two proposer answers.
    {error : ErrorMessage} (version : kind = .proposerV1 ∨ kind = .proposerV2)
    -- It needs a fork before Fulu, where the answers draw the proposers.
    (early : fork < .fusaka)
    -- The slot of the state plus the length of the buffer of roots is at most `2^64`.
    (room : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat ≤ 2 ^ 64)
    -- The draw of the proposers of the current epoch succeeds with `proposers`.
    (drawn : getBeaconProposerIndices state (getCurrentEpoch state) = .ok proposers)
    -- The proposer answer at the current epoch fails with `error`.
    (failed : dutiesResponse config state kind (getCurrentEpoch state) indices genesisRoot =
      .error error) :
    -- The error is that of an invalid epoch, for the current epoch.
    error = invalidEpoch (getCurrentEpoch state) := by
  obtain ⟨lag, answer⟩ := dutiesResponse_proposer_eq_exists (config := config)
    (epoch := getCurrentEpoch state) (indices := indices) (genesisRoot := genesisRoot)
    (version.imp (⟨·, rfl⟩) id)
  obtain ⟨duties, dutiesOk⟩ := proposerDuties_drawn_exists early drawn
  -- The current epoch starts at most at the slot of the state.
  have before := Nat.div_mul_le_self state.slot.toNat preset.SLOTS_PER_EPOCH.toNat
  rw [← getCurrentEpoch_toNat state] at before
  rw [answer] at failed
  rcases bind_eq_error failed with refused | ⟨_, -, failed⟩
  · rw [dutiesOk] at refused
    cases refused
  rcases bind_eq_error failed with refused | ⟨_, -, failed⟩
  · exact dependentRoot_error (Nat.lt_of_le_of_lt (Nat.le_trans
      (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) before) state.slot.toNat_lt) room refused
  · cases failed

/-- A proposer answer at the current epoch gets code 500 exactly when the draw of that epoch fails.

A draw that succeeds names active validators, and has computed the slot of each one. -/
theorem dutiesResponse_proposer_internal_iff_of_lt_fulu {config : Config}
    {state : BeaconState preset fork} {kind : DutyKind} {indices : List ValidatorIndex}
    -- It needs one of the two proposer answers.
    {genesisRoot : Root} (version : kind = .proposerV1 ∨ kind = .proposerV2)
    -- It needs a fork before Fulu, where the answers draw the proposers.
    (early : fork < .fusaka)
    -- The slot of the state plus the length of the buffer of roots is at most `2^64`.
    (room : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat ≤ 2 ^ 64) :
    -- The proposer answer at the current epoch fails with an error of code 500.
    (∃ error, dutiesResponse config state kind (getCurrentEpoch state) indices genesisRoot =
        .error error ∧ error.code = 500) ↔
      -- That holds exactly when the draw of the proposers of the current epoch fails.
      ∃ fault, getBeaconProposerIndices state (getCurrentEpoch state) = .error fault := by
  constructor
  · rintro ⟨error, failed, code⟩
    cases drawn : getBeaconProposerIndices state (getCurrentEpoch state) with
    | error fault => exact ⟨fault, rfl⟩
    | ok proposers =>
      rw [dutiesResponse_proposer_drawn_error version early room drawn failed] at code
      simp [invalidEpoch] at code
  · rintro ⟨fault, failed⟩
    exact ⟨_, dutiesResponse_proposer_draw_error version early failed, rfl⟩

/-- The current epoch of a mainnet or minimal state leaves room for its seed and its slots.

The epoch plus the length of the history of mixes stays below `2^64`.

The first slot of the next epoch is at most `2^64`. -/
theorem currentEpochRoom_presets (named : preset = .mainnet ∨ preset = .minimal)
    (state : BeaconState preset fork) :
    (getCurrentEpoch state).toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64 ∧
      ((getCurrentEpoch state).toNat + 1) * preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64 := by
  rw [getCurrentEpoch_toNat]
  have slotSmall := state.slot.toNat_lt
  rcases named with rfl | rfl
  · have slots : Preset.mainnet.SLOTS_PER_EPOCH.toNat = 32 := rfl
    have mixes : Preset.mainnet.EPOCHS_PER_HISTORICAL_VECTOR.toNat = 65536 := rfl
    rw [slots, mixes]
    omega
  · have slots : Preset.minimal.SLOTS_PER_EPOCH.toNat = 8 := rfl
    have mixes : Preset.minimal.EPOCHS_PER_HISTORICAL_VECTOR.toNat = 64 := rfl
    rw [slots, mixes]
    omega

/-- A proposer answer fails only with the error of an invalid epoch, code 400.

It covers every epoch, since the answers refuse any other epoch with that error. -/
theorem dutiesResponse_proposer_error_of_lt_fulu {config : Config}
    {state : BeaconState preset fork} {kind : DutyKind} {epoch : Epoch}
    {indices : List ValidatorIndex} {genesisRoot : Root} {error : ErrorMessage}
    -- It needs one of the two proposer answers.
    (version : kind = .proposerV1 ∨ kind = .proposerV2)
    -- It needs a fork before Fulu, where the answers draw the proposers of the current epoch.
    (early : fork < .fusaka)
    -- The current epoch plus the length of the history of mixes stays below `2^64`.
    (seedRoom :
      (getCurrentEpoch state).toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    -- The seed lookahead is shorter than that history.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The first slot after the current epoch is at most `2^64`.
    (slotsFit : ((getCurrentEpoch state).toNat + 1) * preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64)
    -- The slot of the state plus the length of the buffer of roots is at most `2^64`.
    (room : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat ≤ 2 ^ 64)
    -- It needs at most `2^40` validators, and the draws of the current epoch to end.
    (drawable : ProposersDrawable state (getCurrentEpoch state))
    -- The proposer answer at the epoch fails with `error`.
    (failed : dutiesResponse config state kind epoch indices genesisRoot = .error error) :
    -- The error is that of an invalid epoch.
    error = invalidEpoch epoch := by
  by_cases current : epoch = getCurrentEpoch state
  · subst current
    obtain ⟨_, drawn⟩ := getBeaconProposerIndices_ok seedRoom lookahead slotsFit drawable
    exact dutiesResponse_proposer_drawn_error version early room drawn failed
  · rw [dutiesResponse_proposer_not_current (version.imp_right (⟨·, early⟩)) current] at failed
    cases failed
    rfl

/-- A proposer answer fails only with code 400. -/
theorem dutiesResponse_proposer_error_code_of_lt_fulu {config : Config}
    {state : BeaconState preset fork} {kind : DutyKind} {epoch : Epoch}
    {indices : List ValidatorIndex} {genesisRoot : Root} {error : ErrorMessage}
    -- It needs one of the two proposer answers.
    (version : kind = .proposerV1 ∨ kind = .proposerV2)
    -- It needs a fork before Fulu, where the answers draw the proposers of the current epoch.
    (early : fork < .fusaka)
    -- The current epoch plus the length of the history of mixes stays below `2^64`.
    (seedRoom :
      (getCurrentEpoch state).toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    -- The seed lookahead is shorter than that history.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The first slot after the current epoch is at most `2^64`.
    (slotsFit : ((getCurrentEpoch state).toNat + 1) * preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64)
    -- The slot of the state plus the length of the buffer of roots is at most `2^64`.
    (room : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat ≤ 2 ^ 64)
    -- It needs at most `2^40` validators, and the draws of the current epoch to end.
    (drawable : ProposersDrawable state (getCurrentEpoch state))
    -- The proposer answer at the epoch fails with `error`.
    (failed : dutiesResponse config state kind epoch indices genesisRoot = .error error) :
    -- The error has code 400.
    error.code = 400 := by
  rw [dutiesResponse_proposer_error_of_lt_fulu version early seedRoom lookahead slotsFit room
    drawable failed]
  rfl

/-- The proposers of an epoch are the entries of the lookahead at the slots of that epoch.

It needs a fork from Fulu, and an epoch from the current one to the end of the seed lookahead. -/
private theorem epochProposers_lookahead {state : BeaconState preset fork}
    (fulu : .fusaka ≤ fork) {epoch : Epoch}
    (served : (getCurrentEpoch state).toNat ≤ epoch.toNat ∧
      epoch.toNat ≤ (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat) :
    epochProposers state epoch = .ok (((state.proposerLookahead fulu).toList.drop
      ((epoch.toNat - (getCurrentEpoch state).toNat) * preset.SLOTS_PER_EPOCH.toNat)).take
      preset.SLOTS_PER_EPOCH.toNat) := by
  have after : getCurrentEpoch state ≤ epoch := UInt64.le_iff_toNat_le.mpr served.1
  simp [epochProposers, fulu, after, served.2, pure, Except.pure]

/-- Once the proposers of an epoch are read, the proposer duties fail only with code 500. -/
private theorem proposerDuties_error_code {state : BeaconState preset fork} {epoch : Epoch}
    {proposers : List ValidatorIndex} {error : ErrorMessage}
    (read : epochProposers state epoch = .ok proposers)
    (failed : proposerDuties state epoch = .error error) : error.code = 500 := by
  unfold proposerDuties at failed
  rcases bind_eq_error failed with refused | ⟨_, -, failed⟩
  · rw [read] at refused
    cases refused
  rcases bind_eq_error failed with refused | ⟨_, -, failed⟩
  · obtain ⟨_, -, rfl⟩ := mapError_eq_error refused
    rfl
  -- Each duty fails at its slot or at its validator, both with code 500.
  obtain ⟨⟨proposer, offset⟩, -, step⟩ := exists_mem_of_mapM_error failed
  dsimp only at step
  rcases bind_eq_error step with refused | ⟨_, -, step⟩
  · obtain ⟨_, -, rfl⟩ := mapError_eq_error refused
    rfl
  rcases bind_eq_error step with refused | ⟨_, -, step⟩
  · obtain ⟨_, -, rfl⟩ := mapError_eq_error refused
    rfl
  · cases step

/-- A proposer answer reads the duties of its epoch, then a dependent root.

The duties read the lookahead at the slots of that epoch, whose start fits in 64 bits. -/
private theorem dutiesResponse_proposer_lag_exists {config : Config}
    {state : BeaconState preset fork} {kind : DutyKind} {epoch : Epoch}
    -- It needs a fork from Fulu, where the answers read the proposers from the lookahead.
    {indices : List ValidatorIndex} {genesisRoot : Root} (fulu : .fusaka ≤ fork)
    -- It needs the first answer at the current epoch, or the second at an epoch of the lookahead.
    (served : kind = .proposerV1 ∧ epoch = getCurrentEpoch state ∨
      kind = .proposerV2 ∧ (getCurrentEpoch state).toNat ≤ epoch.toNat ∧
        epoch.toNat ≤ (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The slots of the epoch fit in 64 bits.
    (slotsFit : (epoch.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64) :
    -- For some lag, the answer reads the duties of the epoch, then the root at that lag.
    ∃ lag, dutiesResponse config state kind epoch indices genesisRoot =
        (do
          -- It reads the proposer duties of the epoch.
          let duties ← proposerDuties state epoch
          -- It returns the dependent root at that lag and the duties as JSON.
          return { dependentRoot := some (← dependentRoot state lag epoch genesisRoot),
                   data := .arr (duties.map ProposerDuty.toJson).toArray }) ∧
      -- The proposers of the epoch are the entries of the lookahead at the slots of that epoch.
      epochProposers state epoch = .ok (((state.proposerLookahead fulu).toList.drop
        ((epoch.toNat - (getCurrentEpoch state).toNat) * preset.SLOTS_PER_EPOCH.toNat)).take
        preset.SLOTS_PER_EPOCH.toNat) ∧
      -- The first slot of the epoch is less than `2^64`.
      epoch.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 := by
  have window : (getCurrentEpoch state).toNat ≤ epoch.toNat ∧
      epoch.toNat ≤ (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat := by
    rcases served with ⟨-, rfl⟩ | ⟨-, window⟩
    · omega
    · exact window
  have startFits : epoch.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 := by
    rw [Nat.succ_mul] at slotsFit
    rcases Nat.eq_zero_or_pos preset.SLOTS_PER_EPOCH.toNat with zero | positive
    · rw [zero, Nat.mul_zero]
      exact Nat.two_pow_pos 64
    · omega
  obtain ⟨lag, answer⟩ := dutiesResponse_proposer_eq_exists (config := config)
    (indices := indices) (genesisRoot := genesisRoot) (served.imp id And.left)
  exact ⟨lag, answer, epochProposers_lookahead fulu window, startFits⟩

/-- A proposer answer gets code 500 exactly when the lookahead names an index past the registry.

That index is the entry of the lookahead at a slot of the requested epoch. -/
theorem dutiesResponse_proposer_internal_iff {config : Config} {state : BeaconState preset fork}
    {kind : DutyKind} {epoch : Epoch} {indices : List ValidatorIndex} {genesisRoot : Root}
    -- It needs a fork from Fulu, where the answers read the proposers from the lookahead.
    (fulu : .fusaka ≤ fork)
    -- It needs the first answer at the current epoch, or the second at an epoch of the lookahead.
    (served : kind = .proposerV1 ∧ epoch = getCurrentEpoch state ∨
      kind = .proposerV2 ∧ (getCurrentEpoch state).toNat ≤ epoch.toNat ∧
        epoch.toNat ≤ (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The slots of the epoch fit in 64 bits.
    (slotsFit : (epoch.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64)
    -- The slot of the state plus the length of the buffer of roots is at most `2^64`.
    (room : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat ≤ 2 ^ 64) :
    -- The proposer answer at the epoch fails with an error.
    (∃ error, dutiesResponse config state kind epoch indices genesisRoot = .error error ∧
        -- That error has code 500.
        error.code = 500) ↔
      -- That holds exactly when some offset, less than the slots of an epoch, and a proposer exist.
      ∃ offset < preset.SLOTS_PER_EPOCH.toNat, ∃ proposer,
        -- The lookahead holds that proposer at that offset among the slots of the epoch.
        (state.proposerLookahead fulu)[(epoch.toNat - (getCurrentEpoch state).toNat) *
          preset.SLOTS_PER_EPOCH.toNat + offset]? = some proposer ∧
        -- The proposer index is at least the size of the registry.
        state.validators.data.size ≤ proposer.toNat := by
  -- Both answers read the proposer duties, then a dependent root.
  obtain ⟨lag, answer, read, startFits⟩ := dutiesResponse_proposer_lag_exists (config := config)
    (indices := indices) (genesisRoot := genesisRoot) fulu served slotsFit
  rw [Nat.succ_mul] at slotsFit
  obtain ⟨start, startNat⟩ := Uint64.exists_toNat_eq startFits
  have startOk : computeStartSlotAtEpoch preset epoch = .ok start :=
    computeStartSlotAtEpoch_ok_iff.mpr ⟨startFits, startNat⟩
  -- The slot of each proposer of the epoch fits, and the root fails only with code 400.
  have slotOk : ∀ offset < preset.SLOTS_PER_EPOCH.toNat,
      Uint64.addChecked start offset.toUInt64 = .ok (start + offset.toUInt64) := by
    intro offset offsetLt
    have small : offset < 2 ^ 64 := Nat.lt_trans offsetLt preset.SLOTS_PER_EPOCH.toNat_lt
    refine Uint64.addChecked_of_lt ?_
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small, startNat]
    omega
  have rootCode : ∀ error, dependentRoot state lag epoch genesisRoot = .error error →
      error.code = 400 := fun error failed => by
    rw [dependentRoot_error (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
      startFits) room failed]
    rfl
  have entryOf : ∀ proposer offset, (proposer, offset) ∈
      (((state.proposerLookahead fulu).toList.drop
        ((epoch.toNat - (getCurrentEpoch state).toNat) * preset.SLOTS_PER_EPOCH.toNat)).take
        preset.SLOTS_PER_EPOCH.toNat).zipIdx ↔
      offset < preset.SLOTS_PER_EPOCH.toNat ∧
        (state.proposerLookahead fulu)[(epoch.toNat - (getCurrentEpoch state).toNat) *
          preset.SLOTS_PER_EPOCH.toNat + offset]? = some proposer := by
    intro proposer offset
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_take, List.getElem?_drop,
      Vector.getElem?_toList]
    by_cases lt : offset < preset.SLOTS_PER_EPOCH.toNat <;> simp [lt]
  constructor
  · rintro ⟨error, failed, code⟩
    rw [answer] at failed
    rcases bind_eq_error failed with refused | ⟨_, -, failed⟩
    · -- The duties fail at a slot whose proposer names no validator.
      unfold proposerDuties at refused
      rcases bind_eq_error refused with bad | ⟨proposers, readOk, refused⟩
      · rw [read] at bad
        cases bad
      rw [read] at readOk
      obtain rfl := Except.ok.inj readOk
      rcases bind_eq_error refused with bad | ⟨started, startedOk, refused⟩
      · rw [startOk] at bad
        cases bad
      rw [mapError_ok_iff, startOk] at startedOk
      obtain rfl := Except.ok.inj startedOk
      obtain ⟨⟨proposer, offset⟩, member, step⟩ := exists_mem_of_mapM_error refused
      obtain ⟨offsetLt, entry⟩ := (entryOf proposer offset).mp member
      dsimp only at step
      rcases bind_eq_error step with bad | ⟨_, -, step⟩
      · rw [slotOk offset offsetLt] at bad
        cases bad
      rcases bind_eq_error step with bad | ⟨_, -, step⟩
      · obtain ⟨_, named, -⟩ := mapError_eq_error bad
        refine ⟨offset, offsetLt, proposer, entry, Nat.le_of_not_lt fun inside => ?_⟩
        rw [getValidator_eq_ok_iff.mpr (Array.getElem?_eq_getElem inside)] at named
        cases named
      · cases step
    · -- With the duties, only the dependent root can fail, and it does with code 400.
      rcases bind_eq_error failed with refused | ⟨_, -, failed⟩
      · have := rootCode _ refused
        omega
      · cases failed
  · rintro ⟨offset, offsetLt, proposer, entry, past⟩
    cases dutiesOk : proposerDuties state epoch with
    | error error =>
      refine ⟨error, ?_, proposerDuties_error_code read dutiesOk⟩
      rw [answer, dutiesOk]
      rfl
    | ok duties =>
      -- The duty at the offset reads the validator of the proposer, which fails.
      unfold proposerDuties at dutiesOk
      obtain ⟨proposers, readOk, dutiesOk⟩ := bind_ok_iff.mp dutiesOk
      rw [read] at readOk
      obtain rfl := Except.ok.inj readOk
      obtain ⟨_, -, dutiesOk⟩ := bind_ok_iff.mp dutiesOk
      obtain ⟨_, step⟩ := mapM_ok_of_mem dutiesOk (proposer, offset)
        ((entryOf proposer offset).mpr ⟨offsetLt, entry⟩)
      dsimp only at step
      obtain ⟨_, -, step⟩ := bind_ok_iff.mp step
      obtain ⟨_, named, -⟩ := bind_ok_iff.mp step
      rw [mapError_ok_iff, getValidator_eq_ok_iff, Array.getElem?_eq_none past] at named
      cases named

/-- A proposer answer fails only with the error of an invalid epoch, code 400. -/
theorem dutiesResponse_proposer_error {config : Config}
    {state : BeaconState preset fork} {kind : DutyKind} {epoch : Epoch}
    {indices : List ValidatorIndex} {genesisRoot : Root} {error : ErrorMessage}
    -- It needs a fork from Fulu, where the lookahead names proposers even with no active validator.
    (fulu : .fusaka ≤ fork)
    -- It needs one of the two proposer answers.
    (version : kind = .proposerV1 ∨ kind = .proposerV2)
    -- The slots of the epoch fit in 64 bits.
    (slotsFit : (epoch.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64)
    -- The slot of the state plus the length of the buffer of roots is at most `2^64`.
    (room : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat ≤ 2 ^ 64)
    -- The lookahead names only validators of the state.
    (known : ∀ proposer ∈ state.proposerLookahead fulu,
      proposer.toNat < state.validators.data.size)
    -- The proposer answer at the epoch fails with `error`.
    (failed : dutiesResponse config state kind epoch indices genesisRoot = .error error) :
    -- The error is that of an invalid epoch.
    error = invalidEpoch epoch := by
  by_cases served : kind = .proposerV1 ∧ epoch = getCurrentEpoch state ∨
      kind = .proposerV2 ∧ (getCurrentEpoch state).toNat ≤ epoch.toNat ∧
        epoch.toNat ≤ (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat
  · obtain ⟨lag, answer, read, startFits⟩ := dutiesResponse_proposer_lag_exists (config := config)
      (indices := indices) (genesisRoot := genesisRoot) fulu served slotsFit
    rw [answer] at failed
    rcases bind_eq_error failed with refused | ⟨_, -, failed⟩
    · -- The duties fail only with code 500, which a lookahead of validators of the state excludes.
      obtain ⟨_, -, proposer, entry, past⟩ := (dutiesResponse_proposer_internal_iff
        (config := config) (indices := indices) (genesisRoot := genesisRoot) fulu served slotsFit
        room).mp ⟨error, by rw [answer, refused]; rfl, proposerDuties_error_code read refused⟩
      have inside := known proposer (Vector.mem_of_getElem? entry)
      omega
    -- With the duties, only the dependent root can fail, with the error of an invalid epoch.
    rcases bind_eq_error failed with refused | ⟨_, -, failed⟩
    · exact dependentRoot_error (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
        startFits) room refused
    · cases failed
  -- The answer refuses any other epoch with the error of an invalid epoch.
  rcases version with rfl | rfl
  · have other : epoch ≠ getCurrentEpoch state := fun same => served (.inl ⟨rfl, same⟩)
    rw [dutiesResponse_proposer_not_current (.inl rfl) other] at failed
    cases failed
    rfl
  · have outside : epoch.toNat < (getCurrentEpoch state).toNat ∨
        (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < epoch.toNat := by
      by_cases low : epoch.toNat < (getCurrentEpoch state).toNat
      · exact .inl low
      · exact .inr (Nat.lt_of_not_le fun high => served (.inr ⟨rfl, Nat.le_of_not_lt low, high⟩))
    rw [dutiesResponse_proposer_outside outside] at failed
    cases failed
    rfl

/-- A proposer answer fails only with code 400. -/
theorem dutiesResponse_proposer_error_code {config : Config}
    {state : BeaconState preset fork} {kind : DutyKind} {epoch : Epoch}
    {indices : List ValidatorIndex} {genesisRoot : Root} {error : ErrorMessage}
    -- It needs a fork from Fulu, where the answers read the proposers from the lookahead.
    (fulu : .fusaka ≤ fork)
    -- It needs one of the two proposer answers.
    (version : kind = .proposerV1 ∨ kind = .proposerV2)
    -- The slots of the epoch fit in 64 bits.
    (slotsFit : (epoch.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64)
    -- The slot of the state plus the length of the buffer of roots is at most `2^64`.
    (room : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat ≤ 2 ^ 64)
    -- The lookahead names only validators of the state.
    (known : ∀ proposer ∈ state.proposerLookahead fulu,
      proposer.toNat < state.validators.data.size)
    -- The proposer answer at the epoch fails with `error`.
    (failed : dutiesResponse config state kind epoch indices genesisRoot = .error error) :
    -- The error has code 400.
    error.code = 400 := by
  rw [dutiesResponse_proposer_error fulu version slotsFit room known failed]
  rfl

/-- The epoch check passes only an epoch at most the next one, whose seed the mixes still hold. -/
private theorem checkDutyEpoch_bounds {state : BeaconState preset fork} {epoch : Epoch}
    (passed : checkDutyEpoch state epoch = .ok ()) :
    epoch.toNat ≤ (getCurrentEpoch state).toNat + 1 ∧
      (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
        epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat := by
  refine ⟨Nat.le_of_not_lt fun far => ?_, Nat.lt_of_not_le fun gone => ?_⟩
  · rw [checkDutyEpoch_far far] at passed
    cases passed
  · rw [checkDutyEpoch_seed_gone gone] at passed
    cases passed

/-- The dependent root of an epoch at most the next one fails only with the invalid epoch error.

It needs the slot of the state plus the length of the buffer of roots to be at most `2^64`. -/
private theorem dependentRoot_next_error {state : BeaconState preset fork} {epoch : Epoch}
    {genesisRoot : Root} {error : ErrorMessage}
    (near : epoch.toNat ≤ (getCurrentEpoch state).toNat + 1)
    (room : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat ≤ 2 ^ 64)
    (failed : dependentRoot state 1 epoch genesisRoot = .error error) :
    error = invalidEpoch epoch := by
  -- The epoch before the requested one starts at most at the slot of the state.
  have before := Nat.div_mul_le_self state.slot.toNat preset.SLOTS_PER_EPOCH.toNat
  rw [← getCurrentEpoch_toNat state] at before
  have slotSmall := state.slot.toNat_lt
  refine dependentRoot_error (Nat.lt_of_le_of_lt ?_ (Nat.lt_of_le_of_lt before slotSmall)) room
    failed
  exact Nat.mul_le_mul_right _ (by omega)

/-- An attester duty fails at an index that names no validator, or at its committee assignment. -/
private theorem attesterDuty_error {state : BeaconState preset fork} {epoch : Epoch}
    {index : ValidatorIndex} {error : ErrorMessage}
    (failed : attesterDuty config state epoch index = .error error) :
    (∃ fault, getValidator state index = .error fault) ∧ error = invalidIndex index ∨
      ∃ fault, getCommitteeAssignment config state epoch index = .error fault ∧
        error = dutyError epoch fault := by
  unfold attesterDuty at failed
  rcases bind_eq_error failed with unknown | ⟨_, -, failed⟩
  · obtain ⟨fault, read, rfl⟩ := mapError_eq_error unknown
    exact .inl ⟨⟨fault, read⟩, rfl⟩
  rcases bind_eq_error failed with refused | ⟨assignment, -, failed⟩
  · obtain ⟨fault, assigned, rfl⟩ := mapError_eq_error refused
    exact .inr ⟨fault, assigned, rfl⟩
  · rcases assignment with _ | ⟨_, _, _⟩ <;> cases failed

/-- Attester duties fail at an empty request or at the epoch check.

Past the check, they fail with the error of the duty of a requested index. -/
private theorem attesterDuties_error {state : BeaconState preset fork} {epoch : Epoch}
    {indices : List ValidatorIndex} {error : ErrorMessage}
    (failed : attesterDuties config state epoch indices = .error error) :
    error = emptyIndicesError ∨ error = invalidEpoch epoch ∨
      checkDutyEpoch state epoch = .ok () ∧
        ∃ index ∈ indices, attesterDuty config state epoch index = .error error := by
  unfold attesterDuties at failed
  by_cases empty : indices.isEmpty
  · simp [empty, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at failed
    exact .inl failed.symm
  simp only [empty, Bool.false_eq_true, ↓reduceIte] at failed
  rcases bind_eq_error failed with refused | ⟨⟨⟩, checked, failed⟩
  · rcases checkDutyEpoch_cases state epoch with passed | refusedEq
    · rw [passed] at refused
      cases refused
    · rw [refusedEq] at refused
      cases refused
      exact .inr (.inl rfl)
  rcases bind_eq_error failed with refused | ⟨_, -, failed⟩
  · exact .inr (.inr ⟨checked, exists_mem_of_mapM_error refused⟩)
  · cases failed

/-- An attester answer gets code 500 exactly when a requested committee assignment fails. -/
theorem dutiesResponse_attester_internal_iff {config : Config} {state : BeaconState preset fork}
    {epoch : Epoch} {indices : List ValidatorIndex} {genesisRoot : Root}
    -- Each requested index names a validator of the state.
    (known : ∀ index ∈ indices, ∃ validator, getValidator state index = .ok validator)
    -- The slot of the state plus the length of the buffer of roots is at most `2 ^ 64`.
    (room : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat ≤ 2 ^ 64) :
    -- The attester answer is an error with code 500.
    (∃ error, dutiesResponse config state .attester epoch indices genesisRoot = .error error ∧
        error.code = 500) ↔
      -- Exactly when the epoch is at most the next one.
      epoch.toNat ≤ (getCurrentEpoch state).toNat + 1 ∧
        -- Its seed is still in the mixes of the state.
        (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
          epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat ∧
        -- And the committee assignment of a requested index fails.
        ∃ index ∈ indices, ∃ fault, getCommitteeAssignment config state epoch index =
          .error fault := by
  constructor
  · rintro ⟨error, failed, code⟩
    simp only [dutiesResponse] at failed
    rcases bind_eq_error failed with refused | ⟨_, dutiesOk, failed⟩
    · rcases attesterDuties_error refused with rfl | rfl | ⟨passed, index, member, step⟩
      · simp [emptyIndicesError] at code
      · simp [invalidEpoch] at code
      obtain ⟨near, seeded⟩ := checkDutyEpoch_bounds passed
      rcases attesterDuty_error step with ⟨-, rfl⟩ | ⟨fault, assigned, -⟩
      · simp [invalidIndex] at code
      · exact ⟨near, seeded, index, member, fault, assigned⟩
    -- With the duties, only the dependent root can fail, with code 400.
    rcases bind_eq_error failed with refused | ⟨_, -, failed⟩
    · obtain ⟨passed, -⟩ := attesterDuties_ok dutiesOk
      rw [dependentRoot_next_error (checkDutyEpoch_bounds passed).1 room refused] at code
      simp [invalidEpoch] at code
    · cases failed
  · rintro ⟨near, seeded, index, member, fault, assigned⟩
    obtain ⟨validator, validatorOk⟩ := known index member
    have stepFailed : attesterDuty config state epoch index = .error (dutyError epoch fault) := by
      simp [attesterDuty, requestedValidator, validatorOk, assigned, Except.mapError, bind,
        Except.bind]
    -- The duties fail at a first index, which names a validator, so its assignment fails.
    cases mapped : indices.mapM (attesterDuty config state epoch) with
    | ok found =>
      obtain ⟨_, stepOk⟩ := mapM_ok_of_mem mapped index member
      rw [stepFailed] at stepOk
      cases stepOk
    | error error =>
      obtain ⟨other, otherMember, otherStep⟩ := exists_mem_of_mapM_error mapped
      rcases attesterDuty_error otherStep with ⟨⟨_, unknown⟩, -⟩ | ⟨otherFault, otherAssigned, rfl⟩
      · obtain ⟨_, otherOk⟩ := known other otherMember
        rw [otherOk] at unknown
        cases unknown
      have notEmpty : indices.isEmpty = false :=
        List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem member)
      refine ⟨dutyError epoch otherFault, ?_, ?_⟩
      · simp [dutiesResponse, attesterDuties, notEmpty, checkDutyEpoch_ok near seeded, mapped,
          bind, Except.bind]
      · rcases getCommitteeAssignment_error otherAssigned with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨far, -⟩
        · rfl
        · rfl
        · omega

/-- Each refusal of the attester answer is one of three errors, all with code 400. -/
theorem dutiesResponse_attester_error {config : Config} (valid : config.CommitteeCountsValid preset)
    {state : BeaconState preset fork}
    {epoch : Epoch} {indices : List ValidatorIndex} {genesisRoot : Root} {error : ErrorMessage}
    -- The first slot after the epoch fits in 64 bits.
    (slotsFit : (epoch.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The epoch plus the length of the history of mixes fits as well.
    (seedRoom : epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    -- The slot of the state plus the length of the buffer of roots is at most `2^64`.
    (room : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat ≤ 2 ^ 64)
    -- It needs at most `2^40` validators in the registry.
    (few : state.validators.data.size ≤ 2 ^ 40)
    -- One more than their number times a bound on the committees of an epoch is below `2^64`.
    -- The bound is one more than the most committees of a slot, times the slots of an epoch.
    (committeeRoom : (state.validators.data.size + 1) *
      ((maxCommitteesPerSlot preset fork).toNat + 1) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The shuffle has at most 256 rounds.
    --
    -- Each round number is one byte: Phase 0 beacon chain specification, §Helpers, Misc.
    (rounds : preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256)
    -- The attester answer at the epoch fails with `error`.
    (failed : dutiesResponse config state .attester epoch indices genesisRoot = .error error) :
    -- The error is that of an empty request.
    error = emptyIndicesError ∨ error = invalidEpoch epoch ∨
      -- Or it is that of an invalid index, for one of the requested indices.
      ∃ index ∈ indices, error = invalidIndex index := by
  simp only [dutiesResponse] at failed
  rcases bind_eq_error failed with refused | ⟨_, dutiesOk, failed⟩
  · rcases attesterDuties_error refused with rfl | rfl | ⟨passed, index, member, step⟩
    · exact .inl rfl
    · exact .inr (.inl rfl)
    obtain ⟨near, seeded⟩ := checkDutyEpoch_bounds passed
    rcases attesterDuty_error step with ⟨-, rfl⟩ | ⟨fault, assigned, -⟩
    · exact .inr (.inr ⟨index, member, rfl⟩)
    -- The check leaves a seed lookahead shorter than the history, and a next epoch that fits.
    obtain ⟨_, assignedOk⟩ := getCommitteeAssignment_exists valid (validatorIndex := index)
      (by omega) near slotsFit seedRoom (by omega) few committeeRoom rounds
    rw [assignedOk] at assigned
    cases assigned
  rcases bind_eq_error failed with refused | ⟨_, -, failed⟩
  · obtain ⟨passed, -⟩ := attesterDuties_ok dutiesOk
    exact .inr (.inl (dependentRoot_next_error (checkDutyEpoch_bounds passed).1 room refused))
  · cases failed

/-- An attester answer fails only with code 400.

The committee counts of the configuration must be valid, though only PQ reads them. -/
theorem dutiesResponse_attester_error_code {config : Config}
    (valid : config.CommitteeCountsValid preset) {state : BeaconState preset fork}
    {epoch : Epoch} {indices : List ValidatorIndex} {genesisRoot : Root} {error : ErrorMessage}
    -- The first slot after the epoch fits in 64 bits.
    (slotsFit : (epoch.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The epoch plus the length of the history of mixes fits as well.
    (seedRoom : epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    -- The slot of the state plus the length of the buffer of roots is at most `2^64`.
    (room : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat ≤ 2 ^ 64)
    -- It needs at most `2^40` validators in the registry.
    (few : state.validators.data.size ≤ 2 ^ 40)
    -- One more than their number times a bound on the committees of an epoch is below `2^64`.
    -- The bound is one more than the most committees of a slot, times the slots of an epoch.
    (committeeRoom : (state.validators.data.size + 1) *
      ((maxCommitteesPerSlot preset fork).toNat + 1) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The shuffle has at most 256 rounds.
    --
    -- Each round number is one byte: Phase 0 beacon chain specification, §Helpers, Misc.
    (rounds : preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256)
    -- The attester answer at the epoch fails with `error`.
    (failed : dutiesResponse config state .attester epoch indices genesisRoot = .error error) :
    -- The error has code 400.
    error.code = 400 := by
  rcases dutiesResponse_attester_error valid slotsFit seedRoom room few committeeRoom rounds
    failed with
    rfl | rfl | ⟨_, -, rfl⟩ <;> rfl

/-- From Gloas, PTC duties that succeed come from an epoch at most the next one. -/
private theorem ptcDuties_ok_near {config : Config} {state : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {epoch : Epoch} {indices : List ValidatorIndex}
    {duties : List PtcDuty} (computed : ptcDuties config state gloas epoch indices = .ok duties) :
    epoch.toNat ≤ (getCurrentEpoch state).toNat + 1 := by
  rw [ptcDuties_eq] at computed
  split at computed
  · cases computed
  split at computed
  · rename_i window
    exact window.2.1
  · cases computed

/-- A PTC answer that computes its duties has an epoch whose first slot fits in 64 bits.

Each requested index has an assignment, which reads the slots of the epoch. -/
private theorem ptcDuties_ok_fits {config : Config} {state : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {epoch : Epoch} {indices : List ValidatorIndex}
    {duties : List PtcDuty} (computed : ptcDuties config state gloas epoch indices = .ok duties) :
    epoch.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 := by
  rw [ptcDuties_eq] at computed
  split at computed
  · cases computed
  rename_i nonempty
  split at computed
  · split at computed
    · obtain ⟨index, member⟩ := List.exists_mem_of_ne_nil indices nonempty
      obtain ⟨all, mapped, -⟩ := map_ok_iff.mp computed
      obtain ⟨duty, step⟩ := mapM_ok_of_mem mapped index member
      unfold ptcDuty at step
      obtain ⟨_, -, step⟩ := bind_ok_iff.mp step
      obtain ⟨assignment, assigned, -⟩ := bind_ok_iff.mp step
      have read := mapError_ok_iff.mp assigned
      unfold getPtcAssignment at read
      obtain ⟨_, -, read⟩ := bind_ok_iff.mp read
      dsimp only at read
      split at read
      · obtain ⟨slots, sliced, -⟩ := bind_ok_iff.mp read
        have := (epochSlots_eq_ok_iff.mp (mapError_ok_iff.mp sliced)).1
        omega
      · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at read
    · cases computed
  · cases computed

/-- The dependent root of a PTC answer that computed its duties fails only with code 400. -/
private theorem dependentRoot_ptc_error {config : Config} {state : BeaconState preset fork}
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork} {epoch : Epoch} {indices : List ValidatorIndex}
    {duties : List PtcDuty} {genesisRoot : Root} {error : ErrorMessage}
    -- The PTC duties of the requested validators in the epoch are computed.
    (computed : ptcDuties config state gloas epoch indices = .ok duties)
    -- The slot of the state plus the length of the buffer of roots is at most `2 ^ 64`.
    (room : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat ≤ 2 ^ 64)
    -- The dependent root fails, at lag 0 at the Gloas fork epoch and at lag 1 at any other.
    (failed : dependentRoot state (if epoch = config.GLOAS_FORK_EPOCH then 0 else 1) epoch
      genesisRoot = .error error) :
    -- The error is that of an invalid epoch.
    error = invalidEpoch epoch := by
  split at failed
  · exact dependentRoot_error (by simpa using ptcDuties_ok_fits computed) room failed
  · exact dependentRoot_next_error (ptcDuties_ok_near computed) room failed

/-- A PTC duty fails at an index that names no validator, or at its PTC assignment. -/
private theorem ptcDuty_error {config : Config} {state : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {epoch : Epoch} {index : ValidatorIndex} {error : ErrorMessage}
    (failed : ptcDuty config state gloas epoch index = .error error) :
    (∃ fault, getValidator state index = .error fault) ∧ error = invalidIndex index ∨
      ∃ fault, getPtcAssignment config state gloas epoch index = .error fault ∧
        error = dutyError epoch fault := by
  unfold ptcDuty at failed
  rcases bind_eq_error failed with unknown | ⟨_, -, failed⟩
  · obtain ⟨fault, read, rfl⟩ := mapError_eq_error unknown
    exact .inl ⟨⟨fault, read⟩, rfl⟩
  rcases bind_eq_error failed with refused | ⟨slot, -, failed⟩
  · obtain ⟨fault, assigned, rfl⟩ := mapError_eq_error refused
    exact .inr ⟨fault, assigned, rfl⟩
  · rcases slot with _ | _ <;> cases failed

/-- From Gloas, PTC duties fail at an empty request, at the epoch window or at a repeated index. -/
private theorem ptcDuties_error {config : Config} {state : BeaconState preset fork}
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork} {epoch : Epoch} {indices : List ValidatorIndex}
    -- The PTC duties of the requested validators in the epoch fail.
    {error : ErrorMessage} (failed : ptcDuties config state gloas epoch indices = .error error) :
    -- The error is that of an empty request, or that of an invalid epoch.
    error = emptyIndicesError ∨ error = invalidEpoch epoch ∨
      -- Or it is the error of a repeated index.
      error = { code := 400, message := "Repeated validator index" } ∨
      -- Or the epoch is from the previous epoch to the next one.
      ((getCurrentEpoch state).toNat ≤ epoch.toNat + 1 ∧
        epoch.toNat ≤ (getCurrentEpoch state).toNat + 1 ∧
        -- It is not before the Gloas fork epoch.
        config.GLOAS_FORK_EPOCH.toNat ≤ epoch.toNat ∧
        -- Its seed is still in the mixes of the state.
        (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
          epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) ∧
        -- No index repeats.
        indices.Nodup ∧
        -- And the error is that of the duty of a requested index.
        ∃ index ∈ indices, ptcDuty config state gloas epoch index = .error error := by
  rw [ptcDuties_eq] at failed
  split at failed
  · cases failed
    exact .inl rfl
  split at failed
  · rename_i window
    split at failed
    · rename_i distinct
      cases mapped : indices.mapM (ptcDuty config state gloas epoch) with
      | ok found =>
        rw [mapped] at failed
        cases failed
      | error refused =>
        rw [mapped] at failed
        cases failed
        exact .inr (.inr (.inr ⟨window, distinct, exists_mem_of_mapM_error mapped⟩))
    · cases failed
      exact .inr (.inr (.inl rfl))
  · cases failed
    exact .inr (.inl rfl)

/-- A PTC answer gets code 500 exactly when a requested PTC assignment fails. -/
theorem dutiesResponse_ptc_internal_iff {config : Config} {state : BeaconState preset fork}
    {epoch : Epoch} {indices : List ValidatorIndex} {genesisRoot : Root}
    -- It needs a fork from Gloas.
    (gloas : .glamsterdam ≤ fork)
    -- Each requested index names a validator of the state.
    (known : ∀ index ∈ indices, ∃ validator, getValidator state index = .ok validator)
    -- The slot of the state plus the length of the buffer of roots is at most `2^64`.
    (room : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat ≤ 2 ^ 64) :
    -- The PTC answer at the epoch fails with an error.
    (∃ error, dutiesResponse config state .ptc epoch indices genesisRoot = .error error ∧
        -- That error has code 500.
        error.code = 500) ↔
      -- That holds exactly when the epoch is from the previous epoch to the next one.
      ((getCurrentEpoch state).toNat ≤ epoch.toNat + 1 ∧
        epoch.toNat ≤ (getCurrentEpoch state).toNat + 1 ∧
        -- It is not before the Gloas fork epoch.
        config.GLOAS_FORK_EPOCH.toNat ≤ epoch.toNat ∧
        -- Its seed is still in the mixes of the state.
        (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
          epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) ∧
        -- No index repeats.
        indices.Nodup ∧
        -- The epoch is at most the last epoch of the seed lookahead.
        epoch.toNat ≤ (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat ∧
        -- The PTC assignment of some requested index fails.
        ∃ index ∈ indices, ∃ fault,
          getPtcAssignment config state gloas epoch index = .error fault := by
  constructor
  · rintro ⟨error, failed, code⟩
    simp only [dutiesResponse, gloas, ↓reduceDIte] at failed
    rcases bind_eq_error failed with refused | ⟨_, dutiesOk, failed⟩
    · rcases ptcDuties_error refused with rfl | rfl | rfl | ⟨window, distinct, index, member, step⟩
      · simp [emptyIndicesError] at code
      · simp [invalidEpoch] at code
      · simp at code
      rcases ptcDuty_error step with ⟨-, rfl⟩ | ⟨fault, assigned, rfl⟩
      · simp [invalidIndex] at code
      -- Past the seed lookahead, the assignment fails with the error of an invalid epoch.
      refine ⟨window, distinct, Nat.le_of_not_lt fun late => ?_, index, member, fault, assigned⟩
      rw [getPtcAssignment_too_far late] at assigned
      cases assigned
      simp [dutyError, invalidEpoch] at code
    rcases bind_eq_error failed with refused | ⟨_, -, failed⟩
    · rw [dependentRoot_ptc_error dutiesOk room refused] at code
      simp [invalidEpoch] at code
    · cases failed
  · rintro ⟨window, distinct, served, index, member, fault, assigned⟩
    obtain ⟨validator, validatorOk⟩ := known index member
    have stepFailed : ptcDuty config state gloas epoch index = .error (dutyError epoch fault) := by
      simp [ptcDuty, requestedValidator, validatorOk, assigned, Except.mapError, bind,
        Except.bind]
    -- The duties fail at a first index, which names a validator, so its assignment fails.
    cases mapped : indices.mapM (ptcDuty config state gloas epoch) with
    | ok found =>
      obtain ⟨_, stepOk⟩ := mapM_ok_of_mem mapped index member
      rw [stepFailed] at stepOk
      cases stepOk
    | error error =>
      obtain ⟨other, otherMember, otherStep⟩ := exists_mem_of_mapM_error mapped
      rcases ptcDuty_error otherStep with ⟨⟨_, unknown⟩, -⟩ | ⟨otherFault, otherAssigned, rfl⟩
      · obtain ⟨_, otherOk⟩ := known other otherMember
        rw [otherOk] at unknown
        cases unknown
      have refused : ptcDuties config state gloas epoch indices =
          .error (dutyError epoch otherFault) := by
        rw [ptcDuties_eq, ite_eq_right (List.ne_nil_of_mem member), ite_eq_left window,
          ite_eq_left distinct, mapped]
        rfl
      refine ⟨dutyError epoch otherFault,
        by simp [dutiesResponse, gloas, refused, bind, Except.bind], ?_⟩
      rcases getPtcAssignment_error otherAssigned with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨late, -⟩
      · rfl
      · rfl
      · omega

/-- Each refusal of the PTC answer is one of five errors, all with code 400. -/
theorem dutiesResponse_ptc_error {config : Config} {state : BeaconState preset fork}
    {epoch : Epoch} {indices : List ValidatorIndex} {genesisRoot : Root} {error : ErrorMessage}
    -- The last epoch of the seed lookahead fits in 64 bits.
    (fits : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    -- The length of the window fits in 64 bits.
    (windowFits :
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The first slot after the epoch fits as well.
    (slotsFit : (epoch.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The slot of the state plus the length of the buffer of roots is at most `2^64`.
    (room : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat ≤ 2 ^ 64)
    -- The PTC answer at the epoch fails with `error`.
    (failed : dutiesResponse config state .ptc epoch indices genesisRoot = .error error) :
    -- The error is that of a state before Gloas.
    error = beforeForkError "PTC duties" .glamsterdam ∨
      -- Or it is that of an empty request.
      error = emptyIndicesError ∨
      -- Or it is that of an invalid epoch.
      error = invalidEpoch epoch ∨
      -- Or it is that of a repeated index.
      error = { code := 400, message := "Repeated validator index" } ∨
      -- Or it is that of an invalid index, for one of the requested indices.
      ∃ index ∈ indices, error = invalidIndex index := by
  by_cases gloas : .glamsterdam ≤ fork
  case neg =>
    rw [dutiesResponse_ptc_of_lt_gloas (Nat.lt_of_not_le gloas)] at failed
    cases failed
    exact .inl rfl
  simp only [dutiesResponse, gloas, ↓reduceDIte] at failed
  rcases bind_eq_error failed with refused | ⟨_, dutiesOk, failed⟩
  · rcases ptcDuties_error refused with rfl | rfl | rfl | ⟨window, -, index, member, step⟩
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr (.inl rfl)))
    rcases ptcDuty_error step with ⟨-, rfl⟩ | ⟨fault, assigned, rfl⟩
    · exact .inr (.inr (.inr (.inr ⟨index, member, rfl⟩)))
    obtain ⟨recent, -, forkLe, -⟩ := window
    -- Past the seed lookahead, the answer gets the error of an invalid epoch.
    by_cases late : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < epoch.toNat
    · rw [getPtcAssignment_too_far late] at assigned
      cases assigned
      exact .inr (.inr (.inl rfl))
    · obtain ⟨_, assignedOk⟩ := getPtcAssignment_exists (config := config) (gloas := gloas)
        (validatorIndex := index) (UInt64.le_iff_toNat_le.mpr forkLe) recent
        (Nat.le_of_not_lt late) fits windowFits slotsFit
      rw [assignedOk] at assigned
      cases assigned
  rcases bind_eq_error failed with refused | ⟨_, -, failed⟩
  · exact .inr (.inr (.inl (dependentRoot_ptc_error dutiesOk room refused)))
  · cases failed

/-- A PTC answer fails only with code 400. -/
theorem dutiesResponse_ptc_error_code {config : Config} {state : BeaconState preset fork}
    {epoch : Epoch} {indices : List ValidatorIndex} {genesisRoot : Root} {error : ErrorMessage}
    -- The last epoch of the seed lookahead fits in 64 bits.
    (fits : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    -- The length of the window fits in 64 bits.
    (windowFits :
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The first slot after the epoch fits as well.
    (slotsFit : (epoch.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The slot of the state plus the length of the buffer of roots is at most `2^64`.
    (room : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat ≤ 2 ^ 64)
    -- The PTC answer at the epoch fails with `error`.
    (failed : dutiesResponse config state .ptc epoch indices genesisRoot = .error error) :
    -- The error has code 400.
    error.code = 400 := by
  rcases dutiesResponse_ptc_error fits windowFits slotsFit room failed with
    rfl | rfl | rfl | rfl | ⟨_, -, rfl⟩ <;> rfl

end EthLib.Consensus.BeaconApi
