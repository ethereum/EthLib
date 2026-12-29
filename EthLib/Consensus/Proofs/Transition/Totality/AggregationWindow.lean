module

public import EthLib.Consensus.AggregationCommittee
public import EthLib.Consensus.Proofs.Transition.Totality.PtcWindow
import EthLib.Consensus.Proofs.AggregationCommittee

/-!
# Proofs: the window of aggregation committees moves at PQ

From PQ the epoch moves the window of aggregation committees by one epoch.

Each beacon committee of the new epoch draws its aggregation committee by effective balance.

A run assumes that each draw ends, as it does for the payload timeliness committees.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config}

/-- The draws of the aggregation committees of an epoch end, at the seed of that epoch.

Each beacon committee of each slot of the epoch draws up to four members by effective balance.

While a remaining member has a positive balance, each draw ends with high probability.

That is a bound in the random oracle model, not a fact about the hash, so a run assumes the end. -/
def AggregationDrawsEnd (config : Config) (state : BeaconState preset fork) (epoch : Epoch) :
    Prop :=
  -- The seed and the shuffle of the epoch are those that its committees read.
  ∀ epochSeed, getSeed state epoch DOMAIN_SELECTION_PROOF = .ok epochSeed →
    ∀ shuffled, attesterShuffle state epoch =
        .ok ((getActiveValidatorIndices state epoch).toArray, shuffled) →
      -- Each beacon committee of a slot of the epoch draws its aggregation committee.
      ∀ slot, computeEpochAtSlot preset slot = epoch →
        ∀ index < (getCommitteeCountPerSlot config state epoch).toNat, ∀ committee,
          beaconCommitteeOf preset slot index.toUInt64 (getCommitteeCountPerSlot config state epoch)
              (getActiveValidatorIndices state epoch).toArray shuffled = .ok committee →
            ∃ aggregation, computeAggregationCommitteeOf state
              (aggregationCommitteeSeed epochSeed slot index.toUInt64) committee = .ok aggregation

/-- The aggregation committees of a slot are drawn under bounds on the state.

The draws of the epoch of the slot must end.

The registry holds at most `2^40` validators. -/
theorem computeAggregationCommittees_ok (valid : config.CommitteeCountsValid preset)
    {state : BeaconState preset fork} {slot : Slot}
    -- The epoch of the slot plus the length of the history of mixes stays below `2^64`.
    (seedRoom : (computeEpochAtSlot preset slot).toNat +
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    -- The seed lookahead is shorter than that history.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- An epoch has at least one slot.
    (perEpoch : preset.SLOTS_PER_EPOCH ≠ 0)
    (ends : AggregationDrawsEnd config state (computeEpochAtSlot preset slot))
    (few : state.validators.data.size ≤ 2 ^ 40)
    -- The shuffle has at most 256 rounds.
    (rounds : preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256)
    -- Let `n` be the number of validators and `c` the most committees of a slot.
    --
    -- Then `(n + 1) * (c + 1) * SLOTS_PER_EPOCH` is below `2^64`.
    (committeeRoom : (state.validators.data.size + 1) *
      ((maxCommitteesPerSlot preset fork).toNat + 1) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64) :
    ∃ committees, computeAggregationCommittees config state slot = .ok committees := by
  have epochPos : 0 < preset.SLOTS_PER_EPOCH.toNat := by
    refine Nat.pos_of_ne_zero fun zero => perEpoch ?_
    exact UInt64.toNat_inj.mp zero
  obtain ⟨countFits, activeFits⟩ := committeeCount_fits valid (state := state)
    (computeEpochAtSlot preset slot) committeeRoom
  obtain ⟨seed, seedOk⟩ := getSeed_ok (state := state) (epoch := computeEpochAtSlot preset slot)
    DOMAIN_SELECTION_PROOF seedRoom lookahead
  obtain ⟨shuffled, shuffleOk⟩ := attesterShuffle_ok_of_le (state := state)
    (epoch := computeEpochAtSlot preset slot) seedRoom lookahead few rounds
  -- Each beacon committee of the slot is cut, then draws its aggregation committee.
  obtain ⟨committees, committeesOk⟩ := mapM_exists_ok
    (f := fun index => (do
      let committee ← beaconCommitteeOf preset slot index.toUInt64
        (getCommitteeCountPerSlot config state (computeEpochAtSlot preset slot))
        (getActiveValidatorIndices state (computeEpochAtSlot preset slot)).toArray shuffled
      computeAggregationCommitteeOf state (aggregationCommitteeSeed seed slot index.toUInt64)
        committee : Except AccessorError AggregationCommittee))
    (xs := List.range
      (getCommitteeCountPerSlot config state (computeEpochAtSlot preset slot)).toNat)
    fun index member => by
      have lt := List.mem_range.mp member
      obtain ⟨committee, cutOk⟩ := beaconCommitteeOf_ok_of_lt (slot := slot)
        (index := index.toUInt64)
        (active := (getActiveValidatorIndices state (computeEpochAtSlot preset slot)).toArray)
        (shuffled := shuffled) epochPos countFits
        (by simpa only [List.size_toArray] using activeFits) (Base.Uint64.toUInt64_lt_of_lt lt)
        (inBounds_of_attesterShuffle shuffleOk)
      obtain ⟨aggregation, drawn⟩ := ends seed seedOk shuffled shuffleOk slot rfl index lt
        committee cutOk
      refine ⟨aggregation, ?_⟩
      simp only [bind, Except.bind]
      rw [cutOk]
      exact drawn
  unfold computeAggregationCommittees aggregationCommitteesAt aggregationInputs
    computeAggregationCommitteesOf
  split
  · exact ⟨_, rfl⟩
  simp only [bind, Except.bind] at committeesOk
  simp only [seedOk, shuffleOk, bind, Except.bind, pure, Except.pure]
  rw [committeesOk]
  exact ⟨_, rfl⟩

/-- From PQ, the move of the window of aggregation committees succeeds under bounds.

The epoch it draws is the one after the seed lookahead, and its draws must end.

The step changes only the window. -/
theorem processAggregationCommitteeWindow_ok (valid : config.CommitteeCountsValid preset)
    (pq : .pq ≤ fork) {state : BeaconState preset fork}
    -- The epoch after the seed lookahead plus the length of the history of mixes is below `2^64`.
    (seedRoom : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 +
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    -- The seed lookahead is shorter than that history.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The first slot of the epoch after it is below `2^64`.
    (slotRoom : ((getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 2) *
      preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    (perEpoch : preset.SLOTS_PER_EPOCH ≠ 0)
    (ends : AggregationDrawsEnd config state
      (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1))
    (few : state.validators.data.size ≤ 2 ^ 40)
    -- The shuffle has at most 256 rounds.
    (rounds : preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256)
    -- Let `n` be the number of validators and `c` the most committees of a slot.
    --
    -- Then `(n + 1) * (c + 1) * SLOTS_PER_EPOCH` is below `2^64`.
    (committeeRoom : (state.validators.data.size + 1) *
      ((maxCommitteesPerSlot preset fork).toNat + 1) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64) :
    ∃ after, processAggregationCommitteeWindow config state pq = .ok after ∧
      after = { state with aggregationCommitteeWindow :=
        fun _ => after.aggregationCommitteeWindow pq } := by
  have one : (1 : UInt64).toNat = 1 := rfl
  have epochPos : 0 < preset.SLOTS_PER_EPOCH.toNat := by
    refine Nat.pos_of_ne_zero fun zero => perEpoch ?_
    exact UInt64.toNat_inj.mp zero
  have firstFits : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64 := by
    omega
  have first := Base.Uint64.toNat_add_of_lt firstFits
  have secondFits : (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD).toNat +
      (1 : UInt64).toNat < 2 ^ 64 := by omega
  have second := Base.Uint64.toNat_add_of_lt secondFits
  have epochNat : (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1).toNat =
      (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 := by omega
  have endFits : (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1).toNat *
      preset.SLOTS_PER_EPOCH.toNat + preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 := by
    rw [epochNat, ← Nat.succ_mul]
    exact slotRoom
  have startFits := endFits.le
  -- The first slot of the new epoch and the end of its slots fit 64 bits.
  have mulFits : (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1).toNat *
      preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 := by omega
  have startNat : ((getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1) *
      preset.SLOTS_PER_EPOCH).toNat =
        (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1).toNat *
          preset.SLOTS_PER_EPOCH.toNat := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt mulFits]
  have endOk := Base.Uint64.addChecked_of_lt
    (a := (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1) * preset.SLOTS_PER_EPOCH)
    (b := preset.SLOTS_PER_EPOCH) (by rw [startNat]; exact endFits)
  unfold processAggregationCommitteeWindow shiftAggregationCommitteeWindow
  rw [shiftCommitteeWindow_eq state _ (aggregationInputs config state)
    (aggregationCommitteesAt config state) (computeAggregationCommittees config state)
    fun _ => rfl]
  simp only [liftArith, Base.Uint64.addChecked_of_lt firstFits,
    Base.Uint64.addChecked_of_lt secondFits, computeStartSlotAtEpoch,
    Base.Uint64.mulChecked_of_lt mulFits, endOk, discard, Functor.mapConst, Function.comp_apply,
    Except.map, pure, Except.pure, bind,
    Except.bind, Except.mapError]
  obtain ⟨fresh, freshOk⟩ : ∃ fresh, (Vector.range preset.SLOTS_PER_EPOCH.toNat).mapM
      (fun offset => (do
        computeAggregationCommittees config state
          (← committeeWindowSlot preset
            (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1) offset) :
        Except AccessorError AggregationCommittees)) = .ok fresh := by
    have each : ∀ offset ∈ (Vector.range preset.SLOTS_PER_EPOCH.toNat).toList, ∃ y,
        (do
          computeAggregationCommittees config state
            (← committeeWindowSlot preset (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1)
              offset) : Except AccessorError AggregationCommittees) = .ok y := by
      intro offset member
      have lt : offset < preset.SLOTS_PER_EPOCH.toNat := by simpa using member
      obtain ⟨slot, slotEq⟩ := committeeWindowSlot_ok epochPos startFits lt
      have epochEq := computeEpochAtSlot_committeeWindowSlot lt slotEq
      obtain ⟨committees, ok⟩ := computeAggregationCommittees_ok valid (state := state)
        (slot := slot) (by rw [epochEq, epochNat]; omega) lookahead perEpoch
        (by rw [epochEq]; exact ends) few rounds committeeRoom
      exact ⟨committees, by simp only [slotEq, bind, Except.bind, ok]⟩
    -- An empty list of committees stands for the outputs past the range.
    have : Inhabited AggregationCommittees := ⟨⟨#[]⟩⟩
    choose! out outOk using each
    refine ⟨Vector.ofFn fun i => out i.val, vector_mapM_eq_ok_iff.mpr fun i hi => ?_⟩
    simpa using outOk i (by simpa using hi)
  simp only [bind, Except.bind] at freshOk
  rw [freshOk]
  exact ⟨_, rfl, rfl⟩

/-- The first window of aggregation committees succeeds under bounds.

The upgrade to PQ computes it.

The committees of the previous epoch are empty, and need no bound.

The window then covers the current epoch and each epoch of the seed lookahead after it.

The draws of each of these epochs must end. -/
theorem initializeAggregationCommitteeWindow_ok (valid : config.CommitteeCountsValid preset)
    {state : BeaconState preset fork}
    -- The last epoch drawn plus the length of the history of mixes stays below `2^64`.
    (seedRoom : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat +
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    -- The seed lookahead is shorter than that history.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The first slot of the epoch after the last one drawn is below `2^64`.
    (slotRoom : ((getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    (perEpoch : preset.SLOTS_PER_EPOCH ≠ 0)
    (ends : ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
      AggregationDrawsEnd config state (getCurrentEpoch state + offset.toUInt64))
    (few : state.validators.data.size ≤ 2 ^ 40)
    -- The shuffle has at most 256 rounds.
    (rounds : preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256)
    -- Let `n` be the number of validators and `c` the most committees of a slot.
    --
    -- Then `(n + 1) * (c + 1) * SLOTS_PER_EPOCH` is below `2^64`.
    (committeeRoom : (state.validators.data.size + 1) *
      ((maxCommitteesPerSlot preset fork).toNat + 1) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64) :
    ∃ window, initializeAggregationCommitteeWindow config state = .ok window := by
  have size : UInt64.size = 2 ^ 64 := rfl
  obtain ⟨entries, ok⟩ := committeeWindowEntries_exists_ok (state := state)
    (⟨#[]⟩ : AggregationCommittees) (computeAggregationCommittees config state) slotRoom.le perEpoch
    fun offset le slot epochEq => by
      have offsetNat : offset.toUInt64.toNat = offset := by
        rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' (by
          have := preset.MIN_SEED_LOOKAHEAD.toNat_lt
          omega)]
      exact computeAggregationCommittees_ok valid (state := state) (slot := slot)
        (by rw [epochEq, Base.Uint64.toNat_add_of_lt (by rw [offsetNat]; omega), offsetNat]; omega)
        lookahead perEpoch (epochEq ▸ ends offset le) few rounds committeeRoom
  -- The committees of a slot from the inputs of its epoch are those computed directly.
  have inner : initializeCommitteeWindow state ⟨#[]⟩ (aggregationInputs config state)
      (aggregationCommitteesAt config state) (.aggregationSlotOutOfRange · state.slot) =
      .ok (Serialization.Ssz.RootedVector.ofVector entries) := by
    rw [initializeCommitteeWindow_eq state _ (aggregationInputs config state)
      (aggregationCommitteesAt config state) _ (computeAggregationCommittees config state)
      fun _ => rfl, ok]
    rfl
  exact ⟨_, initializeAggregationCommitteeWindow_eq_ok_iff_entries.mpr
    ⟨by omega, slotRoom, _, inner, rfl⟩⟩

/-- Every member cut by a beacon committee from an active array belongs to that array. -/
private theorem mem_active_of_beaconCommitteeOf {slot : Slot} {index : CommitteeIndex}
    {perSlot : UInt64} {active : Array ValidatorIndex} {shuffled : Array UInt64}
    {committee : Array ValidatorIndex}
    -- Cutting the committee succeeds.
    (cut : beaconCommitteeOf preset slot index perSlot active shuffled = .ok committee)
    -- The validator belongs to the cut committee.
    {v : ValidatorIndex} (member : v ∈ committee) :
    -- The validator belongs to the active array.
    v ∈ active := by
  simp only [beaconCommitteeOf, bind_ok_iff, liftArith, mapError_ok_iff] at cut
  obtain ⟨position, -, count, -, shufOk⟩ := cut
  obtain ⟨_, _, _, _, -, each⟩ := shuffledCommittee_eq_ok_iff.mp shufOk
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem member
  obtain ⟨pos, -, activeEq⟩ := each i hi
  exact Array.mem_of_getElem? activeEq

/-- A beacon committee cut from an active array has size at most that array. -/
private theorem size_le_of_beaconCommitteeOf {slot : Slot} {index : CommitteeIndex}
    {perSlot : UInt64} {active : Array ValidatorIndex} {shuffled : Array UInt64}
    {committee : Array ValidatorIndex}
    -- An epoch has at least one slot.
    (perEpochPos : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The committee index is within the per-slot count.
    (indexLt : index.toNat < perSlot.toNat)
    -- Cutting the committee succeeds.
    (cut : beaconCommitteeOf preset slot index perSlot active shuffled = .ok committee) :
    -- The cut committee has at most as many members as the active array.
    committee.size ≤ active.size := by
  rw [size_of_beaconCommitteeOf cut, UInt64.toNat_mod]
  refine Nat.le_trans (Nat.sub_le _ _) ?_
  have kLt : slot.toNat % preset.SLOTS_PER_EPOCH.toNat < preset.SLOTS_PER_EPOCH.toNat :=
    Nat.mod_lt _ perEpochPos
  have numLe : slot.toNat % preset.SLOTS_PER_EPOCH.toNat * perSlot.toNat + index.toNat + 1 ≤
      perSlot.toNat * preset.SLOTS_PER_EPOCH.toNat := by
    have h1 : (slot.toNat % preset.SLOTS_PER_EPOCH.toNat + 1) * perSlot.toNat ≤
        preset.SLOTS_PER_EPOCH.toNat * perSlot.toNat :=
      Nat.mul_le_mul_right _ kLt
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm preset.SLOTS_PER_EPOCH.toNat perSlot.toNat] at h1
    omega
  refine Nat.div_le_of_le_mul ?_
  calc active.size * (slot.toNat % preset.SLOTS_PER_EPOCH.toNat * perSlot.toNat + index.toNat + 1)
      ≤ active.size * (perSlot.toNat * preset.SLOTS_PER_EPOCH.toNat) :=
        Nat.mul_le_mul_left _ numLe
    _ = perSlot.toNat * preset.SLOTS_PER_EPOCH.toNat * active.size := Nat.mul_comm _ _

/-- Drawing aggregators terminates when every candidate validator sits at the draw cap. -/
private theorem drawAggregators_ok_of_all_atCap {state : BeaconState preset fork}
    {seed : Bytes32}
    -- The products of the draw fit in 64 bits and the shuffle has at most 256 rounds.
    (fits : DrawFits preset fork) :
    -- For any remaining draw count, partial selection and candidate list.
    ∀ (remaining : Nat) (drawn candidates : Array ValidatorIndex),
      -- Every candidate validator has effective balance equal to the draw cap.
      (∀ index ∈ candidates, ∃ validator, getValidator state index = .ok validator ∧
        validator.effectiveBalance.toNat = drawCap preset fork) →
      -- The candidate list has at most `2^40` entries.
      candidates.size ≤ 2 ^ 40 →
      -- Drawing succeeds.
      ∃ out, drawAggregators state seed remaining drawn candidates = .ok out
  | 0, drawn, _, _, _ => ⟨drawn, rfl⟩
  | remaining + 1, drawn, candidates, allAtCap, few => by
    unfold drawAggregators
    split
    · exact ⟨drawn, rfl⟩
    · rename_i nonEmpty
      have pos : 0 < candidates.size := Nat.pos_of_ne_zero nonEmpty
      have headMem : candidates[0] ∈ candidates := Array.getElem_mem pos
      obtain ⟨pick, pickOk⟩ := computeBalanceWeightedSelection_ok (state := state)
        (indices := candidates) (seed := aggregatorSeed seed drawn.size) (size := 1)
        (shuffleIndices := false) fits
        (fun idx mem => by
          obtain ⟨v, read, eq⟩ := allAtCap idx mem
          exact ⟨v, read, eq.le⟩)
        (by
          obtain ⟨v, read, eq⟩ := allAtCap _ headMem
          exact ⟨candidates[0], headMem, v, read, eq⟩)
        few (by change 1 * candidates.size < 2 ^ 64; omega)
      simp only [pickOk, bind, Except.bind]
      exact drawAggregators_ok_of_all_atCap fits remaining
        (drawn.push (pick[0]'(by decide)))
        (candidates.filter (· != pick[0]'(by decide)))
        (fun idx mem => allAtCap idx (Array.mem_of_mem_filter mem))
        (Nat.le_trans Array.size_filter_le few)

/-- Every aggregation committee draw of an epoch ends when all active validators sit at the cap. -/
theorem AggregationDrawsEnd.of_all_atCap {state : BeaconState preset fork} {epoch : Epoch}
    -- The products of the draw fit in 64 bits and the shuffle has at most 256 rounds.
    (fits : DrawFits preset fork)
    -- An epoch has at least one slot.
    (perEpochPos : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- Every validator active in the epoch has effective balance equal to the draw cap.
    (allAtCap : ∀ validator ∈ state.validators.data, isActiveValidator validator epoch →
      validator.effectiveBalance.toNat = drawCap preset fork)
    -- The registry holds at most `2^40` validators.
    (few : state.validators.data.size ≤ 2 ^ 40) :
    -- The aggregation committee draws of the epoch end.
    AggregationDrawsEnd config state epoch := by
  intro epochSeed _ shuffled _ slot _ index indexLt committee cutOk
  have checked := getActiveValidatorIndicesChecked_of_size_le (state := state) (by omega) epoch
  have activeLe := length_getActiveValidatorIndices_le state epoch
  have commSize : committee.size ≤ 2 ^ 40 := by
    have h1 := size_le_of_beaconCommitteeOf perEpochPos
      (by
        have lt64 : index < 2 ^ 64 :=
          Nat.lt_trans indexLt (getCommitteeCountPerSlot config state epoch).toNat_lt
        rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' lt64]
        exact indexLt) cutOk
    simpa only [List.size_toArray] using h1.trans (activeLe.trans few)
  obtain ⟨out, drawn⟩ := drawAggregators_ok_of_all_atCap (state := state)
    (seed := aggregationCommitteeSeed epochSeed slot index.toUInt64) fits
    AGGREGATORS_PER_COMMITTEE.toNat #[] committee
    (fun idx mem => by
      have inActive : idx ∈ getActiveValidatorIndices state epoch := by
        simpa only [List.mem_toArray] using mem_active_of_beaconCommitteeOf cutOk mem
      obtain ⟨validator, read, active⟩ :=
        (mem_iff_of_getActiveValidatorIndicesChecked_ok checked).mp inActive
      exact ⟨validator, by unfold getValidator; rw [read],
        allAtCap validator (Array.mem_of_getElem? read) active⟩)
    commSize
  exact ⟨⟨out⟩, by unfold computeAggregationCommitteeOf; simp [drawn]⟩

end EthLib.Consensus
