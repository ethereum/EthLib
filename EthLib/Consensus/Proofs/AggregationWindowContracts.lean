module

public import EthLib.Consensus.AggregationCommittee
import EthLib.Base.Proofs.Except
import EthLib.Base.Proofs.MapM
import EthLib.Base.Proofs.Uint64
import EthLib.Consensus.Proofs.AggregationCommittee
import EthLib.Consensus.Proofs.AggregationCommitteeContracts
import EthLib.Consensus.Proofs.PayloadTimeliness

/-!
# Proofs: the contracts of the window of aggregation committees

The window has a place for each slot of the previous, the current and the lookahead epochs.

A slot has a position in it exactly when its epoch is one of those.

The last epoch of the lookahead and the position must then fit 64 bits.

When the window first appears, the previous epoch holds no committee and the others are computed.

At each epoch boundary it drops its first epoch and computes the epoch after the lookahead.

Each move of the window with the epoch keeps the committees of every slot that stays.

[EIP-8530] keeps the aggregation committees in the state.

[EIP-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#aggregation-committees
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz

variable {preset : Preset} {fork : Base.Fork} {config : Config}

/-- The slot at a position of a window of committees, counted from the first slot of an epoch.

It is that many slots after the first slot of the epoch, when that slot and its epoch fit.

The position must fit 64 bits. -/
theorem committeeWindowSlot_eq_ok_iff {firstEpoch : Epoch} {position : Nat} {slot : Slot}
    (small : position < 2 ^ 64) :
    committeeWindowSlot preset firstEpoch position = .ok slot ↔
      firstEpoch.toNat + position / preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 ∧
        (firstEpoch.toNat + position / preset.SLOTS_PER_EPOCH.toNat) *
            preset.SLOTS_PER_EPOCH.toNat + position % preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 ∧
        slot.toNat = (firstEpoch.toNat + position / preset.SLOTS_PER_EPOCH.toNat) *
            preset.SLOTS_PER_EPOCH.toNat + position % preset.SLOTS_PER_EPOCH.toNat := by
  have quotient := toNat_toUInt64
    (Nat.lt_of_le_of_lt (Nat.div_le_self position preset.SLOTS_PER_EPOCH.toNat) small)
  have rest := toNat_toUInt64
    (Nat.lt_of_le_of_lt (Nat.mod_le position preset.SLOTS_PER_EPOCH.toNat) small)
  simp only [committeeWindowSlot, liftArith, mapError_ok_iff, bind_ok_iff, addChecked_ok_iff,
    computeStartSlotAtEpoch, mulChecked_ok_iff, quotient, rest]
  constructor
  · rintro ⟨epoch, ⟨fits, epochNat⟩, start, ⟨-, startNat⟩, slotFits, slotNat⟩
    rw [startNat, epochNat] at slotFits slotNat
    exact ⟨fits, slotFits, slotNat⟩
  · rintro ⟨fits, slotFits, slotNat⟩
    have startFits :
        (firstEpoch.toNat + position / preset.SLOTS_PER_EPOCH.toNat).toUInt64.toNat *
          preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 := by
      rw [toNat_toUInt64 fits]
      exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) slotFits
    refine ⟨_, ⟨fits, toNat_toUInt64 fits⟩, _, ⟨startFits, toNat_toUInt64 startFits⟩, ?_, ?_⟩
    · rw [toNat_toUInt64 startFits, toNat_toUInt64 fits]
      exact slotFits
    · rw [toNat_toUInt64 startFits, toNat_toUInt64 fits]
      exact slotNat

/-- A slot has a position in a window of committees exactly when the window holds its epoch.

A slot of the previous epoch takes its place in its epoch as position.

The current epoch and each epoch of the lookahead follow, one epoch of positions each.

The last epoch of the lookahead and the position must fit in 64 bits. -/
theorem committeeWindowPosition_eq_ok_iff {outOfRange : AccessorError}
    {state : BeaconState preset fork} {slot : Slot} {position : UInt64} :
    committeeWindowPosition outOfRange state slot = .ok position ↔
      ((computeEpochAtSlot preset slot).toNat + 1 = (getCurrentEpoch state).toNat ∧
          position.toNat = slot.toNat % preset.SLOTS_PER_EPOCH.toNat) ∨
        ((getCurrentEpoch state).toNat ≤ (computeEpochAtSlot preset slot).toNat ∧
          (computeEpochAtSlot preset slot).toNat ≤
            (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat ∧
          (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64 ∧
          ((computeEpochAtSlot preset slot).toNat - (getCurrentEpoch state).toNat + 1) *
              preset.SLOTS_PER_EPOCH.toNat + slot.toNat % preset.SLOTS_PER_EPOCH.toNat <
            2 ^ 64 ∧
          position.toNat =
            ((computeEpochAtSlot preset slot).toNat - (getCurrentEpoch state).toNat + 1) *
              preset.SLOTS_PER_EPOCH.toNat + slot.toNat % preset.SLOTS_PER_EPOCH.toNat) := by
  have one : (1 : UInt64).toNat = 1 := rfl
  have restNat : (slot % preset.SLOTS_PER_EPOCH).toNat =
      slot.toNat % preset.SLOTS_PER_EPOCH.toNat := UInt64.toNat_mod _ _
  have stateLt := (getCurrentEpoch state).toNat_lt
  by_cases lt : computeEpochAtSlot preset slot < getCurrentEpoch state
  · -- A slot before the current epoch must be in the epoch just before it.
    have ltNat := UInt64.lt_iff_toNat_lt.mp lt
    have plusOne : (computeEpochAtSlot preset slot + 1).toNat =
        (computeEpochAtSlot preset slot).toNat + 1 := by
      rw [toNat_add_of_lt (by rw [one]; omega), one]
    have next : computeEpochAtSlot preset slot + 1 = getCurrentEpoch state ↔
        (computeEpochAtSlot preset slot).toNat + 1 = (getCurrentEpoch state).toNat := by
      rw [← UInt64.toNat_inj, plusOne]
    constructor
    · intro computed
      have nextU : computeEpochAtSlot preset slot + 1 = getCurrentEpoch state := by
        by_contra no
        simp [committeeWindowPosition, lt, no] at computed
      simp [committeeWindowPosition, lt, nextU] at computed
      have same : slot % preset.SLOTS_PER_EPOCH = position := Except.ok.inj computed
      exact Or.inl ⟨next.mp nextU, by rw [← same, restNat]⟩
    · rintro (⟨previous, positionNat⟩ | ⟨currentLe, -⟩)
      · have nextU := next.mpr previous
        have same : slot % preset.SLOTS_PER_EPOCH = position :=
          UInt64.toNat_inj.mp (by rw [restNat, positionNat])
        simp [committeeWindowPosition, lt, nextU, same]
        rfl
      · omega
  · -- A slot from the current epoch on must be at most in the last epoch of the lookahead.
    have current := UInt64.not_lt.mp lt
    have currentNat := UInt64.le_iff_toNat_le.mp current
    have difference : (computeEpochAtSlot preset slot - getCurrentEpoch state).toNat =
        (computeEpochAtSlot preset slot).toNat - (getCurrentEpoch state).toNat :=
      UInt64.toNat_sub_of_le _ _ current
    constructor
    · intro computed
      simp only [committeeWindowPosition, lt, ↓reduceIte, bind_ok_iff, liftArith,
        mapError_ok_iff, addChecked_ok_iff] at computed
      obtain ⟨last, ⟨fits, lastNat⟩, rest⟩ := computed
      by_cases within : computeEpochAtSlot preset slot ≤ last
      swap
      · simp only [within, ↓reduceIte, bind_ok_iff] at rest
        obtain ⟨_, bad, -⟩ := rest
        cases bad
      simp only [within, ↓reduceIte, bind_ok_iff, mapError_ok_iff, addChecked_ok_iff,
        mulChecked_ok_iff] at rest
      obtain ⟨offset, ⟨plusOne, ⟨-, plusOneNat⟩, -, offsetNat⟩, positionFits, positionNat⟩ := rest
      have withinNat := UInt64.le_iff_toNat_le.mp within
      rw [offsetNat, plusOneNat, difference, one, restNat] at positionFits positionNat
      exact Or.inr ⟨currentNat, by omega, fits, positionFits, positionNat⟩
    · rintro (⟨previous, -⟩ | ⟨-, within, fits, positionFits, positionNat⟩)
      · omega
      have last := toNat_add_of_lt fits
      have lastOk : addChecked (getCurrentEpoch state) preset.MIN_SEED_LOOKAHEAD =
          .ok (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD) :=
        addChecked_ok_iff.mpr ⟨fits, last⟩
      have withinU : computeEpochAtSlot preset slot ≤
          getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD := by
        rw [UInt64.le_iff_toNat_le, last]
        exact within
      have mulFits : ((computeEpochAtSlot preset slot).toNat - (getCurrentEpoch state).toNat + 1) *
          preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 := by omega
      have plusOneFits :
          (computeEpochAtSlot preset slot - getCurrentEpoch state).toNat + (1 : UInt64).toNat <
            2 ^ 64 := by
        rw [difference, one]
        rcases Nat.eq_zero_or_pos preset.SLOTS_PER_EPOCH.toNat with zero | positive
        -- With no slot in an epoch, every slot is in epoch 0.
        · have epochZero : (computeEpochAtSlot preset slot).toNat = 0 := by
            rw [computeEpochAtSlot, UInt64.toNat_div, zero, Nat.div_zero]
          omega
        · exact Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ positive) mulFits
      have plusOneOk := addChecked_ok_iff.mpr ⟨plusOneFits, toNat_add_of_lt plusOneFits⟩
      have plusOneNat :
          (computeEpochAtSlot preset slot - getCurrentEpoch state + 1).toNat =
            (computeEpochAtSlot preset slot).toNat - (getCurrentEpoch state).toNat + 1 := by
        rw [toNat_add_of_lt plusOneFits, difference, one]
      have offsetFits : (computeEpochAtSlot preset slot - getCurrentEpoch state + 1).toNat *
          preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 := by
        rw [plusOneNat]
        exact mulFits
      obtain ⟨offset, offsetOk⟩ : ∃ value, mulChecked
          (computeEpochAtSlot preset slot - getCurrentEpoch state + 1) preset.SLOTS_PER_EPOCH =
            .ok value :=
        ⟨_, by simp only [mulChecked, offsetFits, ↓reduceIte]; rfl⟩
      have offsetNat := (mulChecked_ok_iff.mp offsetOk).2
      rw [plusOneNat] at offsetNat
      have positionOk : addChecked offset (slot % preset.SLOTS_PER_EPOCH) = .ok position :=
        addChecked_ok_iff.mpr ⟨by rw [offsetNat, restNat]; exact positionFits,
          by rw [offsetNat, restNat]; exact positionNat⟩
      simp [committeeWindowPosition, lt, liftArith, lastOk, withinU, plusOneOk, offsetOk,
        positionOk, bind, Except.bind, Except.mapError]

/-- The position of a slot in a window of committees is inside the window.

The window has one epoch of positions for the previous, the current and each lookahead epoch.

An epoch must have at least one slot. -/
theorem committeeWindowPosition_lt {outOfRange : AccessorError}
    {state : BeaconState preset fork} {slot : Slot} {position : UInt64}
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (computed : committeeWindowPosition outOfRange state slot = .ok position) :
    position.toNat < (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat := by
  have restLt := Nat.mod_lt slot.toNat positive
  rcases committeeWindowPosition_eq_ok_iff.mp computed with
    ⟨-, positionNat⟩ | ⟨currentLe, lookahead, -, -, positionNat⟩
  · have big : preset.SLOTS_PER_EPOCH.toNat ≤
        (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    omega
  · have spread : ((computeEpochAtSlot preset slot).toNat - (getCurrentEpoch state).toNat + 1) *
        preset.SLOTS_PER_EPOCH.toNat + preset.SLOTS_PER_EPOCH.toNat ≤
        (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    omega

/-- The aggregation committee that a window gives for a slot and an index.

It is the entry at the index, among the committees at the position of the slot. -/
theorem windowAggregationCommittee_eq_ok_iff {window : AggregationCommitteeWindow preset}
    {state : BeaconState preset fork} {slot : Slot} {index : CommitteeIndex}
    {committee : AggregationCommittee} :
    windowAggregationCommittee window state slot index = .ok committee ↔
      ∃ position,
        committeeWindowPosition (.aggregationSlotOutOfRange slot state.slot) state slot =
          .ok position ∧
        ∃ committees, window[position.toNat]? = some committees ∧
          committees.data[index.toNat]? = some committee := by
  simp only [windowAggregationCommittee, bind_ok_iff]
  refine exists_congr fun position => and_congr_right fun _ => ?_
  cases found : window[position.toNat]? with
  | none => simp [throw, throwThe, MonadExceptOf.throw]
  | some committees => simp [aggregationCommitteeAt_eq_ok_iff]

/-- From PQ, the aggregation committee of a slot and an index, read from the window of the state.

It is the entry at the index, among the committees at the position of the slot. -/
theorem getAggregationCommittee_eq_ok_iff {state : BeaconState preset fork} (pq : .pq ≤ fork)
    {slot : Slot} {index : CommitteeIndex} {committee : AggregationCommittee} :
    getAggregationCommittee state pq slot index = .ok committee ↔
      ∃ position,
        committeeWindowPosition (.aggregationSlotOutOfRange slot state.slot) state slot =
          .ok position ∧
        ∃ committees, (state.aggregationCommitteeWindow pq)[position.toNat]? = some committees ∧
          committees.data[index.toNat]? = some committee :=
  windowAggregationCommittee_eq_ok_iff

private theorem addChecked_error {a b : UInt64} {error : ArithError}
    (failed : addChecked a b = .error error) : error = .overflow := by
  unfold addChecked at failed
  split at failed
  · cases failed
  · exact (Except.error.inj failed).symm

private theorem mulChecked_error {a b : UInt64} {error : ArithError}
    (failed : mulChecked a b = .error error) : error = .overflow := by
  unfold mulChecked at failed
  split at failed
  · cases failed
  · exact (Except.error.inj failed).symm

/-- A position error comes from a slot outside the window or from checked arithmetic. -/
private theorem aggregationWindowPosition_error {state : BeaconState preset fork} {slot : Slot}
    {error : AccessorError}
    (failed : committeeWindowPosition (.aggregationSlotOutOfRange slot state.slot) state slot =
      .error error) :
    (error = .aggregationSlotOutOfRange slot state.slot ∧
      ((computeEpochAtSlot preset slot).toNat + 1 < (getCurrentEpoch state).toNat ∨
        (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat <
          (computeEpochAtSlot preset slot).toNat)) ∨
    (error = .arith .overflow ∧ getCurrentEpoch state ≤ computeEpochAtSlot preset slot) := by
  by_cases before : computeEpochAtSlot preset slot < getCurrentEpoch state
  · have beforeNat := UInt64.lt_iff_toNat_lt.mp before
    have currentFits := (getCurrentEpoch state).toNat_lt
    have one : (1 : UInt64).toNat = 1 := rfl
    have nextNat : (computeEpochAtSlot preset slot + 1).toNat =
        (computeEpochAtSlot preset slot).toNat + 1 := by
      rw [toNat_add_of_lt (by rw [one]; omega), one]
    by_cases previous : computeEpochAtSlot preset slot + 1 = getCurrentEpoch state
    · simp only [committeeWindowPosition, before, previous, ↓reduceIte] at failed
      cases failed
    · simp only [committeeWindowPosition, before, previous, ↓reduceIte] at failed
      rw [← UInt64.toNat_inj, nextNat] at previous
      exact Or.inl ⟨(Except.error.inj failed).symm, Or.inl (by omega)⟩
  · have current := UInt64.not_lt.mp before
    cases last : addChecked (getCurrentEpoch state) preset.MIN_SEED_LOOKAHEAD with
    | error cause =>
      simp only [committeeWindowPosition, before, liftArith, last, Except.mapError,
        bind, Except.bind, ↓reduceIte] at failed
      exact Or.inr ⟨(Except.error.inj failed).symm.trans
        (congrArg AccessorError.arith (addChecked_error last)), current⟩
    | ok bound =>
      by_cases within : computeEpochAtSlot preset slot ≤ bound
      · cases spread : addChecked (computeEpochAtSlot preset slot - getCurrentEpoch state) 1 with
        | error cause =>
          simp only [committeeWindowPosition, before, liftArith, last, within, spread,
            Except.mapError, bind, Except.bind, ↓reduceIte] at failed
          exact Or.inr ⟨(Except.error.inj failed).symm.trans
            (congrArg AccessorError.arith (addChecked_error spread)), current⟩
        | ok epochs =>
          cases product : mulChecked epochs preset.SLOTS_PER_EPOCH with
          | error cause =>
            simp only [committeeWindowPosition, before, liftArith, last, within, spread, product,
              Except.mapError, bind, Except.bind, ↓reduceIte] at failed
            exact Or.inr ⟨(Except.error.inj failed).symm.trans
              (congrArg AccessorError.arith (mulChecked_error product)), current⟩
          | ok offset =>
            cases sum : addChecked offset (slot % preset.SLOTS_PER_EPOCH) with
            | error cause =>
              simp only [committeeWindowPosition, before, liftArith, last, within, spread, product,
                sum, Except.mapError, bind, Except.bind, ↓reduceIte] at failed
              exact Or.inr ⟨(Except.error.inj failed).symm.trans
                (congrArg AccessorError.arith (addChecked_error sum)), current⟩
            | ok position =>
              simp only [committeeWindowPosition, before, liftArith, last, within, spread, product,
                sum, Except.mapError, bind, Except.bind, ↓reduceIte] at failed
              cases failed
      · simp only [committeeWindowPosition, before, liftArith, last, within, Except.mapError,
          bind, Except.bind, ↓reduceIte] at failed
        have boundNat := (addChecked_ok_iff.mp last).2
        have past := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp within)
        exact Or.inl ⟨(Except.error.inj failed).symm, Or.inr (by omega)⟩

/-- The committee at the slot's window position, or the first lookup error.

The position check comes first, then the window lookup, then the committee index. -/
theorem getAggregationCommittee_exact (state : BeaconState preset fork)
    (pq : .pq ≤ fork) (slot : Slot) (index : CommitteeIndex) :
    ((∃ error,
        committeeWindowPosition (.aggregationSlotOutOfRange slot state.slot) state slot =
            .error error ∧
          getAggregationCommittee state pq slot index = .error error ∧
          (error = .aggregationSlotOutOfRange slot state.slot ∨ error = .arith .overflow)) ∨
      (∃ position,
        committeeWindowPosition (.aggregationSlotOutOfRange slot state.slot) state slot =
            .ok position ∧
          (state.aggregationCommitteeWindow pq)[position.toNat]? = none ∧
          getAggregationCommittee state pq slot index =
            .error (.aggregationSlotOutOfRange slot state.slot)) ∨
      (∃ position committees,
        committeeWindowPosition (.aggregationSlotOutOfRange slot state.slot) state slot =
            .ok position ∧
          (state.aggregationCommitteeWindow pq)[position.toNat]? = some committees ∧
          ((∃ committee, committees.data[index.toNat]? = some committee ∧
              getAggregationCommittee state pq slot index = .ok committee ∧
              index.toNat < committees.data.size) ∨
            (committees.data[index.toNat]? = none ∧
              getAggregationCommittee state pq slot index =
                .error (.aggregationIndexOutOfRange index committees.data.size) ∧
              committees.data.size ≤ index.toNat)))) ∧
    (∀ position,
      committeeWindowPosition (.aggregationSlotOutOfRange slot state.slot) state slot =
          .ok position →
        (computeEpochAtSlot preset slot + 1 = getCurrentEpoch state ∧
          position = slot % preset.SLOTS_PER_EPOCH) ∨
        (getCurrentEpoch state ≤ computeEpochAtSlot preset slot ∧
          computeEpochAtSlot preset slot ≤
            getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD ∧
          position.toNat =
            ((computeEpochAtSlot preset slot).toNat - (getCurrentEpoch state).toNat + 1) *
              preset.SLOTS_PER_EPOCH.toNat + slot.toNat % preset.SLOTS_PER_EPOCH.toNat)) ∧
    (∀ error,
      committeeWindowPosition (.aggregationSlotOutOfRange slot state.slot) state slot =
          .error error →
        (error = .aggregationSlotOutOfRange slot state.slot ∧
          ((computeEpochAtSlot preset slot).toNat + 1 < (getCurrentEpoch state).toNat ∨
            (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat <
              (computeEpochAtSlot preset slot).toNat)) ∨
        (error = .arith .overflow ∧
          getCurrentEpoch state ≤ computeEpochAtSlot preset slot)) := by
  refine ⟨?_, ?_, fun _ failed => aggregationWindowPosition_error failed⟩
  · cases placed : committeeWindowPosition
        (.aggregationSlotOutOfRange slot state.slot) state slot with
    | error error =>
      have kind := aggregationWindowPosition_error placed
      refine Or.inl ⟨error, rfl, ?_, ?_⟩
      · simp only [getAggregationCommittee, windowAggregationCommittee, placed, bind, Except.bind]
      · rcases kind with ⟨outOfRange, -⟩ | ⟨overflow, -⟩
        · exact Or.inl outOfRange
        · exact Or.inr overflow
    | ok position =>
      cases entry : (state.aggregationCommitteeWindow pq)[position.toNat]? with
      | none =>
        refine Or.inr (Or.inl ⟨position, rfl, entry, ?_⟩)
        simp only [getAggregationCommittee, windowAggregationCommittee, placed, bind, Except.bind,
          entry]
        rfl
      | some committees =>
        refine Or.inr (Or.inr ⟨position, committees, rfl, entry, ?_⟩)
        cases cell : committees.data[index.toNat]? with
        | none =>
          have missed : aggregationCommitteeAt committees index =
              .error (.aggregationIndexOutOfRange index committees.data.size) := by
            simp only [aggregationCommitteeAt, cell]
          refine Or.inr ⟨rfl, ?_, (aggregationCommitteeAt_eq_error_iff.mp missed).1⟩
          simpa only [getAggregationCommittee, windowAggregationCommittee, placed, bind,
            Except.bind, entry] using missed
        | some committee =>
          refine Or.inl ⟨committee, rfl, ?_, (Array.getElem?_eq_some_iff.mp cell).1⟩
          exact (getAggregationCommittee_eq_ok_iff pq).mpr
            ⟨position, placed, committees, entry, cell⟩
  · intro position placed
    rcases committeeWindowPosition_eq_ok_iff.mp placed with
      ⟨previous, remainder⟩ | ⟨current, within, fits, -, positionNat⟩
    · have one : (1 : UInt64).toNat = 1 := rfl
      have currentFits := (getCurrentEpoch state).toNat_lt
      refine Or.inl ⟨UInt64.toNat_inj.mp ?_, UInt64.toNat_inj.mp ?_⟩
      · rw [toNat_add_of_lt (by rw [one]; omega), one, previous]
      · rw [remainder, UInt64.toNat_mod]
    · refine Or.inr ⟨UInt64.le_iff_toNat_le.mpr current, ?_, positionNat⟩
      rwa [UInt64.le_iff_toNat_le, toNat_add_of_lt fits]

/-- A window of committees when it first appears.

The previous epoch holds the empty entry.

Each later position holds the entry of its slot, counted from the first slot of the current epoch.

The computation from the inputs of the epoch of a slot must agree with the direct one. -/
theorem initializeCommitteeWindow_eq_ok_iff {α β : Type} [SszType α]
    {state : BeaconState preset fork} {empty : α} {inputs : Epoch → β}
    {compute : Slot → β → Except AccessorError α} {outOfRange : Slot → AccessorError}
    {direct : Slot → Except AccessorError α}
    (agree : ∀ slot, compute slot (inputs (computeEpochAtSlot preset slot)) = direct slot)
    {window : RootedVector α
      ((preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat)} :
    initializeCommitteeWindow state empty inputs compute outOfRange = .ok window ↔
      ∀ (position : Nat) (inRange : position <
          (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat),
        (position < preset.SLOTS_PER_EPOCH.toNat → window.elements[position] = empty) ∧
        (preset.SLOTS_PER_EPOCH.toNat ≤ position → ∃ slot,
          committeeWindowSlot preset (getCurrentEpoch state)
              (position - preset.SLOTS_PER_EPOCH.toNat) = .ok slot ∧
            direct slot = .ok window.elements[position]) := by
  rw [initializeCommitteeWindow_eq state empty inputs compute outOfRange direct agree, map_ok_iff]
  constructor
  · rintro ⟨entries, mapped, rfl⟩ position inRange
    have entry := vector_mapM_ok_getElem mapped position inRange
    simp only [Vector.getElem_range] at entry
    refine ⟨fun previous => ?_, fun after => ?_⟩
    · simp only [previous, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at entry
      exact entry.symm
    · simp only [Nat.not_lt.mpr after, ↓reduceIte, bind_ok_iff] at entry
      exact entry
  · intro each
    refine ⟨window.elements, vector_mapM_eq_ok_iff.mpr fun position inRange => ?_,
      RootedVector.ext rfl⟩
    obtain ⟨previous, after⟩ := each position inRange
    simp only [Vector.getElem_range]
    by_cases before : position < preset.SLOTS_PER_EPOCH.toNat
    · simp only [before, ↓reduceIte, pure, Except.pure, Except.ok.injEq]
      exact (previous before).symm
    · simp only [before, ↓reduceIte, bind_ok_iff]
      exact after (Nat.not_lt.mp before)

/-- A window of committees moved by one epoch.

Each entry that stays moves one epoch toward the start.

The last epoch holds the entries of the epoch after the lookahead, each that of its slot.

That epoch must fit in 64 bits, and so must the first slot of the epoch after it.

The computation from the inputs of the epoch of a slot must agree with the direct one. -/
theorem shiftCommitteeWindow_eq_ok_iff {α β : Type} [SszType α]
    {state : BeaconState preset fork} {inputs : Epoch → β}
    {compute : Slot → β → Except AccessorError α} {direct : Slot → Except AccessorError α}
    (agree : ∀ slot, compute slot (inputs (computeEpochAtSlot preset slot)) = direct slot)
    {window after : RootedVector α
      ((preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat)} :
    shiftCommitteeWindow state window inputs compute = .ok after ↔
      (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 < 2 ^ 64 ∧
      ((getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 2) *
        preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 ∧
      ∀ (position : Nat) (inRange : position <
          (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat),
        (∀ kept : position + preset.SLOTS_PER_EPOCH.toNat <
            (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat,
          after.elements[position] = window.elements[position + preset.SLOTS_PER_EPOCH.toNat]) ∧
        ((preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat ≤
            position + preset.SLOTS_PER_EPOCH.toNat → ∃ slot,
          committeeWindowSlot preset (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1)
              (position + preset.SLOTS_PER_EPOCH.toNat -
                (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat) =
            .ok slot ∧
            direct slot = .ok after.elements[position]) := by
  have one : (1 : UInt64).toNat = 1 := rfl
  have perLe : preset.SLOTS_PER_EPOCH.toNat ≤
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  rw [shiftCommitteeWindow_eq state window inputs compute direct agree]
  simp only [bind_ok_iff, liftArith, mapError_ok_iff, addChecked_ok_iff, discard_ok_iff,
    computeStartSlotAtEpoch, mulChecked_ok_iff, pure, Except.pure, Except.ok.injEq]
  constructor
  · rintro ⟨_, ⟨lookahead, ⟨lookFits, first⟩, nextEpoch, ⟨nextFits, second⟩, start,
      ⟨-, startNat⟩, _, ⟨_, endFits, -⟩, rfl⟩, fresh, freshOk, rfl⟩
    have lookNat := toNat_add_of_lt lookFits
    have nextEq : nextEpoch = getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1 := by
      apply UInt64.toNat_inj.mp
      rw [toNat_add_of_lt (by rw [lookNat, one]; omega), lookNat, one]
      omega
    -- The end of the slots of the new epoch is the first slot of the epoch after it.
    have endNat : ((getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 2) *
        preset.SLOTS_PER_EPOCH.toNat =
        ((getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1) *
          preset.SLOTS_PER_EPOCH.toNat + preset.SLOTS_PER_EPOCH.toNat :=
      Nat.succ_mul _ _
    rw [startNat, second, first, one] at endFits
    subst nextEq
    refine ⟨by omega, by omega, fun position inRange => ⟨fun kept => ?_, fun last => ?_⟩⟩
    · rw [RootedVector.elements_shift, RootedVector.getElem_shiftElements _ _ _ _ inRange,
        dite_eq_left kept]
    · have offsetLt : position + preset.SLOTS_PER_EPOCH.toNat -
          (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat <
          preset.SLOTS_PER_EPOCH.toNat := by omega
      have entry := vector_mapM_ok_getElem freshOk _ offsetLt
      simp only [Vector.getElem_range, bind_ok_iff] at entry
      obtain ⟨slot, slotOk, entryOk⟩ := entry
      refine ⟨slot, slotOk, ?_⟩
      rw [RootedVector.elements_shift, RootedVector.getElem_shiftElements _ _ _ _ inRange,
        dite_eq_right (by omega)]
      exact entryOk
  · rintro ⟨fits, endFits, each⟩
    have lookFits : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64 := by
      omega
    have lookNat := toNat_add_of_lt lookFits
    have nextFits : (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD).toNat +
        (1 : UInt64).toNat < 2 ^ 64 := by
      rw [lookNat, one]
      exact fits
    have nextNat := toNat_add_of_lt nextFits
    -- The first slot of the new epoch, and the end of its slots, fit 64 bits.
    have endNat : ((getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 2) *
        preset.SLOTS_PER_EPOCH.toNat =
        ((getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1) *
          preset.SLOTS_PER_EPOCH.toNat + preset.SLOTS_PER_EPOCH.toNat :=
      Nat.succ_mul _ _
    have startFits : (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1).toNat *
        preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 := by
      rw [nextNat, lookNat, one]
      omega
    obtain ⟨start, startNat⟩ := exists_toNat_eq startFits
    have lastFits : start.toNat + preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 := by
      rw [startNat, nextNat, lookNat, one]
      omega
    obtain ⟨last, lastNat⟩ := exists_toNat_eq lastFits
    -- The fresh entries are those of the last epoch of the moved window.
    refine ⟨_, ⟨_, ⟨lookFits, lookNat⟩, _, ⟨nextFits, nextNat⟩, start, ⟨startFits, startNat⟩,
      (), ⟨last, lastFits, lastNat⟩, rfl⟩,
      Vector.ofFn fun offset : Fin preset.SLOTS_PER_EPOCH.toNat =>
        after.elements[(preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat -
          preset.SLOTS_PER_EPOCH.toNat + offset],
      vector_mapM_eq_ok_iff.mpr fun offset inOffset => ?_, RootedVector.ext ?_⟩
    · simp only [Vector.getElem_range, Vector.getElem_ofFn, bind_ok_iff]
      obtain ⟨slot, slotOk, entryOk⟩ :=
        (each ((preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat -
          preset.SLOTS_PER_EPOCH.toNat + offset) (by omega)).2 (by omega)
      have back : (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat -
          preset.SLOTS_PER_EPOCH.toNat + offset + preset.SLOTS_PER_EPOCH.toNat -
          (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat = offset := by
        omega
      rw [back] at slotOk
      exact ⟨slot, slotOk, entryOk⟩
    · apply Vector.ext
      intro position inRange
      rw [RootedVector.elements_shift, RootedVector.getElem_shiftElements _ _ _ _ inRange]
      split
      · rename_i kept
        exact ((each position inRange).1 kept).symm
      · have back : (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat -
            preset.SLOTS_PER_EPOCH.toNat + (position + preset.SLOTS_PER_EPOCH.toNat -
              (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat) =
            position := by omega
        simp only [Vector.getElem_ofFn, back]

/-- The window of aggregation committees when it first appears.

The previous epoch holds no committee.

Each later position holds the committees of its slot, from the first slot of the current epoch.

The epoch after the lookahead must fit in 64 bits, and so must its first slot. -/
theorem initializeAggregationCommitteeWindow_eq_ok_iff {state : BeaconState preset fork}
    {window : AggregationCommitteeWindow preset} :
    initializeAggregationCommitteeWindow config state = .ok window ↔
      (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 < 2 ^ 64 ∧
      ((getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1) *
        preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 ∧
      ∀ (position : Nat) (inRange : position <
          (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat),
        (position < preset.SLOTS_PER_EPOCH.toNat → window[position] = ⟨#[]⟩) ∧
        (preset.SLOTS_PER_EPOCH.toNat ≤ position → ∃ slot,
          committeeWindowSlot preset (getCurrentEpoch state)
              (position - preset.SLOTS_PER_EPOCH.toNat) = .ok slot ∧
            computeAggregationCommittees config state slot = .ok window[position]) := by
  rw [initializeAggregationCommitteeWindow_eq_ok_iff_entries]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨rooted, inner, rfl⟩
    exact (initializeCommitteeWindow_eq_ok_iff
      (direct := computeAggregationCommittees config state) (fun _ => rfl)).mp inner
  · intro each
    exact ⟨RootedVector.ofVector window, (initializeCommitteeWindow_eq_ok_iff
      (direct := computeAggregationCommittees config state) (fun _ => rfl)).mpr each, rfl⟩

/-- A window of aggregation committees moved by one epoch.

The committees that stay move one epoch toward the start.

The last epoch holds the committees of each slot of the epoch after the lookahead.

That epoch must fit in 64 bits, and so must the first slot of the epoch after it. -/
theorem shiftAggregationCommitteeWindow_eq_ok_iff {state : BeaconState preset fork}
    {window after : AggregationCommitteeWindow preset} :
    shiftAggregationCommitteeWindow config state window = .ok after ↔
      (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 < 2 ^ 64 ∧
      ((getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 2) *
        preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 ∧
      ∀ (position : Nat) (inRange : position <
          (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat),
        (∀ kept : position + preset.SLOTS_PER_EPOCH.toNat <
            (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat,
          after[position] = window[position + preset.SLOTS_PER_EPOCH.toNat]) ∧
        ((preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat ≤
            position + preset.SLOTS_PER_EPOCH.toNat → ∃ slot,
          committeeWindowSlot preset (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1)
              (position + preset.SLOTS_PER_EPOCH.toNat -
                (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat) =
            .ok slot ∧
            computeAggregationCommittees config state slot = .ok after[position]) := by
  unfold shiftAggregationCommitteeWindow
  rw [map_ok_iff]
  constructor
  · rintro ⟨rooted, inner, rfl⟩
    exact (shiftCommitteeWindow_eq_ok_iff
      (direct := computeAggregationCommittees config state) (fun _ => rfl)).mp inner
  · intro each
    exact ⟨RootedVector.ofVector after, (shiftCommitteeWindow_eq_ok_iff
      (direct := computeAggregationCommittees config state) (fun _ => rfl)).mpr each, rfl⟩

/-- From PQ, the state with its window of aggregation committees moved by one epoch.

Every other field stays. -/
theorem processAggregationCommitteeWindow_eq_ok_iff {state after : BeaconState preset fork}
    (pq : .pq ≤ fork) :
    processAggregationCommitteeWindow config state pq = .ok after ↔
      ∃ window, shiftAggregationCommitteeWindow config state
          (state.aggregationCommitteeWindow pq) = .ok window ∧
        after = { state with aggregationCommitteeWindow := fun _ => window } := by
  simp only [processAggregationCommitteeWindow, bind_ok_iff, pure, Except.pure, Except.ok.injEq]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm

/-- A window gives the committee at the index, among the entry at the position of the slot. -/
private theorem windowAggregationCommittee_of_position {window : AggregationCommitteeWindow preset}
    {state : BeaconState preset fork} {slot : Slot} {position : UInt64} {entry : Nat}
    (positionOk : committeeWindowPosition (.aggregationSlotOutOfRange slot state.slot) state slot =
      .ok position)
    (same : position.toNat = entry)
    (inRange : entry < (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat)
    (index : CommitteeIndex) :
    windowAggregationCommittee window state slot index =
      aggregationCommitteeAt window[entry] index := by
  subst same
  simp [windowAggregationCommittee, positionOk, bind, Except.bind, inRange]

/-- After the window first appears, a slot of the previous epoch has no aggregation committee.

Any index then names none of the committees of the slot, which number zero.

An epoch must have at least one slot. -/
theorem windowAggregationCommittee_initialize_previous {state : BeaconState preset fork}
    {window : AggregationCommitteeWindow preset}
    (initialized : initializeAggregationCommitteeWindow config state = .ok window)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) {slot : Slot}
    (previous : (computeEpochAtSlot preset slot).toNat + 1 = (getCurrentEpoch state).toNat)
    (index : CommitteeIndex) :
    windowAggregationCommittee window state slot index =
      .error (.aggregationIndexOutOfRange index 0) := by
  have positionOk :
      committeeWindowPosition (.aggregationSlotOutOfRange slot state.slot) state slot =
        .ok (slot % preset.SLOTS_PER_EPOCH) :=
    committeeWindowPosition_eq_ok_iff.mpr (Or.inl ⟨previous, UInt64.toNat_mod _ _⟩)
  have inEpoch : slot.toNat % preset.SLOTS_PER_EPOCH.toNat < preset.SLOTS_PER_EPOCH.toNat :=
    Nat.mod_lt _ positive
  rw [windowAggregationCommittee_of_position positionOk (UInt64.toNat_mod _ _)
      (Nat.lt_of_lt_of_le inEpoch (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))) index,
    initializeAggregationCommitteeWindow_previous initialized inEpoch]
  simp [aggregationCommitteeAt]

/-- Moving the window with the epoch keeps the aggregation committees of each slot that stays.

The next state is one epoch on, and reads the moved window.

A slot of the current epoch or the lookahead reads the same committee there as before.

An epoch must have at least one slot, and the window must fit in 64 bits. -/
theorem windowAggregationCommittee_shift {fork' : Base.Fork} {state : BeaconState preset fork}
    {next : BeaconState preset fork'} {window after : AggregationCommitteeWindow preset}
    (shifted : shiftAggregationCommitteeWindow config state window = .ok after)
    (oneOn : (getCurrentEpoch next).toNat = (getCurrentEpoch state).toNat + 1)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (windowFits :
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    {slot : Slot}
    (current : (getCurrentEpoch state).toNat ≤ (computeEpochAtSlot preset slot).toNat)
    (lookahead : (computeEpochAtSlot preset slot).toNat ≤
      (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    (index : CommitteeIndex) :
    windowAggregationCommittee after next slot index =
      windowAggregationCommittee window state slot index := by
  obtain ⟨fits, -, each⟩ := shiftAggregationCommitteeWindow_eq_ok_iff.mp shifted
  -- The position of the slot in the window before the move.
  obtain ⟨before, beforeOk, beforeNat⟩ :=
    committeeWindowPosition_of_le (outOfRange := .aggregationSlotOutOfRange slot state.slot)
      positive (UInt64.le_iff_toNat_le.mpr current) lookahead (by omega) windowFits
  have beforeIn := committeeWindowPosition_lt positive beforeOk
  -- Its position in the moved window is one epoch earlier.
  obtain ⟨moved, movedOk, shiftEq⟩ : ∃ moved,
      committeeWindowPosition (.aggregationSlotOutOfRange slot next.slot) next slot =
        .ok moved ∧ before.toNat = moved.toNat + preset.SLOTS_PER_EPOCH.toNat := by
    by_cases same : (computeEpochAtSlot preset slot).toNat = (getCurrentEpoch state).toNat
    · refine ⟨slot % preset.SLOTS_PER_EPOCH, committeeWindowPosition_eq_ok_iff.mpr
        (Or.inl ⟨by omega, UInt64.toNat_mod _ _⟩), ?_⟩
      rw [beforeNat, UInt64.toNat_mod, same, Nat.sub_self, Nat.zero_add, Nat.one_mul]
      omega
    · obtain ⟨moved, movedOk, movedNat⟩ :=
        committeeWindowPosition_of_le (outOfRange := .aggregationSlotOutOfRange slot next.slot)
          (state := next) (slot := slot) positive (UInt64.le_iff_toNat_le.mpr (by omega)) (by omega)
          (by omega) windowFits
      refine ⟨moved, movedOk, ?_⟩
      have split : (computeEpochAtSlot preset slot).toNat - (getCurrentEpoch state).toNat + 1 =
          (computeEpochAtSlot preset slot).toNat - (getCurrentEpoch next).toNat + 1 + 1 := by
        omega
      rw [beforeNat, movedNat, split,
        Nat.succ_mul ((computeEpochAtSlot preset slot).toNat - (getCurrentEpoch next).toNat + 1)]
      omega
  rw [windowAggregationCommittee_of_position movedOk rfl (by omega) index,
    windowAggregationCommittee_of_position beforeOk shiftEq (by omega) index,
    (each moved.toNat (by omega)).1 (by omega)]

/-- Moving the window with the epoch gives a slot of the new last epoch its computed committees.

The next state is one epoch on, and reads the moved window.

The committees are those that the state before the move computes for the slot.

An epoch must have at least one slot, and the window must fit in 64 bits. -/
theorem windowAggregationCommittee_shift_last {fork' : Base.Fork}
    {state : BeaconState preset fork} {next : BeaconState preset fork'}
    {window after : AggregationCommitteeWindow preset}
    (shifted : shiftAggregationCommitteeWindow config state window = .ok after)
    (oneOn : (getCurrentEpoch next).toNat = (getCurrentEpoch state).toNat + 1)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (windowFits :
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    {slot : Slot}
    (last : (computeEpochAtSlot preset slot).toNat =
      (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1)
    (index : CommitteeIndex) :
    windowAggregationCommittee after next slot index =
      (computeAggregationCommittees config state slot >>= (aggregationCommitteeAt · index)) := by
  obtain ⟨fits, -, each⟩ := shiftAggregationCommitteeWindow_eq_ok_iff.mp shifted
  have one : (1 : UInt64).toNat = 1 := rfl
  have epochLt := (computeEpochAtSlot preset slot).toNat_lt
  have restLt := Nat.mod_lt slot.toNat positive
  -- The position of the slot in the moved window is in its last epoch.
  obtain ⟨moved, movedOk, movedNat⟩ :=
    committeeWindowPosition_of_le (outOfRange := .aggregationSlotOutOfRange slot next.slot)
      (state := next) (slot := slot) positive (UInt64.le_iff_toNat_le.mpr (by omega)) (by omega)
      (by omega) windowFits
  have factor : (computeEpochAtSlot preset slot).toNat - (getCurrentEpoch next).toNat + 1 =
      preset.MIN_SEED_LOOKAHEAD.toNat + 1 := by omega
  rw [factor] at movedNat
  have spread : (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat =
      (preset.MIN_SEED_LOOKAHEAD.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat +
        preset.SLOTS_PER_EPOCH.toNat := Nat.succ_mul _ _
  have movedIn : moved.toNat <
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat := by omega
  obtain ⟨other, otherOk, computed⟩ := (each moved.toNat movedIn).2 (by omega)
  have offset : moved.toNat + preset.SLOTS_PER_EPOCH.toNat -
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat =
      slot.toNat % preset.SLOTS_PER_EPOCH.toNat := by omega
  rw [offset] at otherOk
  -- The slot computed at that offset of the epoch after the lookahead is the slot itself.
  obtain ⟨-, -, otherNat⟩ := (committeeWindowSlot_eq_ok_iff
    (Nat.lt_trans restLt preset.SLOTS_PER_EPOCH.toNat_lt)).mp otherOk
  have lookNat := toNat_add_of_lt (a := getCurrentEpoch state) (b := preset.MIN_SEED_LOOKAHEAD)
    (by omega)
  have nextNat : (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1).toNat =
      (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 := by
    rw [toNat_add_of_lt (by rw [lookNat, one]; omega), lookNat, one]
  have epochNat : (computeEpochAtSlot preset slot).toNat =
      slot.toNat / preset.SLOTS_PER_EPOCH.toNat := UInt64.toNat_div _ _
  have sameSlot : other = slot := by
    apply UInt64.toNat_inj.mp
    rw [otherNat, Nat.div_eq_of_lt restLt, Nat.add_zero, Nat.mod_mod, nextNat, ← last, epochNat]
    exact Nat.div_add_mod' _ _
  rw [sameSlot] at computed
  rw [windowAggregationCommittee_of_position movedOk rfl movedIn index, computed]
  rfl

end EthLib.Consensus
