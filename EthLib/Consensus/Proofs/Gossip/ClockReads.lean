module

public import EthLib.Consensus.Gossip.Seen
import EthLib.Base.Proofs.MapM
import EthLib.Base.Proofs.Uint64

/-!
# Proofs: gossip clock ranges

A gossip check asks whether the clock lies in a range of slots, with a disparity at both ends.

An epoch is the range of its slots.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Fork}

/-- A checked sum succeeds exactly when it fits, and it is then the wrapping sum. -/
private theorem addChecked_ok_iff_eq {a b c : UInt64} :
    addChecked a b = .ok c ↔ a.toNat + b.toNat < 2 ^ 64 ∧ c = a + b := by
  rw [Uint64.addChecked_ok_iff]
  constructor
  · rintro ⟨fits, value⟩
    exact ⟨fits, UInt64.toNat_inj.mp (by rw [value, Uint64.toNat_add_of_lt fits])⟩
  · rintro ⟨fits, rfl⟩
    exact ⟨fits, Uint64.toNat_add_of_lt fits⟩

/-- A checked product succeeds exactly when it fits, and it is then the wrapping product. -/
private theorem mulChecked_ok_iff_eq {a b c : UInt64} :
    mulChecked a b = .ok c ↔ a.toNat * b.toNat < 2 ^ 64 ∧ c = a * b := by
  rw [Uint64.mulChecked_ok_iff]
  constructor
  · rintro ⟨fits, value⟩
    exact ⟨fits, UInt64.toNat_inj.mp (by rw [value, UInt64.toNat_mul, Nat.mod_eq_of_lt fits])⟩
  · rintro ⟨fits, rfl⟩
    exact ⟨fits, by rw [UInt64.toNat_mul, Nat.mod_eq_of_lt fits]⟩

/-- A checked decrement succeeds exactly from a nonzero value, and it is then the difference. -/
private theorem subChecked_one_ok_iff {a c : UInt64} :
    subChecked a 1 = .ok c ↔ a ≠ 0 ∧ c = a - 1 := by
  rw [Uint64.subChecked_ok_iff]
  constructor
  · rintro ⟨one, value⟩
    refine ⟨fun zero => by simp [zero] at one, UInt64.toNat_inj.mp ?_⟩
    rw [value, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr one)]
  · rintro ⟨nonzero, rfl⟩
    have one : (1 : UInt64).toNat ≤ a.toNat :=
      Nat.one_le_iff_ne_zero.mpr fun zero => nonzero (UInt64.toNat_inj.mp (by simpa using zero))
    exact ⟨one, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr one)⟩

namespace Store

variable {config : Config} {store : Store preset fork}

/-- Whether the clock is in a range of slots, from slot `s` to `r` slots after it.

A slot that starts after the clock plus the disparity `d` is out of the range.

Otherwise slot `s + r + 1` must fit in 64 bits, and so must its start time `e`.

Then `e + d` must fit in 64 bits.

The clock is then in the range when it is at most `e + d`. -/
theorem isWithinSlotRange_eq_ok_iff {slot : Slot} {slotRange currentTimeMs : UInt64}
    {within : Bool} :
    store.isWithinSlotRange config slot slotRange currentTimeMs = .ok within ↔
      (store.isFutureSlot config slot currentTimeMs = .ok true ∧ within = false) ∨
      (store.isFutureSlot config slot currentTimeMs = .ok false ∧
        slot.toNat + slotRange.toNat + 1 < 2 ^ 64 ∧
        ∃ stop,
          computeTimeAtSlotMs config store.genesisTimeMs (slot + slotRange + 1) = .ok stop ∧
          stop.toNat + config.MAXIMUM_GOSSIP_CLOCK_DISPARITY.toNat < 2 ^ 64 ∧
          within = decide (currentTimeMs ≤ stop + config.MAXIMUM_GOSSIP_CLOCK_DISPARITY)) := by
  unfold isWithinSlotRange
  rcases store.isFutureSlot config slot currentTimeMs with error | _ | _
  · simp [bind, Except.bind]
  · simp only [bind_ok_iff, mapError_ok_iff, addChecked_ok_iff_eq, Except.ok.injEq,
      Bool.false_eq_true, ↓reduceIte, pure, Except.pure, false_and, true_and, false_or,
      exists_eq_left']
    have flip (a b : UInt64) : (!decide (a < b)) = decide (b ≤ a) := by
      simp only [← UInt64.not_le, decide_not, Bool.not_not]
    constructor
    · rintro ⟨_, ⟨_, ⟨fit, rfl⟩, fits, rfl⟩, stop, time, _, ⟨room, rfl⟩, rfl⟩
      refine ⟨?_, stop, time, room, flip _ _⟩
      rw [toNat_add_of_lt fit] at fits
      simpa using fits
    · rintro ⟨fits, stop, time, room, rfl⟩
      have fit : slot.toNat + slotRange.toNat < 2 ^ 64 := by omega
      refine ⟨_, ⟨_, ⟨fit, rfl⟩, ?_, rfl⟩, stop, time, _, ⟨room, rfl⟩, flip _ _⟩
      rw [toNat_add_of_lt fit]
      simpa using fits
  · simp [bind, Except.bind, pure, Except.pure, eq_comm]

private theorem addChecked_error_iff {a b : UInt64} {fault : ArithError} :
    addChecked a b = .error fault ↔ 2 ^ 64 ≤ a.toNat + b.toNat ∧ fault = .overflow := by
  unfold addChecked
  split
  · simp [Nat.not_le.mpr (by assumption)]
  · simp [Nat.le_of_not_lt (by assumption), eq_comm]

/-- The slot after a range overflows exactly when its index is at least `2^64`. -/
theorem slotRangeEnd_eq_error_iff {slot : Slot} {slotRange : UInt64} {fault : ArithError} :
    (addChecked slot slotRange >>= (addChecked · 1)) = .error fault ↔
      fault = .overflow ∧ 2 ^ 64 ≤ slot.toNat + slotRange.toNat + 1 := by
  by_cases fits : slot.toNat + slotRange.toNat < 2 ^ 64
  · rw [addChecked_of_lt fits, ok_bind, addChecked_error_iff,
      toNat_add_of_lt fits, UInt64.toNat_one, and_comm]
  · have overflow : 2 ^ 64 ≤ slot.toNat + slotRange.toNat := Nat.le_of_not_lt fits
    rw [addChecked_error_iff.mpr ⟨overflow, rfl⟩]
    have endOverflow : 2 ^ 64 ≤ slot.toNat + slotRange.toNat + 1 := by omega
    simp [bind, Except.bind, endOverflow, eq_comm]

/-- The range check returns the first error from the future check or the end of the range. -/
theorem isWithinSlotRange_eq_error_iff {slot : Slot} {slotRange currentTimeMs : UInt64}
    {error : ForkChoiceError} :
    store.isWithinSlotRange config slot slotRange currentTimeMs = .error error ↔
      store.isFutureSlot config slot currentTimeMs = .error error ∨
      (store.isFutureSlot config slot currentTimeMs = .ok false ∧
        ((∃ fault, (addChecked slot slotRange >>= (addChecked · 1)) = .error fault ∧
            .arith fault = error) ∨
          ∃ after, (addChecked slot slotRange >>= (addChecked · 1)) = .ok after ∧
            ((∃ fault, computeTimeAtSlotMs config store.genesisTimeMs after = .error fault ∧
                .arith fault = error) ∨
              ∃ stop, computeTimeAtSlotMs config store.genesisTimeMs after = .ok stop ∧
                ∃ fault, addChecked stop config.MAXIMUM_GOSSIP_CLOCK_DISPARITY = .error fault ∧
                  .arith fault = error))) := by
  unfold isWithinSlotRange
  rcases store.isFutureSlot config slot currentTimeMs with fault | _ | _
  · simp [bind, Except.bind]
  · simp only [bind_eq_error_iff, mapError_eq_error_iff, mapError_ok_iff, Except.ok.injEq,
      Bool.false_eq_true, ↓reduceIte, pure, Except.pure, reduceCtorEq, false_or,
      true_and, exists_eq_left', and_false, exists_false, or_false]
  · simp [bind, Except.bind, pure, Except.pure]

/-- The past-slot check compares the slot start plus the disparity with the clock. -/
theorem isPastSlot_eq_ok_iff {slot : Slot} {currentTimeMs : UInt64} {past : Bool} :
    store.isPastSlot config slot currentTimeMs = .ok past ↔
      (store.isFutureSlot config slot currentTimeMs = .ok true ∧ past = false) ∨
      (store.isFutureSlot config slot currentTimeMs = .ok false ∧
        ∃ start, computeTimeAtSlotMs config store.genesisTimeMs slot = .ok start ∧
          start.toNat + config.MAXIMUM_GOSSIP_CLOCK_DISPARITY.toNat < 2 ^ 64 ∧
          past = decide (start + config.MAXIMUM_GOSSIP_CLOCK_DISPARITY < currentTimeMs)) := by
  unfold isPastSlot
  rcases store.isFutureSlot config slot currentTimeMs with error | _ | _
  · simp [bind, Except.bind]
  · simp only [bind_ok_iff, mapError_ok_iff, addChecked_ok_iff_eq, Except.ok.injEq,
      Bool.false_eq_true, ↓reduceIte, pure, Except.pure, false_and, true_and, false_or,
      exists_eq_left']
    constructor
    · rintro ⟨start, time, _, ⟨fits, rfl⟩, rfl⟩
      exact ⟨start, time, fits, rfl⟩
    · rintro ⟨start, time, fits, rfl⟩
      exact ⟨start, time, _, ⟨fits, rfl⟩, rfl⟩
  · simp [bind, Except.bind, pure, Except.pure, eq_comm]

/-- The past-slot check returns the first error from the future check or the adjusted start. -/
theorem isPastSlot_eq_error_iff {slot : Slot} {currentTimeMs : UInt64}
    {error : ForkChoiceError} :
    store.isPastSlot config slot currentTimeMs = .error error ↔
      store.isFutureSlot config slot currentTimeMs = .error error ∨
      (store.isFutureSlot config slot currentTimeMs = .ok false ∧
        ((∃ fault, computeTimeAtSlotMs config store.genesisTimeMs slot = .error fault ∧
            .arith fault = error) ∨
          ∃ start, computeTimeAtSlotMs config store.genesisTimeMs slot = .ok start ∧
            ∃ fault, addChecked start config.MAXIMUM_GOSSIP_CLOCK_DISPARITY = .error fault ∧
              .arith fault = error)) := by
  unfold isPastSlot
  rcases store.isFutureSlot config slot currentTimeMs with fault | _ | _
  · simp [bind, Except.bind]
  · simp only [bind_eq_error_iff, mapError_eq_error_iff, mapError_ok_iff, Except.ok.injEq,
      Bool.false_eq_true, ↓reduceIte, pure, Except.pure, reduceCtorEq, false_or,
      true_and, exists_eq_left', and_false, exists_false, or_false]
  · simp [bind, Except.bind, pure, Except.pure]

/-- Whether the clock is in an epoch `e` is the test of its range of slots.

It runs from the first slot of `e` to `SLOTS_PER_EPOCH - 1` slots after it.

The first slot must fit in 64 bits, and an epoch must have a slot. -/
theorem isWithinEpoch_eq_ok_iff {epoch : Epoch} {currentTimeMs : UInt64} {within : Bool} :
    store.isWithinEpoch config epoch currentTimeMs = .ok within ↔
      epoch.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 ∧ preset.SLOTS_PER_EPOCH ≠ 0 ∧
        store.isWithinSlotRange config (epoch * preset.SLOTS_PER_EPOCH)
          (preset.SLOTS_PER_EPOCH - 1) currentTimeMs = .ok within := by
  simp only [isWithinEpoch, computeStartSlotAtEpoch, bind_ok_iff, mapError_ok_iff,
    mulChecked_ok_iff_eq, subChecked_one_ok_iff]
  constructor
  · rintro ⟨_, ⟨fits, rfl⟩, _, ⟨nonzero, rfl⟩, within⟩
    exact ⟨fits, nonzero, within⟩
  · rintro ⟨fits, nonzero, within⟩
    exact ⟨_, ⟨fits, rfl⟩, _, ⟨nonzero, rfl⟩, within⟩

/-- Once the epoch bounds are available, the epoch check returns the slot-range result. -/
theorem isWithinEpoch_eq_isWithinSlotRange {epoch : Epoch} {currentTimeMs : UInt64}
    {start : Slot} {slotRange : UInt64}
    (firstSlot : computeStartSlotAtEpoch preset epoch = .ok start)
    (range : subChecked preset.SLOTS_PER_EPOCH 1 = .ok slotRange) :
    store.isWithinEpoch config epoch currentTimeMs =
      store.isWithinSlotRange config start slotRange currentTimeMs := by
  simp only [isWithinEpoch, firstSlot, range, Except.mapError, ok_bind]

/-- The epoch check returns the first error from computing its bounds or testing its range. -/
theorem isWithinEpoch_eq_error_iff {epoch : Epoch} {currentTimeMs : UInt64}
    {error : ForkChoiceError} :
    store.isWithinEpoch config epoch currentTimeMs = .error error ↔
      (∃ fault, computeStartSlotAtEpoch preset epoch = .error fault ∧ .arith fault = error) ∨
        ∃ start, computeStartSlotAtEpoch preset epoch = .ok start ∧
          ((∃ fault, subChecked preset.SLOTS_PER_EPOCH 1 = .error fault ∧
              .arith fault = error) ∨
            ∃ slotRange, subChecked preset.SLOTS_PER_EPOCH 1 = .ok slotRange ∧
              store.isWithinSlotRange config start slotRange currentTimeMs = .error error) := by
  simp only [isWithinEpoch, bind_eq_error_iff, mapError_eq_error_iff, mapError_ok_iff]

/-- If both epoch checks succeed, the result is true when either check returns true. -/
theorem isCurrentOrPreviousEpoch_eq_ok_iff {epoch : Epoch} {currentTimeMs : UInt64}
    {within : Bool} :
    store.isCurrentOrPreviousEpoch config epoch currentTimeMs = .ok within ↔
      ∃ current next previous, store.isWithinEpoch config epoch currentTimeMs = .ok current ∧
        addChecked epoch 1 = .ok next ∧
        store.isWithinEpoch config next currentTimeMs = .ok previous ∧
        (current || previous) = within := by
  simp only [isCurrentOrPreviousEpoch, bind_ok_iff, mapError_ok_iff, pure, Except.pure,
    Except.ok.injEq]
  constructor
  · rintro ⟨current, h1, next, h2, previous, h3, h4⟩
    exact ⟨current, next, previous, h1, h2, h3, h4⟩
  · rintro ⟨current, next, previous, h1, h2, h3, h4⟩
    exact ⟨current, h1, next, h2, previous, h3, h4⟩

/-- The two-epoch check propagates the first error, even if the first epoch returns true. -/
theorem isCurrentOrPreviousEpoch_eq_error_iff {epoch : Epoch} {currentTimeMs : UInt64}
    {error : ForkChoiceError} :
    store.isCurrentOrPreviousEpoch config epoch currentTimeMs = .error error ↔
      store.isWithinEpoch config epoch currentTimeMs = .error error ∨
        ∃ current, store.isWithinEpoch config epoch currentTimeMs = .ok current ∧
          ((2 ^ 64 ≤ epoch.toNat + 1 ∧ .arith .overflow = error) ∨
            ∃ next, addChecked epoch 1 = .ok next ∧
              store.isWithinEpoch config next currentTimeMs = .error error) := by
  simp only [isCurrentOrPreviousEpoch, bind_eq_error_iff, mapError_eq_error_iff, mapError_ok_iff,
    pure, Except.pure, reduceCtorEq, and_false, exists_false, or_false, addChecked_error_iff,
    UInt64.toNat_one, and_assoc, exists_and_left, exists_eq_left]

end Store

end EthLib.Consensus
