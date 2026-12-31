module

public import EthLib.Base.Proofs.Nat
public import EthLib.Base.Proofs.Uint64
public import EthLib.Consensus.Time

/-!
# Proofs: slots, epochs and times

It proves how slots, epochs and times convert into each other.

Each conversion fails when its result leaves the 64-bit range.

A time in milliseconds before genesis has no slot.

Two times in seconds too large for milliseconds saturate to the same value, so they convert alike.

With slots of at least 2 ms, the latest slot leaves room for up to `2^63` more slots.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {config : Config} {preset : Preset}

/-- A slot no later than a representable boundary has a representable start time. -/
theorem exists_timeAtSlotMs_of_le {genesisTimeMs : UInt64} {slot last : Slot}
    {lastTime : UInt64}
    (le : slot ≤ last)
    (lastOk : computeTimeAtSlotMs config genesisTimeMs last = .ok lastTime) :
    ∃ start, computeTimeAtSlotMs config genesisTimeMs slot = .ok start ∧
      start.toNat = genesisTimeMs.toNat + slot.toNat * config.SLOT_DURATION_MS.toNat ∧
      start ≤ lastTime := by
  unfold computeTimeAtSlotMs at lastOk ⊢
  simp only [bind_ok_iff] at lastOk
  obtain ⟨offset, multiplied, added⟩ := lastOk
  obtain ⟨bound, offsetEq⟩ := mulChecked_ok_iff.mp multiplied
  obtain ⟨timeBound, timeEq⟩ := addChecked_ok_iff.mp added
  have productLe := Nat.mul_le_mul_right config.SLOT_DURATION_MS.toNat
    (UInt64.le_iff_toNat_le.mp le)
  have productBound : slot.toNat * config.SLOT_DURATION_MS.toNat < 2 ^ 64 := by omega
  have productEq := mulChecked_of_lt productBound
  have productNat := (mulChecked_ok_iff.mp productEq).2
  have sumBound : genesisTimeMs.toNat +
      (slot * config.SLOT_DURATION_MS).toNat < 2 ^ 64 := by omega
  have sumEq := addChecked_of_lt sumBound
  have sumNat := (addChecked_ok_iff.mp sumEq).2
  refine ⟨genesisTimeMs + slot * config.SLOT_DURATION_MS,
    ?_, by omega, UInt64.le_iff_toNat_le.mpr (by omega)⟩
  simp only [productEq, bind, Except.bind, sumEq]

/-- The first slot of an epoch exists exactly when it fits in 64 bits. -/
theorem computeStartSlotAtEpoch_ok_iff {epoch : Epoch} {slot : Slot} :
    computeStartSlotAtEpoch preset epoch = .ok slot ↔
      epoch.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 ∧
        slot.toNat = epoch.toNat * preset.SLOTS_PER_EPOCH.toNat :=
  mulChecked_ok_iff

/-- The epoch of slot zero is zero, at every preset. -/
theorem computeEpochAtSlot_zero : computeEpochAtSlot preset 0 = 0 :=
  UInt64.zero_div

/-- A slot's sync committee period is the slot divided by the slots per period, rounded down. -/
theorem toNat_computeSyncCommitteePeriodAtSlot (slot : Slot) :
    (computeSyncCommitteePeriodAtSlot preset slot).toNat =
      slot.toNat / (preset.SLOTS_PER_EPOCH.toNat *
        preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat) := by
  simp only [computeSyncCommitteePeriodAtSlot, computeSyncCommitteePeriod, computeEpochAtSlot,
    UInt64.toNat_div, Nat.div_div_eq_div_mul]

/-- A later slot is in the same sync committee period or a later one. -/
theorem computeSyncCommitteePeriodAtSlot_le_of_le {a b : Slot} (le : a ≤ b) :
    computeSyncCommitteePeriodAtSlot preset a ≤ computeSyncCommitteePeriodAtSlot preset b := by
  rw [UInt64.le_iff_toNat_le, toNat_computeSyncCommitteePeriodAtSlot,
    toNat_computeSyncCommitteePeriodAtSlot]
  exact Nat.div_le_div_right (UInt64.le_iff_toNat_le.mp le)

/-- The epoch of the first slot of an epoch is that epoch. -/
theorem computeEpochAtSlot_computeStartSlotAtEpoch {epoch : Epoch} {slot : Slot}
    (positive : 0 < preset.SLOTS_PER_EPOCH)
    (start : computeStartSlotAtEpoch preset epoch = .ok slot) :
    computeEpochAtSlot preset slot = epoch := by
  obtain ⟨-, value⟩ := computeStartSlotAtEpoch_ok_iff.mp start
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := UInt64.lt_iff_toNat_lt.mp positive
  rw [computeEpochAtSlot, ← UInt64.toNat_inj, UInt64.toNat_div, value,
    Nat.mul_div_cancel _ positive]

/-- A slot just before the first slot of the next epoch implies an epoch of at least one slot. -/
theorem slotsPerEpoch_pos_of_add_one_eq {epoch : Epoch} {first last : Slot}
    (start : computeStartSlotAtEpoch preset epoch = .ok first)
    (next : last.toNat + 1 = first.toNat + preset.SLOTS_PER_EPOCH.toNat) :
    0 < preset.SLOTS_PER_EPOCH.toNat := by
  have startNat := (computeStartSlotAtEpoch_ok_iff.mp start).2
  -- An epoch of no slots starts at 0, which leaves no slot before the next one.
  rcases Nat.eq_zero_or_pos preset.SLOTS_PER_EPOCH.toNat with zero | positive
  · rw [zero, Nat.mul_zero] at startNat
    omega
  · exact positive

/-- The slot just before the first slot of the next epoch is in this epoch. -/
theorem computeEpochAtSlot_of_add_one_eq {epoch : Epoch} {first last : Slot}
    (start : computeStartSlotAtEpoch preset epoch = .ok first)
    (next : last.toNat + 1 = first.toNat + preset.SLOTS_PER_EPOCH.toNat) :
    computeEpochAtSlot preset last = epoch := by
  have startNat := (computeStartSlotAtEpoch_ok_iff.mp start).2
  have positive := slotsPerEpoch_pos_of_add_one_eq start next
  rw [← UInt64.toNat_inj, computeEpochAtSlot, UInt64.toNat_div]
  exact Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)

/-- The epoch of a slot has a first slot: the slot rounded down to a multiple of the epoch. -/
theorem computeStartSlotAtEpoch_computeEpochAtSlot (slot : Slot) :
    computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) =
      .ok (slot / preset.SLOTS_PER_EPOCH * preset.SLOTS_PER_EPOCH) := by
  have fits : (slot / preset.SLOTS_PER_EPOCH).toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 := by
    rw [UInt64.toNat_div]
    exact Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) slot.toNat_lt
  refine computeStartSlotAtEpoch_ok_iff.mpr ⟨fits, ?_⟩
  rw [UInt64.toNat_mul, Nat.mod_eq_of_lt fits]
  rfl

/-- A slot with zero distance from its epoch's first slot equals that first slot. -/
theorem epoch_floor_eq_of_sub_eq_zero {slot : Slot}
    (boundary : slot - slot / preset.SLOTS_PER_EPOCH * preset.SLOTS_PER_EPOCH = 0) :
    slot / preset.SLOTS_PER_EPOCH * preset.SLOTS_PER_EPOCH = slot := by
  have floor := (computeStartSlotAtEpoch_ok_iff.mp
    (computeStartSlotAtEpoch_computeEpochAtSlot (preset := preset) slot)).2
  have le : (slot / preset.SLOTS_PER_EPOCH * preset.SLOTS_PER_EPOCH).toNat ≤ slot.toNat := by
    rw [floor, computeEpochAtSlot, UInt64.toNat_div]
    exact Nat.div_mul_le_self _ _
  have zero := congrArg UInt64.toNat boundary
  simp only [UInt64.toNat_sub, UInt64.toNat_zero] at zero
  have upper := slot.toNat_lt
  have lower := (slot / preset.SLOTS_PER_EPOCH * preset.SLOTS_PER_EPOCH).toNat_lt
  apply UInt64.toNat_inj.mp
  omega

/-- A slot lies in the epoch that starts at most one epoch's slots before it. -/
theorem computeStartSlotAtEpoch_le_lt {slot start : Slot}
    (positive : 0 < preset.SLOTS_PER_EPOCH)
    (first : computeStartSlotAtEpoch preset (computeEpochAtSlot preset slot) = .ok start) :
    start.toNat ≤ slot.toNat ∧ slot.toNat < start.toNat + preset.SLOTS_PER_EPOCH.toNat := by
  obtain ⟨-, value⟩ := computeStartSlotAtEpoch_ok_iff.mp first
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := UInt64.lt_iff_toNat_lt.mp positive
  rw [value, computeEpochAtSlot, UInt64.toNat_div]
  constructor
  · exact Nat.div_mul_le_self _ _
  · have := Nat.lt_div_mul_add (a := slot.toNat) positive
    exact this

/-- A later slot is in the same epoch or a later one. -/
theorem epoch_le_of_slot_le (a b : Slot) (le : a.toNat ≤ b.toNat) :
    (computeEpochAtSlot preset a).toNat ≤ (computeEpochAtSlot preset b).toNat := by
  simp only [computeEpochAtSlot, UInt64.toNat_div]
  exact Nat.div_le_div_right le

/-- A slot between two slots of one epoch is in that epoch. -/
theorem epoch_eq_of_between {low middle high : Slot} (lower : low ≤ middle)
    (upper : middle ≤ high)
    (same : computeEpochAtSlot preset high = computeEpochAtSlot preset low) :
    computeEpochAtSlot preset middle = computeEpochAtSlot preset low := by
  have first := epoch_le_of_slot_le (preset := preset) _ _ (UInt64.le_iff_toNat_le.mp lower)
  have second := epoch_le_of_slot_le (preset := preset) _ _ (UInt64.le_iff_toNat_le.mp upper)
  rw [same] at second
  exact UInt64.toNat_inj.mp (by omega)

/-- The first slot of an epoch no later than a slot's epoch is no later than the slot. -/
theorem computeStartSlotAtEpoch_le_of_epoch_le {epoch : Epoch} {boundary slot : Slot}
    (startOk : computeStartSlotAtEpoch preset epoch = .ok boundary)
    (le : epoch.toNat ≤ (computeEpochAtSlot preset slot).toNat) : boundary ≤ slot := by
  have value := (computeStartSlotAtEpoch_ok_iff.mp startOk).2
  rw [computeEpochAtSlot, UInt64.toNat_div] at le
  have := Nat.mul_le_mul_right preset.SLOTS_PER_EPOCH.toNat le
  have := Nat.div_mul_le_self slot.toNat preset.SLOTS_PER_EPOCH.toNat
  exact UInt64.le_iff_toNat_le.mpr (by omega)

/-- The clock reads a slot from its start time up to, but excluding, the start of the next slot.

The start of the next slot need not fit in 64 bits.

The interval is empty for a zero slot duration, so a read then fails. -/
theorem computeSlotAtTimeMs_ok_iff {genesisTimeMs timeMs : UInt64} {slot : Slot} :
    computeSlotAtTimeMs config genesisTimeMs timeMs = .ok slot ↔
      genesisTimeMs.toNat + slot.toNat * config.SLOT_DURATION_MS.toNat ≤ timeMs.toNat ∧
        timeMs.toNat < genesisTimeMs.toNat + (slot.toNat + 1) * config.SLOT_DURATION_MS.toNat := by
  unfold computeSlotAtTimeMs
  cases sub : subChecked timeMs genesisTimeMs with
  | error fault =>
    have before := (subChecked_error_iff.mp sub).2
    simp only [bind, Except.bind, reduceCtorEq, false_iff]
    omega
  | ok elapsed =>
    obtain ⟨started, difference⟩ := subChecked_ok_iff.mp sub
    rw [ok_bind, divChecked_ok_iff, ← UInt64.pos_iff_ne_zero, UInt64.lt_iff_toNat_lt,
      UInt64.toNat_zero]
    by_cases positive : 0 < config.SLOT_DURATION_MS.toNat
    · -- The quotient bounds the elapsed time between consecutive multiples of the duration.
      simp only [positive, true_and]
      rw [eq_comm, Nat.div_eq_iff positive, Nat.add_one_mul]
      omega
    · -- A zero duration leaves no time in the interval.
      have zero : config.SLOT_DURATION_MS.toNat = 0 := by omega
      simp only [zero, Nat.mul_zero, Nat.add_zero]
      omega

/-- A read fails in exactly two ways.

Before genesis, subtraction underflows even if the slot duration is zero.

From genesis on, a read fails, with division by zero, exactly when the slot duration is zero. -/
theorem computeSlotAtTimeMs_error_iff {genesisTimeMs timeMs : UInt64} {fault : ArithError} :
    computeSlotAtTimeMs config genesisTimeMs timeMs = .error fault ↔
      (fault = .underflow timeMs genesisTimeMs ∧ timeMs < genesisTimeMs) ∨
      (fault = .divisionByZero ∧ genesisTimeMs ≤ timeMs ∧
        config.SLOT_DURATION_MS = 0) := by
  simp only [computeSlotAtTimeMs, bind_eq_error_iff, subChecked_error_iff, subChecked_ok_iff,
    divChecked_error_iff, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]
  refine or_congr_right ?_
  constructor
  · rintro ⟨_, ⟨started, _⟩, error, zero⟩
    exact ⟨error, started, zero⟩
  · rintro ⟨error, started, zero⟩
    exact ⟨timeMs - genesisTimeMs,
      ⟨started, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr started)⟩, error, zero⟩

/-- A time before the next slot maps to the slot whose start time it follows. -/
theorem computeSlotAtTimeMs_inside {genesisTimeMs startTime timeMs due : UInt64} {slot : Slot}
    (start : computeTimeAtSlotMs config genesisTimeMs slot = .ok startTime)
    (time : timeMs.toNat = startTime.toNat + due.toNat)
    (inside : due < config.SLOT_DURATION_MS) :
    computeSlotAtTimeMs config genesisTimeMs timeMs = .ok slot := by
  unfold computeTimeAtSlotMs at start
  simp only [bind_ok_iff] at start
  obtain ⟨offset, product, sum⟩ := start
  have offsetValue := (mulChecked_ok_iff.mp product).2
  have startValue := (addChecked_ok_iff.mp sum).2
  have below := UInt64.lt_iff_toNat_lt.mp inside
  rw [computeSlotAtTimeMs_ok_iff, Nat.add_one_mul]
  omega

/-- The epoch of an activation or an exit exists exactly when it fits in 64 bits.

It is then one epoch, then the seed lookahead, after the given epoch. -/
theorem computeActivationExitEpoch_ok_iff {epoch result : Epoch} :
    computeActivationExitEpoch preset epoch = .ok result ↔
      epoch.toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat < 2 ^ 64 ∧
        result.toNat = epoch.toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat := by
  unfold computeActivationExitEpoch
  cases next : addChecked epoch 1 with
  | error fault =>
    have : ¬ epoch.toNat + 1 < 2 ^ 64 := Nat.not_lt.mpr (addChecked_error_iff.mp next).2
    simp only [bind, Except.bind, reduceCtorEq, false_iff, not_and]
    omega
  | ok after =>
    obtain ⟨-, value⟩ := addChecked_ok_iff.mp next
    simp only [bind, Except.bind, addChecked_ok_iff, value, UInt64.toNat_one]

/-- The start time of a slot, in milliseconds, maps back to the slot. -/
theorem computeSlotAtTimeMs_computeTimeAtSlotMs {genesisTimeMs timeMs : UInt64} {slot : Slot}
    (positive : 0 < config.SLOT_DURATION_MS)
    (start : computeTimeAtSlotMs config genesisTimeMs slot = .ok timeMs) :
    computeSlotAtTimeMs config genesisTimeMs timeMs = .ok slot :=
  computeSlotAtTimeMs_inside (due := 0) start (by simp) positive

/-- A matching slot-start read bounds the genesis offset by one slot duration. -/
theorem genesis_offset_of_slot_start {genesis actual : UInt64}
    {slot : Slot} {begin : UInt64}
    (slots : 0 < config.SLOT_DURATION_MS)
    (beginOk : computeTimeAtSlotMs config genesis slot = .ok begin)
    (slotOk : computeSlotAtTimeMs config actual begin = .ok slot) :
    actual.toNat ≤ genesis.toNat ∧
      genesis.toNat < actual.toNat + config.SLOT_DURATION_MS.toNat := by
  simp only [computeTimeAtSlotMs, bind_ok_iff] at beginOk
  obtain ⟨offset, offsetOk, summed⟩ := beginOk
  have offsetNat := (mulChecked_ok_iff.mp offsetOk).2
  have beginNat := (addChecked_ok_iff.mp summed).2
  simp only [computeSlotAtTimeMs, bind_ok_iff] at slotOk
  obtain ⟨elapsed, elapsedOk, divided⟩ := slotOk
  have elapsedNat := (subChecked_ok_iff.mp elapsedOk).2
  have elapsedBound := (subChecked_ok_iff.mp elapsedOk).1
  have quotient := (divChecked_ok_iff.mp divided).2
  have positive := UInt64.lt_iff_toNat_lt.mp slots
  have lower := Nat.div_mul_le_self elapsed.toNat config.SLOT_DURATION_MS.toNat
  have upper := Nat.lt_mul_div_succ elapsed.toNat positive
  rw [← quotient] at lower upper
  rw [Nat.mul_comm, Nat.add_mul, Nat.one_mul] at upper
  omega

/-- The same sub-slot genesis offset preserves the slot read at every slot start. -/
theorem slot_at_start_of_genesis_offset {genesis actual : UInt64}
    {slot : Slot} {begin : UInt64}
    (slots : 0 < config.SLOT_DURATION_MS)
    (beginOk : computeTimeAtSlotMs config genesis slot = .ok begin)
    (offset : actual.toNat ≤ genesis.toNat ∧
      genesis.toNat < actual.toNat + config.SLOT_DURATION_MS.toNat) :
    computeSlotAtTimeMs config actual begin = .ok slot := by
  have parsed := beginOk
  simp only [computeTimeAtSlotMs, bind_ok_iff] at parsed
  obtain ⟨distance, distanceOk, summed⟩ := parsed
  have distanceNat := (mulChecked_ok_iff.mp distanceOk).2
  have beginNat := (addChecked_ok_iff.mp summed).2
  have low : actual ≤ begin := UInt64.le_iff_toNat_le.mpr (by omega)
  have elapsedNat : (begin - actual).toNat = begin.toNat - actual.toNat :=
    UInt64.toNat_sub_of_le _ _ low
  have quotient : (begin - actual).toNat / config.SLOT_DURATION_MS.toNat = slot.toNat := by
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [Nat.add_mul, Nat.one_mul]
      omega
  unfold computeSlotAtTimeMs
  rw [subChecked_ok_iff.mpr ⟨low, elapsedNat⟩]
  simp only [bind, Except.bind]
  exact divChecked_ok_iff.mpr ⟨by intro zero; simp [zero] at slots, quotient.symm⟩

/-- The slot at a time does not decrease as the time grows. -/
theorem computeSlotAtTimeMs_mono {genesisTimeMs timeMs laterMs : UInt64} {slot later : Slot}
    (le : timeMs ≤ laterMs)
    (current : computeSlotAtTimeMs config genesisTimeMs timeMs = .ok slot)
    (next : computeSlotAtTimeMs config genesisTimeMs laterMs = .ok later) : slot ≤ later := by
  obtain ⟨lower, -⟩ := computeSlotAtTimeMs_ok_iff.mp current
  obtain ⟨-, upper⟩ := computeSlotAtTimeMs_ok_iff.mp next
  have := UInt64.le_iff_toNat_le.mp le
  rw [UInt64.le_iff_toNat_le, ← Nat.lt_add_one_iff]
  exact Nat.lt_of_mul_lt_mul_right (a := config.SLOT_DURATION_MS.toNat) (by omega)

/-- The slot at a time is at most the largest 64-bit integer divided by the slot duration. -/
theorem computeSlotAtTimeMs_le {genesisTimeMs timeMs : UInt64} {slot : Slot}
    (ok : computeSlotAtTimeMs config genesisTimeMs timeMs = .ok slot) :
    slot.toNat ≤ (2 ^ 64 - 1) / config.SLOT_DURATION_MS.toNat := by
  obtain ⟨lower, upper⟩ := computeSlotAtTimeMs_ok_iff.mp ok
  rw [Nat.add_one_mul] at upper
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  have := timeMs.toNat_lt
  omega

/-- At 2 ms or more per slot, the latest clock slot leaves room for up to `2^63` more slots. -/
theorem two_pow_64_sub_one_div_add_lt {durationMs window : Nat}
    (duration : 2 ≤ durationMs) (bounded : window ≤ 2 ^ 63) :
    (2 ^ 64 - 1) / durationMs + window < 2 ^ 64 := by
  -- The largest quotient occurs at 2 ms per slot.
  have quotient : (2 ^ 64 - 1) / durationMs ≤ 2 ^ 63 - 1 :=
    Nat.div_le_div_left duration (by decide)
  exact Nat.lt_of_le_of_lt (Nat.add_le_add quotient bounded) (by decide)

/-- The latest slot of the mainnet clock leaves room for one more epoch. -/
theorem latest_slot_add_epoch_lt_mainnet :
    (2 ^ 64 - 1) / Config.mainnet.SLOT_DURATION_MS.toNat +
      Preset.mainnet.SLOTS_PER_EPOCH.toNat < 2 ^ 64 :=
  two_pow_64_sub_one_div_add_lt (by decide) (by decide)

/-- The latest slot of the minimal clock leaves room for one more epoch. -/
theorem latest_slot_add_epoch_lt_minimal :
    (2 ^ 64 - 1) / Config.minimal.SLOT_DURATION_MS.toNat +
      Preset.minimal.SLOTS_PER_EPOCH.toNat < 2 ^ 64 :=
  two_pow_64_sub_one_div_add_lt (by decide) (by decide)

/-- The latest slot of the mainnet clock leaves room for the window of recorded block roots. -/
theorem latest_slot_add_roots_lt_mainnet :
    (2 ^ 64 - 1) / Config.mainnet.SLOT_DURATION_MS.toNat +
      Preset.mainnet.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64 :=
  two_pow_64_sub_one_div_add_lt (by decide) (by decide)

/-- The latest slot of the minimal clock leaves room for the window of recorded block roots. -/
theorem latest_slot_add_roots_lt_minimal :
    (2 ^ 64 - 1) / Config.minimal.SLOT_DURATION_MS.toNat +
      Preset.minimal.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64 :=
  two_pow_64_sub_one_div_add_lt (by decide) (by decide)

/-- If a window fits after the latest clock slot, it fits after any slot up to the current one. -/
theorem slot_add_window_lt_of_le_slotAtTime {genesisTimeMs timeMs : UInt64}
    {slot current : Slot} {window : Nat}
    (currentOk : computeSlotAtTimeMs config genesisTimeMs timeMs = .ok current)
    (before : slot.toNat ≤ current.toNat)
    (room : (2 ^ 64 - 1) / config.SLOT_DURATION_MS.toNat + window < 2 ^ 64) :
    slot.toNat + window < 2 ^ 64 := by
  have bounded := Nat.le_trans before (computeSlotAtTimeMs_le currentOk)
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_right bounded window) room

/-- A slot no later than the slot at a time starts by that time. -/
theorem slotStart_le_of_slotAtTime {genesisTimeMs timeMs : UInt64} {current target : Slot}
    (currentOk : computeSlotAtTimeMs config genesisTimeMs timeMs = .ok current)
    (before : target ≤ current) :
    ∃ targetTime, computeTimeAtSlotMs config genesisTimeMs target = .ok targetTime ∧
      targetTime.toNat ≤ timeMs.toNat := by
  simp only [computeSlotAtTimeMs, bind_ok_iff] at currentOk
  obtain ⟨elapsed, elapsedOk, quotient⟩ := currentOk
  obtain ⟨_, elapsedNat⟩ := subChecked_ok_iff.mp elapsedOk
  obtain ⟨_, quotientNat⟩ := divChecked_ok_iff.mp quotient
  have floor := Nat.div_mul_le_self elapsed.toNat config.SLOT_DURATION_MS.toNat
  have targetLe := Nat.mul_le_mul_right config.SLOT_DURATION_MS.toNat
    (UInt64.le_iff_toNat_le.mp before)
  rw [quotientNat] at targetLe
  have clock := timeMs.toNat_lt
  have productFits : target.toNat * config.SLOT_DURATION_MS.toNat < 2 ^ 64 := by omega
  have productOk := mulChecked_of_lt productFits
  have productNat := (mulChecked_ok_iff.mp productOk).2
  have sumFits : genesisTimeMs.toNat + (target * config.SLOT_DURATION_MS).toNat < 2 ^ 64 := by
    rw [productNat]
    omega
  have sumOk := addChecked_of_lt sumFits
  refine ⟨_, by simp only [computeTimeAtSlotMs, productOk, bind, Except.bind]; exact sumOk, ?_⟩
  rw [(addChecked_ok_iff.mp sumOk).2, productNat]
  omega

/-- The slot after a slot before the slot at a time exists, and starts by that time. -/
theorem nextSlotStart_le_of_slotAtTime {genesisTimeMs timeMs : UInt64} {slot current : Slot}
    (currentOk : computeSlotAtTimeMs config genesisTimeMs timeMs = .ok current)
    (before : slot < current) :
    addChecked slot 1 = .ok (slot + 1) ∧ ∃ following,
      computeTimeAtSlotMs config genesisTimeMs (slot + 1) = .ok following ∧
      following.toNat ≤ timeMs.toNat := by
  have lt := UInt64.lt_iff_toNat_lt.mp before
  have bound := current.toNat_lt
  have nextNat : (slot + 1).toNat = slot.toNat + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_one]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨addChecked_ok_iff.mpr ⟨by simp only [UInt64.toNat_one]; omega, nextNat⟩, ?_⟩
  exact slotStart_le_of_slotAtTime currentOk (UInt64.le_iff_toNat_le.mpr (by rw [nextNat]; omega))

/-- A whole number of seconds that fits keeps its value, in milliseconds.

It fits when it is at most the largest 64-bit integer divided by 1000. -/
theorem toNat_secondsToMilliseconds {seconds : UInt64} (fits : seconds ≤ UINT64_MAX / 1000) :
    (secondsToMilliseconds seconds).toNat = seconds.toNat * 1000 := by
  have max : UINT64_MAX.toNat = 2 ^ 64 - 1 := by decide
  have thousand : (1000 : UInt64).toNat = 1000 := rfl
  have fits' : seconds.toNat ≤ (2 ^ 64 - 1) / 1000 := by
    have := UInt64.le_iff_toNat_le.mp fits
    rwa [UInt64.toNat_div, max, thousand] at this
  have notLt : ¬ UINT64_MAX / 1000 < seconds := UInt64.not_lt.mpr fits
  simp only [secondsToMilliseconds, notLt, ↓reduceIte]
  rw [UInt64.toNat_mul, thousand]
  exact Nat.mod_eq_of_lt (by omega)

/-- A time in seconds converts to `2^64 - 1` milliseconds exactly when it saturates.

It saturates above `floor((2^64 - 1) / 1000)` seconds.

No multiple of 1000 is `2^64 - 1`, so only a saturated time gives that value. -/
theorem secondsToMilliseconds_eq_max_iff {seconds : UInt64} :
    secondsToMilliseconds seconds = UINT64_MAX ↔ UINT64_MAX / 1000 < seconds := by
  refine ⟨fun saturated => Classical.byContradiction fun fits => ?_, fun above => ?_⟩
  · have value := toNat_secondsToMilliseconds (UInt64.not_lt.mp fits)
    have max : UINT64_MAX.toNat = 2 ^ 64 - 1 := by decide
    rw [saturated, max] at value
    omega
  · simp only [secondsToMilliseconds, above, ↓reduceIte]

/-- If genesis and the queried time both saturate in milliseconds, no time elapses between them.

A positive slot duration then gives slot zero, even when the queried time precedes genesis. -/
theorem computeSlotAtTime_of_saturation {genesisTime time : UInt64}
    (genesis : UINT64_MAX / 1000 < genesisTime) (queried : UINT64_MAX / 1000 < time)
    (positive : 0 < config.SLOT_DURATION_MS) :
    computeSlotAtTime config genesisTime time = .ok 0 := by
  have duration : config.SLOT_DURATION_MS ≠ 0 := fun zero => by simp [zero] at positive
  simp [computeSlotAtTime, secondsToMilliseconds_eq_max_iff.mpr genesis,
    secondsToMilliseconds_eq_max_iff.mpr queried, computeSlotAtTimeMs, subChecked,
    divChecked, duration, bind, Except.bind]

/-- If genesis saturates, slot zero starts at `floor((2^64 - 1) / 1000)` seconds, before genesis. -/
theorem computeTimeAtSlot_zero_of_saturation {genesisTime : UInt64}
    (genesis : UINT64_MAX / 1000 < genesisTime) :
    computeTimeAtSlot config genesisTime 0 = .ok (UINT64_MAX / 1000) := by
  have fits : UINT64_MAX.toNat + (0 : UInt64).toNat < 2 ^ 64 := by
    simpa only [UInt64.toNat_zero, Nat.add_zero] using UINT64_MAX.toNat_lt
  simp [computeTimeAtSlot, computeTimeAtSlotMs, secondsToMilliseconds_eq_max_iff.mpr genesis,
    mulChecked, addChecked_of_lt fits, millisecondsToSeconds, bind, Except.bind, pure, Except.pure]

/-- If genesis saturates, the start of every later slot overflows for a positive slot duration. -/
theorem computeTimeAtSlot_of_saturation {genesisTime : UInt64} {slot : Slot}
    (genesis : UINT64_MAX / 1000 < genesisTime) (later : slot ≠ 0)
    (positive : 0 < config.SLOT_DURATION_MS) :
    computeTimeAtSlot config genesisTime slot = .error .overflow := by
  have max : UINT64_MAX.toNat = 2 ^ 64 - 1 := by decide
  have duration := UInt64.lt_iff_toNat_lt.mp positive
  have slotPos : 0 < slot.toNat := by
    have := mt UInt64.toNat_inj.mp later
    simp only [UInt64.toNat_zero] at this duration
    omega
  simp only [UInt64.toNat_zero] at duration
  unfold computeTimeAtSlot computeTimeAtSlotMs
  rw [secondsToMilliseconds_eq_max_iff.mpr genesis]
  by_cases fits : slot.toNat * config.SLOT_DURATION_MS.toNat < 2 ^ 64
  · -- The offset fits, and is at least one millisecond past the largest value.
    have over : ¬ UINT64_MAX.toNat + (slot * config.SLOT_DURATION_MS).toNat < 2 ^ 64 := by
      rw [UInt64.toNat_mul, Nat.mod_eq_of_lt fits, max]
      have := Nat.mul_pos slotPos duration
      omega
    simp only [mulChecked_of_lt fits, addChecked, over, ↓reduceIte, bind, Except.bind]
  · -- The offset itself overflows.
    simp [mulChecked, fits, bind, Except.bind]

/-- The start time of a slot, in seconds, maps back to the slot. -/
theorem computeSlotAtTime_computeTimeAtSlot {genesisTime time : UInt64} {slot : Slot}
    -- A slot lasts a positive number of milliseconds.
    (positive : 0 < config.SLOT_DURATION_MS)
    -- A slot lasts whole seconds; at 500 milliseconds, slots 2 and 3 would start in one second.
    (whole : config.SLOT_DURATION_MS % 1000 = 0)
    -- The time of genesis fits in milliseconds, since a time that does not fit saturates.
    (genesis : genesisTime ≤ UINT64_MAX / 1000)
    -- The slot starts at `time`, in seconds.
    (start : computeTimeAtSlot config genesisTime slot = .ok time) :
    -- The slot at `time` is `slot`.
    computeSlotAtTime config genesisTime time = .ok slot := by
  have genesisMs := toNat_secondsToMilliseconds genesis
  have max : UINT64_MAX.toNat = 2 ^ 64 - 1 := by decide
  have thousand : (1000 : UInt64).toNat = 1000 := rfl
  -- The slot lasts `1000 * k` milliseconds, that is `k` seconds.
  obtain ⟨k, hk⟩ : ∃ k, config.SLOT_DURATION_MS.toNat = 1000 * k := by
    refine ⟨config.SLOT_DURATION_MS.toNat / 1000, ?_⟩
    have := congrArg UInt64.toNat whole
    rw [UInt64.toNat_mod, thousand] at this
    simp only [UInt64.toNat_zero] at this
    omega
  unfold computeTimeAtSlot at start
  cases started : computeTimeAtSlotMs config (secondsToMilliseconds genesisTime) slot with
  | error fault => simp [started, bind, Except.bind] at start
  | ok timeMs =>
    simp only [started, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at start
    -- The start in milliseconds is a whole number of seconds, so it survives the round trip.
    have wholeMs : timeMs.toNat = 1000 * (genesisTime.toNat + slot.toNat * k) := by
      have started' := started
      unfold computeTimeAtSlotMs at started'
      cases product : mulChecked slot config.SLOT_DURATION_MS with
      | error fault => simp [product, bind, Except.bind] at started'
      | ok offset =>
        simp only [product, bind, Except.bind] at started'
        obtain ⟨-, offsetValue⟩ := mulChecked_ok_iff.mp product
        obtain ⟨-, timeValue⟩ := addChecked_ok_iff.mp started'
        rw [genesisMs] at timeValue
        rw [hk] at offsetValue
        rw [timeValue, offsetValue, Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm genesisTime.toNat]
    have timeNat : time.toNat = genesisTime.toNat + slot.toNat * k := by
      rw [← start, millisecondsToSeconds, UInt64.toNat_div, thousand]
      omega
    have timeLe : time ≤ UINT64_MAX / 1000 := by
      apply UInt64.le_iff_toNat_le.mpr
      rw [UInt64.toNat_div, max, thousand]
      have := timeMs.toNat_lt
      omega
    have back : secondsToMilliseconds time = timeMs := by
      apply UInt64.toNat_inj.mp
      rw [toNat_secondsToMilliseconds timeLe, timeNat, wholeMs]
      omega
    rw [computeSlotAtTime, back]
    exact computeSlotAtTimeMs_computeTimeAtSlotMs positive started

/-- A part of a slot exists exactly when the sum that it divides fits in 64 bits.

That sum is the basis points times the slot, plus half the basis points of a whole.

The part is that sum divided by the basis points of a whole. -/
theorem getSlotComponentDurationMs_ok_iff {basisPoints duration : UInt64} :
    getSlotComponentDurationMs config basisPoints = .ok duration ↔
      basisPoints.toNat * config.SLOT_DURATION_MS.toNat + 5000 < 2 ^ 64 ∧
        duration.toNat = (basisPoints.toNat * config.SLOT_DURATION_MS.toNat + 5000) / 10000 := by
  unfold getSlotComponentDurationMs
  have half : (BASIS_POINTS / 2).toNat = 5000 := rfl
  cases product : mulChecked basisPoints config.SLOT_DURATION_MS with
  | error fault =>
    have : ¬ basisPoints.toNat * config.SLOT_DURATION_MS.toNat < 2 ^ 64 :=
      Nat.not_lt.mpr (mulChecked_error_iff.mp product).2
    simp only [bind, Except.bind, reduceCtorEq, false_iff, not_and]
    omega
  | ok value =>
    obtain ⟨-, product⟩ := mulChecked_ok_iff.mp product
    cases sum : addChecked value (BASIS_POINTS / 2) with
    | error fault =>
      have : ¬ value.toNat + (BASIS_POINTS / 2).toNat < 2 ^ 64 := fun fits => by
        rw [addChecked_of_lt fits] at sum
        cases sum
      rw [half, product] at this
      simp only [bind, Except.bind, sum, reduceCtorEq, false_iff, not_and]
      omega
    | ok total =>
      obtain ⟨fits, total⟩ := addChecked_ok_iff.mp sum
      rw [half, product] at fits total
      simp only [bind, Except.bind, sum, pure, Except.pure, Except.ok.injEq, fits, true_and]
      rw [← UInt64.toNat_inj, UInt64.toNat_div, total]
      exact ⟨Eq.symm, Eq.symm⟩

/-- More basis points give at least as long a part of the slot. -/
theorem getSlotComponentDurationMs_mono {small large shorter longer : UInt64}
    (le : small ≤ large)
    (first : getSlotComponentDurationMs config small = .ok shorter)
    (second : getSlotComponentDurationMs config large = .ok longer) : shorter ≤ longer := by
  obtain ⟨-, shorter⟩ := getSlotComponentDurationMs_ok_iff.mp first
  obtain ⟨-, longer⟩ := getSlotComponentDurationMs_ok_iff.mp second
  rw [UInt64.le_iff_toNat_le, shorter, longer]
  exact Nat.div_le_div_right
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (UInt64.le_iff_toNat_le.mp le)) _)

/-- A part ends before the slot does when the missing basis points times the slot exceed 5000.

Rounding then cannot reach the whole slot. -/
theorem getSlotComponentDurationMs_lt {basisPoints duration : UInt64}
    (room : 5000 < (10000 - basisPoints.toNat) * config.SLOT_DURATION_MS.toNat)
    (ok : getSlotComponentDurationMs config basisPoints = .ok duration) :
    duration < config.SLOT_DURATION_MS := by
  obtain ⟨-, value⟩ := getSlotComponentDurationMs_ok_iff.mp ok
  rw [UInt64.lt_iff_toNat_lt, value, Nat.div_lt_iff_lt_mul (by decide)]
  -- The part is `b * S + 5000` over `10000`, and the room keeps that sum below `10000 * S`.
  rw [Nat.sub_mul] at room
  rw [Nat.mul_comm config.SLOT_DURATION_MS.toNat]
  omega

/-- Before Gloas, an attestation is due at the part that the configuration gives before Gloas. -/
theorem getAttestationDueMs_of_lt {fork : Fork} (before : fork < .glamsterdam) :
    getAttestationDueMs config fork =
      getSlotComponentDurationMs config config.ATTESTATION_DUE_BPS := by
  have later : ¬ fork ≥ .glamsterdam := Nat.not_le_of_lt before
  simp only [getAttestationDueMs, later, ↓reduceIte]

/-- Before Gloas, an aggregate is due at the part that the configuration gives before Gloas. -/
theorem getAggregateDueMs_of_lt {fork : Fork} {position : UInt64} (before : fork < .glamsterdam) :
    getAggregateDueMs config fork position =
      getSlotComponentDurationMs config config.AGGREGATE_DUE_BPS := by
  have later : ¬ fork ≥ .glamsterdam := Nat.not_le_of_lt before
  have early : ¬ fork ≥ .pq := fun pq => later (Nat.le_trans (by decide) pq)
  simp only [getAggregateDueMs, later, early, ↓reduceIte]

/-- Before PQ, the time at which an aggregate is due does not read the position. -/
theorem getAggregateDueMs_of_lt_pq {fork : Fork} {position : UInt64} (before : fork < .pq) :
    getAggregateDueMs config fork position = getAggregateDueMs config fork 0 := by
  have early : ¬ fork ≥ .pq := Nat.not_le_of_lt before
  simp only [getAggregateDueMs, early, ↓reduceIte]

/-- From PQ, an aggregate is due at its part of the slot plus the delay of the position. -/
theorem getAggregateDueMs_of_pq_le {fork : Fork} {position : UInt64} (pq : .pq ≤ fork) :
    getAggregateDueMs config fork position = (do
      let delay ← getAggregatorDelayMs config position
      addChecked (← getSlotComponentDurationMs config config.AGGREGATE_DUE_BPS_PQ) delay) := by
  simp only [getAggregateDueMs, show fork ≥ .pq from pq, ↓reduceIte]

/-- From PQ, an aggregator stops collecting votes no later than its aggregate is due.

This needs the part of the cutoff at most the part at which aggregates are due. -/
theorem getAggregationCutoffMs_le_getAggregateDueMs {fork : Fork} {position cutoff due : UInt64}
    (pq : .pq ≤ fork) (le : config.AGGREGATION_CUTOFF_BPS ≤ config.AGGREGATE_DUE_BPS_PQ)
    (stopped : getAggregationCutoffMs config position = .ok cutoff)
    (dueOk : getAggregateDueMs config fork position = .ok due) : cutoff ≤ due := by
  rw [getAggregateDueMs_of_pq_le pq] at dueOk
  unfold getAggregationCutoffMs at stopped
  -- Both add the same delay to their part of the slot.
  obtain ⟨delay, delayed, dueOk⟩ := bind_ok_iff.mp dueOk
  obtain ⟨delay', delayed', stopped⟩ := bind_ok_iff.mp stopped
  rw [delayed, Except.ok.injEq] at delayed'
  subst delayed'
  obtain ⟨duePart, duePartOk, dueOk⟩ := bind_ok_iff.mp dueOk
  obtain ⟨cutoffPart, cutoffPartOk, stopped⟩ := bind_ok_iff.mp stopped
  have parts := getSlotComponentDurationMs_mono le cutoffPartOk duePartOk
  rw [addChecked_ok_iff] at dueOk stopped
  rw [UInt64.le_iff_toNat_le] at parts ⊢
  omega

/-- Before Gloas, a sync committee message is due at the part given before Gloas. -/
theorem getSyncMessageDueMs_of_lt {fork : Fork} (before : fork < .glamsterdam) :
    getSyncMessageDueMs config fork =
      getSlotComponentDurationMs config config.SYNC_MESSAGE_DUE_BPS := by
  have later : ¬ fork ≥ .glamsterdam := Nat.not_le_of_lt before
  simp only [getSyncMessageDueMs, later, ↓reduceIte]

/-- Before Gloas, a sync committee contribution is due at the part given before Gloas. -/
theorem getContributionDueMs_of_lt {fork : Fork} (before : fork < .glamsterdam) :
    getContributionDueMs config fork =
      getSlotComponentDurationMs config config.CONTRIBUTION_DUE_BPS := by
  have later : ¬ fork ≥ .glamsterdam := Nat.not_le_of_lt before
  simp only [getContributionDueMs, later, ↓reduceIte]

/-- From Gloas, a sync committee message is due at the part that Gloas gives. -/
theorem getSyncMessageDueMs_of_gloas {fork : Fork} (gloas : .glamsterdam ≤ fork) :
    getSyncMessageDueMs config fork =
      getSlotComponentDurationMs config config.SYNC_MESSAGE_DUE_BPS_GLOAS := by
  simp only [getSyncMessageDueMs, ge_iff_le, gloas, ↓reduceIte]

/-- From Gloas, a sync committee contribution is due at the part that Gloas gives. -/
theorem getContributionDueMs_of_gloas {fork : Fork} (gloas : .glamsterdam ≤ fork) :
    getContributionDueMs config fork =
      getSlotComponentDurationMs config config.CONTRIBUTION_DUE_BPS_GLOAS := by
  simp only [getContributionDueMs, ge_iff_le, gloas, ↓reduceIte]

/-- A time of `t` milliseconds is `floor(t / 1000)` whole seconds. -/
theorem toNat_millisecondsToSeconds (milliseconds : UInt64) :
    (millisecondsToSeconds milliseconds).toNat = milliseconds.toNat / 1000 := by
  simp [millisecondsToSeconds, UInt64.toNat_div]

/-- From Gloas, the attestation, the payload and the payload attestation fall due in that order. -/
theorem gloas_deadlines_ordered {fork : Fork} {attestation payload payloadAttestation : UInt64}
    -- The fork is Gloas or later.
    (gloas : fork ≥ .glamsterdam)
    -- The configuration puts the attestation no later than the payload, in basis points.
    (first : config.ATTESTATION_DUE_BPS_GLOAS ≤ config.PAYLOAD_DUE_BPS)
    -- The configuration puts the payload no later than the payload attestation.
    (second : config.PAYLOAD_DUE_BPS ≤ config.PAYLOAD_ATTESTATION_DUE_BPS)
    -- The slot leaves more than half a millisecond after the last deadline, for rounding.
    (room : 5000 <
      (10000 - config.PAYLOAD_ATTESTATION_DUE_BPS.toNat) * config.SLOT_DURATION_MS.toNat)
    -- The attestation deadline, in milliseconds, is computed.
    (attestationOk : getAttestationDueMs config fork = .ok attestation)
    -- The payload deadline, in milliseconds, is computed.
    (payloadOk : getPayloadDueMs config = .ok payload)
    -- The payload attestation deadline, in milliseconds, is computed.
    (payloadAttestationOk : getPayloadAttestationDueMs config = .ok payloadAttestation) :
    -- The attestation falls due no later than the payload.
    attestation ≤ payload ∧
      -- The payload falls due no later than the payload attestation.
      payload ≤ payloadAttestation ∧
      -- The payload attestation falls due within the slot.
      payloadAttestation < config.SLOT_DURATION_MS := by
  simp only [getAttestationDueMs, gloas, ↓reduceIte] at attestationOk
  exact ⟨getSlotComponentDurationMs_mono first attestationOk payloadOk,
    getSlotComponentDurationMs_mono second payloadOk payloadAttestationOk,
    getSlotComponentDurationMs_lt room payloadAttestationOk⟩

/-- A part of the slot exists when a larger part does not overflow. -/
theorem getSlotComponentDurationMs_ok_of_le {small large : UInt64} (le : small ≤ large)
    (fits : large.toNat * config.SLOT_DURATION_MS.toNat + 5000 < 2 ^ 64) :
    ∃ duration, getSlotComponentDurationMs config small = .ok duration := by
  have le : small.toNat ≤ large.toNat := UInt64.le_iff_toNat_le.mp le
  have fits' : small.toNat * config.SLOT_DURATION_MS.toNat + 5000 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right _ le) _) fits
  refine ⟨UInt64.ofNat ((small.toNat * config.SLOT_DURATION_MS.toNat + 5000) / 10000), ?_⟩
  refine getSlotComponentDurationMs_ok_iff.mpr ⟨fits', ?_⟩
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) fits')]

/-- On mainnet and on the minimal configuration, from Gloas, three messages fall due in order. -/
theorem gloas_deadlines_ordered_of_named {fork : Fork}
    -- The fork is Gloas or later.
    (gloas : fork ≥ .glamsterdam)
    -- The configuration is mainnet or minimal.
    (named : config = .mainnet ∨ config = .minimal) :
    -- There are three deadlines, in milliseconds.
    ∃ attestation payload payloadAttestation,
      -- The attestation deadline is computed.
      getAttestationDueMs config fork = .ok attestation ∧
      -- The payload deadline is computed.
      getPayloadDueMs config = .ok payload ∧
      -- The payload attestation deadline is computed.
      getPayloadAttestationDueMs config = .ok payloadAttestation ∧
      -- The attestation falls due no later than the payload.
      attestation ≤ payload ∧
      -- The payload falls due no later than the payload attestation.
      payload ≤ payloadAttestation ∧
      -- The payload attestation falls due within the slot.
      payloadAttestation < config.SLOT_DURATION_MS := by
  have values : config.ATTESTATION_DUE_BPS_GLOAS ≤ config.PAYLOAD_DUE_BPS ∧
      config.PAYLOAD_DUE_BPS ≤ config.PAYLOAD_ATTESTATION_DUE_BPS ∧
      5000 < (10000 - config.PAYLOAD_ATTESTATION_DUE_BPS.toNat) * config.SLOT_DURATION_MS.toNat ∧
      config.PAYLOAD_ATTESTATION_DUE_BPS.toNat * config.SLOT_DURATION_MS.toNat + 5000 < 2 ^ 64 := by
    rcases named with rfl | rfl <;> decide
  obtain ⟨first, second, room, fits⟩ := values
  obtain ⟨payloadAttestation, payloadAttestationOk⟩ :=
    getSlotComponentDurationMs_ok_of_le (UInt64.le_refl _) fits
  obtain ⟨payload, payloadOk⟩ := getSlotComponentDurationMs_ok_of_le second fits
  obtain ⟨attestation, attestationOk⟩ :=
    getSlotComponentDurationMs_ok_of_le (UInt64.le_trans first second) fits
  have attestationOk : getAttestationDueMs config fork = .ok attestation := by
    simp only [getAttestationDueMs, gloas, ↓reduceIte, attestationOk]
  exact ⟨attestation, payload, payloadAttestation, attestationOk, payloadOk, payloadAttestationOk,
    gloas_deadlines_ordered gloas first second room attestationOk payloadOk
      payloadAttestationOk⟩

/-! ## From PQ: aggregators that meet their budgets after some are lost -/

/-- A list of at most `count` positions misses one of the `count + 1` positions from `first`. -/
private theorem exists_not_mem_of_length_le (first count : Nat) (lost : List Nat)
    (short : lost.length ≤ count) :
    ∃ position, first ≤ position ∧ position ≤ first + count ∧ position ∉ lost := by
  apply Classical.byContradiction
  intro covered
  -- Otherwise the list holds the `count + 1` distinct positions.
  have inside : List.range' first (count + 1) ⊆ lost := fun position mem => by
    obtain ⟨low, high⟩ := List.mem_range'_1.mp mem
    exact Classical.byContradiction fun free => covered ⟨position, low, by omega, free⟩
  have longer := (List.nodup_range' (s := first) (n := count + 1)).length_le_of_subset inside
  rw [List.length_range'] at longer
  omega

/-- A time reaches a staggered deadline exactly when the position covers the gap in delays. -/
private theorem le_add_mul_iff_ceilDiv_le (arrival base step position : Nat) :
    arrival ≤ base + position * step ↔
      (arrival ≤ base ∨ 0 < step) ∧ (arrival - base).ceilDiv step ≤ position := by
  rcases Nat.eq_zero_or_pos step with zero | pos
  · subst zero
    simp only [Nat.mul_zero, Nat.add_zero, Nat.lt_irrefl, or_false, Nat.ceilDiv, Nat.div_zero,
      Nat.zero_le, and_true]
  · rw [Nat.ceilDiv_le_iff pos, Nat.mul_comm step]
    omega

/-- From PQ, the budgets of one position are inequalities on the parts of the slot. -/
private theorem budgets_iff_parts {fork : Fork} (pq : .pq ≤ fork) (position : UInt64)
    (voteMs workMs relayMs : Nat) :
    -- The deadlines of the position exist and leave the three budgets.
    (∃ attestationDue cutoff aggregateDue : UInt64,
      getAttestationDueMs config fork = .ok attestationDue ∧
      getAggregationCutoffMs config position = .ok cutoff ∧
      getAggregateDueMs config fork position = .ok aggregateDue ∧
      attestationDue.toNat + voteMs ≤ cutoff.toNat ∧ cutoff.toNat + workMs ≤ aggregateDue.toNat ∧
      aggregateDue.toNat + relayMs ≤ config.SLOT_DURATION_MS.toNat) ↔
    -- Equivalently, the parts of the slot exist and leave the budgets once staggered.
    ∃ attestationDue cutoffPart duePart delayPart : UInt64,
      getAttestationDueMs config fork = .ok attestationDue ∧
      getSlotComponentDurationMs config config.AGGREGATION_CUTOFF_BPS = .ok cutoffPart ∧
      getSlotComponentDurationMs config config.AGGREGATE_DUE_BPS_PQ = .ok duePart ∧
      getSlotComponentDurationMs config config.AGGREGATOR_DELAY_BPS = .ok delayPart ∧
      attestationDue.toNat + voteMs ≤ cutoffPart.toNat + position.toNat * delayPart.toNat ∧
      cutoffPart.toNat + workMs ≤ duePart.toNat ∧
      duePart.toNat + position.toNat * delayPart.toNat + relayMs ≤
        config.SLOT_DURATION_MS.toNat := by
  rw [getAggregateDueMs_of_pq_le pq]
  unfold getAggregationCutoffMs
  constructor
  · rintro ⟨attestationDue, cutoff, aggregateDue, attested, cut, due, arrive, finish, sent⟩
    -- The cutoff and the time due add the same delay to their parts.
    obtain ⟨delay, delayed, cut⟩ := bind_ok_iff.mp cut
    obtain ⟨delay', delayed', due⟩ := bind_ok_iff.mp due
    rw [delayed, Except.ok.injEq] at delayed'
    subst delayed'
    obtain ⟨cutoffPart, cutoffOk, cut⟩ := bind_ok_iff.mp cut
    obtain ⟨duePart, dueOk, due⟩ := bind_ok_iff.mp due
    unfold getAggregatorDelayMs at delayed
    obtain ⟨delayPart, delayOk, product⟩ := bind_ok_iff.mp delayed
    have delayNat := (mulChecked_ok_iff.mp product).2
    rw [(addChecked_ok_iff.mp cut).2, delayNat] at arrive finish
    rw [(addChecked_ok_iff.mp due).2, delayNat] at finish sent
    exact ⟨attestationDue, cutoffPart, duePart, delayPart, attested, cutoffOk, dueOk, delayOk,
      arrive, by omega, sent⟩
  · rintro ⟨attestationDue, cutoffPart, duePart, delayPart, attested, cutoffOk, dueOk, delayOk,
      arrive, finish, sent⟩
    -- The budgets keep every sum below the slot, so no step overflows.
    have slotFits := config.SLOT_DURATION_MS.toNat_lt
    have room : position.toNat * delayPart.toNat < 2 ^ 64 := by omega
    obtain ⟨delay, delayNat⟩ := exists_toNat_eq room
    have delayed : getAggregatorDelayMs config position = .ok delay := by
      unfold getAggregatorDelayMs
      exact bind_ok_iff.mpr ⟨delayPart, delayOk, mulChecked_ok_iff.mpr ⟨room, delayNat⟩⟩
    have cutRoom : cutoffPart.toNat + delay.toNat < 2 ^ 64 := by omega
    have dueRoom : duePart.toNat + delay.toNat < 2 ^ 64 := by omega
    refine ⟨attestationDue, cutoffPart + delay, duePart + delay, attested, ?_, ?_, ?_⟩
    · exact bind_ok_iff.mpr ⟨delay, delayed, bind_ok_iff.mpr
        ⟨cutoffPart, cutoffOk, addChecked_of_lt cutRoom⟩⟩
    · exact bind_ok_iff.mpr ⟨delay, delayed, bind_ok_iff.mpr
        ⟨duePart, dueOk, addChecked_of_lt dueRoom⟩⟩
    · rw [toNat_add_of_lt cutRoom, toNat_add_of_lt dueRoom, delayNat]
      omega

/-- From PQ, after a loss of at most `maxLost` aggregators, a remaining one meets three budgets.

The caller chooses the vote, work and relay budgets in milliseconds; the specification sets none.

This holds exactly when the earliest position that the votes reach and `maxLost` more fit. -/
theorem exists_timely_aggregator_iff {fork : Fork} (pq : .pq ≤ fork)
    (committeeSize maxLost voteMs workMs relayMs : Nat) :
    -- After any loss of at most `maxLost` positions,
    (∀ lost : List Nat, lost.length ≤ maxLost →
      -- some remaining position of the aggregation committee, at most 4 members of the beacon one,
      ∃ position : Nat, position < min committeeSize AGGREGATORS_PER_COMMITTEE.toNat ∧
        position ∉ lost ∧
        -- receives the votes in time, finishes its aggregate in time and relays it in the slot.
        ∃ attestationDue cutoff aggregateDue : UInt64,
          getAttestationDueMs config fork = .ok attestationDue ∧
          getAggregationCutoffMs config position.toUInt64 = .ok cutoff ∧
          getAggregateDueMs config fork position.toUInt64 = .ok aggregateDue ∧
          attestationDue.toNat + voteMs ≤ cutoff.toNat ∧
          cutoff.toNat + workMs ≤ aggregateDue.toNat ∧
          aggregateDue.toNat + relayMs ≤ config.SLOT_DURATION_MS.toNat) ↔
    -- Equivalently, the parts of the slot exist,
    ∃ attestationDue cutoffPart duePart delayPart : UInt64,
      getAttestationDueMs config fork = .ok attestationDue ∧
      getSlotComponentDurationMs config config.AGGREGATION_CUTOFF_BPS = .ok cutoffPart ∧
      getSlotComponentDurationMs config config.AGGREGATE_DUE_BPS_PQ = .ok duePart ∧
      getSlotComponentDurationMs config config.AGGREGATOR_DELAY_BPS = .ok delayPart ∧
      (let earliest :=
        (attestationDue.toNat + voteMs - cutoffPart.toNat).ceilDiv delayPart.toNat
       -- the votes reach some position in time,
       (attestationDue.toNat + voteMs ≤ cutoffPart.toNat ∨ 0 < delayPart.toNat) ∧
       -- the position `maxLost` after the earliest one is in the aggregation committee,
       earliest + maxLost < min committeeSize AGGREGATORS_PER_COMMITTEE.toNat ∧
       -- the work fits between the first cutoff and the first time due,
       cutoffPart.toNat + workMs ≤ duePart.toNat ∧
       -- and that position relays its aggregate before the slot ends.
       duePart.toNat + (earliest + maxLost) * delayPart.toNat + relayMs ≤
         config.SLOT_DURATION_MS.toNat) := by
  -- A position of the aggregation committee keeps its value as a 64-bit integer.
  have exact64 {position : Nat}
      (inside : position < min committeeSize AGGREGATORS_PER_COMMITTEE.toNat) :
      position.toUInt64.toNat = position :=
    toNat_toUInt64 (Nat.lt_trans (Nat.lt_of_lt_of_le inside (Nat.min_le_right _ _))
      AGGREGATORS_PER_COMMITTEE.toNat_lt)
  constructor
  · intro survives
    -- With nothing lost, some position gives the parts of the slot.
    obtain ⟨anyPosition, _, _, fits⟩ := survives [] (Nat.zero_le _)
    obtain ⟨attestationDue, cutoffPart, duePart, delayPart, attested, cutoffOk, dueOk, delayOk,
      _⟩ := (budgets_iff_parts pq anyPosition.toUInt64 voteMs workMs relayMs).mp fits
    refine ⟨attestationDue, cutoffPart, duePart, delayPart, attested, cutoffOk, dueOk, delayOk, ?_⟩
    let earliest := (attestationDue.toNat + voteMs - cutoffPart.toNat).ceilDiv delayPart.toNat
    -- Losing the `maxLost` positions from the earliest leaves one at least `maxLost` later.
    obtain ⟨position, inside, free, ok⟩ := survives (List.range' earliest maxLost) (by simp)
    rw [budgets_iff_parts pq, attested, cutoffOk, dueOk, delayOk, exact64 inside] at ok
    simp only [Except.ok.injEq] at ok
    obtain ⟨_, _, _, _, rfl, rfl, rfl, rfl, arrive, finish, sent⟩ := ok
    obtain ⟨reached, afterEarliest⟩ := (le_add_mul_iff_ceilDiv_le _ _ _ _).mp arrive
    have last : earliest + maxLost ≤ position := Nat.le_of_not_gt fun before =>
      free (List.mem_range'_1.mpr ⟨afterEarliest, before⟩)
    have delay := Nat.mul_le_mul_right delayPart.toNat last
    exact ⟨reached, Nat.lt_of_le_of_lt last inside, finish,
      Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left delay _) _) sent⟩
  · rintro ⟨attestationDue, cutoffPart, duePart, delayPart, attested, cutoffOk, dueOk, delayOk,
      reached, room, finish, sent⟩ lost short
    let earliest := (attestationDue.toNat + voteMs - cutoffPart.toNat).ceilDiv delayPart.toNat
    -- Some position from the earliest to `maxLost` later is not lost.
    obtain ⟨position, afterEarliest, last, free⟩ :=
      exists_not_mem_of_length_le earliest maxLost lost short
    have inside := Nat.lt_of_le_of_lt last room
    refine ⟨position, inside, free, ?_⟩
    rw [budgets_iff_parts pq, exact64 inside]
    have delay := Nat.mul_le_mul_right delayPart.toNat last
    exact ⟨attestationDue, cutoffPart, duePart, delayPart, attested, cutoffOk, dueOk, delayOk,
      (le_add_mul_iff_ceilDiv_le _ _ _ _).mpr ⟨reached, afterEarliest⟩, finish,
      Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left delay _) _) sent⟩

/-- From PQ on mainnet, a remaining aggregator meets the budgets exactly under this condition. -/
theorem exists_timely_aggregator_mainnet_iff {fork : Fork} (pq : .pq ≤ fork)
    (committeeSize maxLost voteMs workMs relayMs : Nat) :
    -- After any loss of at most `maxLost` positions on mainnet,
    (∀ lost : List Nat, lost.length ≤ maxLost →
      -- some remaining position of the aggregation committee, at most 4 members of the beacon one,
      ∃ position : Nat, position < min committeeSize AGGREGATORS_PER_COMMITTEE.toNat ∧
        position ∉ lost ∧
        -- receives the votes in time, finishes its aggregate in time and relays it in the slot.
        ∃ attestationDue cutoff aggregateDue : UInt64,
          getAttestationDueMs Config.mainnet fork = .ok attestationDue ∧
          getAggregationCutoffMs Config.mainnet position.toUInt64 = .ok cutoff ∧
          getAggregateDueMs Config.mainnet fork position.toUInt64 = .ok aggregateDue ∧
          attestationDue.toNat + voteMs ≤ cutoff.toNat ∧
          cutoff.toNat + workMs ≤ aggregateDue.toNat ∧
          aggregateDue.toNat + relayMs ≤ Config.mainnet.SLOT_DURATION_MS.toNat) ↔
    -- Mainnet: attestations due at 3000 ms, first cutoff 4800 ms, due 7200 ms, delay 600 ms.
    let earliest := (voteMs - 1800).ceilDiv 600
    -- The position `maxLost` after the earliest one is in the aggregation committee,
    earliest + maxLost < min committeeSize 4 ∧
    -- the work takes at most 2400 ms,
    workMs ≤ 2400 ∧
    -- and that position relays its aggregate before the slot of 12000 ms ends.
    (earliest + maxLost) * 600 + relayMs ≤ 4800 := by
  rw [exists_timely_aggregator_iff pq]
  have attested : getAttestationDueMs Config.mainnet fork = .ok 3000 := by
    simp only [getAttestationDueMs, show fork ≥ .glamsterdam from Nat.le_trans (by decide) pq,
      ↓reduceIte]
    rfl
  have cutoffOk : getSlotComponentDurationMs Config.mainnet
      Config.mainnet.AGGREGATION_CUTOFF_BPS = .ok 4800 := rfl
  have dueOk : getSlotComponentDurationMs Config.mainnet
      Config.mainnet.AGGREGATE_DUE_BPS_PQ = .ok 7200 := rfl
  have delayOk : getSlotComponentDurationMs Config.mainnet
      Config.mainnet.AGGREGATOR_DELAY_BPS = .ok 600 := rfl
  rw [attested, cutoffOk, dueOk, delayOk]
  simp only [Except.ok.injEq]
  -- The general condition, with the parts of the slot in milliseconds.
  have reduced :
      ((let earliest := (3000 + voteMs - 4800).ceilDiv 600
        (3000 + voteMs ≤ 4800 ∨ 0 < (600 : Nat)) ∧ earliest + maxLost < min committeeSize 4 ∧
        4800 + workMs ≤ 7200 ∧ 7200 + (earliest + maxLost) * 600 + relayMs ≤ 12000) ↔
       (let earliest := (voteMs - 1800).ceilDiv 600
        earliest + maxLost < min committeeSize 4 ∧ workMs ≤ 2400 ∧
          (earliest + maxLost) * 600 + relayMs ≤ 4800)) := by
    simp only [Nat.ceilDiv]
    omega
  constructor
  · rintro ⟨_, _, _, _, rfl, rfl, rfl, rfl, ok⟩
    exact reduced.mp ok
  · exact fun ok => ⟨3000, 4800, 7200, 600, rfl, rfl, rfl, rfl, reduced.mpr ok⟩

/-! ## The slots of an epoch -/

/-- The slots of an epoch are its first slot plus each offset below the length of an epoch.

The sum of the first slot and that length is below `2^64`. -/
theorem epochSlots_eq_ok_iff {epoch : Epoch} {slots : List Slot} :
    epochSlots preset epoch = .ok slots ↔
      epoch.toNat * preset.SLOTS_PER_EPOCH.toNat + preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 ∧
        slots = (List.range preset.SLOTS_PER_EPOCH.toNat).map fun offset =>
          epoch * preset.SLOTS_PER_EPOCH + offset.toUInt64 := by
  unfold epochSlots computeStartSlotAtEpoch mulChecked addChecked
  by_cases mul : epoch.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64
  · have product : (epoch * preset.SLOTS_PER_EPOCH).toNat =
        epoch.toNat * preset.SLOTS_PER_EPOCH.toNat := by
      rw [UInt64.toNat_mul, Nat.mod_eq_of_lt mul]
    by_cases add : epoch.toNat * preset.SLOTS_PER_EPOCH.toNat + preset.SLOTS_PER_EPOCH.toNat <
        2 ^ 64
    · simp only [mul, product, add, ite_true, bind, Except.bind, pure,
        Except.pure, Except.ok.injEq, true_and, eq_comm]
    · simp only [mul, product, add, ite_true, ite_false, bind, Except.bind,
        false_and, reduceCtorEq]
  · have add : ¬epoch.toNat * preset.SLOTS_PER_EPOCH.toNat + preset.SLOTS_PER_EPOCH.toNat <
        2 ^ 64 := by omega
    simp only [mul, add, ite_false, bind, Except.bind, false_and, reduceCtorEq]

/-- A successful enumeration has exactly the preset's number of slots per epoch. -/
theorem epochSlots_length {epoch : Epoch} {slots : List Slot}
    (listed : epochSlots preset epoch = .ok slots) :
    slots.length = preset.SLOTS_PER_EPOCH.toNat := by
  rw [(epochSlots_eq_ok_iff.mp listed).2, List.length_map, List.length_range]

/-- An epoch whose first slot plus the length of an epoch reaches `2^64` has no slots.

That sum, as a 64-bit integer, overflows there. -/
theorem epochSlots_eq_error {epoch : Epoch}
    (big : 2 ^ 64 ≤ epoch.toNat * preset.SLOTS_PER_EPOCH.toNat + preset.SLOTS_PER_EPOCH.toNat) :
    epochSlots preset epoch = .error .overflow := by
  unfold epochSlots computeStartSlotAtEpoch mulChecked addChecked
  by_cases mul : epoch.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64
  · have product : (epoch * preset.SLOTS_PER_EPOCH).toNat =
        epoch.toNat * preset.SLOTS_PER_EPOCH.toNat := by
      rw [UInt64.toNat_mul, Nat.mod_eq_of_lt mul]
    have add : ¬epoch.toNat * preset.SLOTS_PER_EPOCH.toNat + preset.SLOTS_PER_EPOCH.toNat <
        2 ^ 64 := Nat.not_lt.mpr big
    simp only [mul, product, add, ite_true, ite_false, bind, Except.bind]
  · simp only [mul, ite_false, bind, Except.bind]

/-- The slot at an offset below the length of an epoch, as a number. -/
theorem toNat_epochSlot {epoch : Epoch}
    (fits : epoch.toNat * preset.SLOTS_PER_EPOCH.toNat + preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    {offset : Nat} (offsetLt : offset < preset.SLOTS_PER_EPOCH.toNat) :
    (epoch * preset.SLOTS_PER_EPOCH + offset.toUInt64).toNat =
      epoch.toNat * preset.SLOTS_PER_EPOCH.toNat + offset := by
  have offsetSmall : offset < 2 ^ 64 :=
    Nat.lt_of_lt_of_le offsetLt (Nat.le_of_lt preset.SLOTS_PER_EPOCH.toNat_lt)
  have productSmall : epoch.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 := by omega
  rw [UInt64.toNat_add, UInt64.toNat_mul, Nat.toUInt64_eq, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt offsetSmall, Nat.mod_eq_of_lt productSmall]
  exact Nat.mod_eq_of_lt (by omega)

/-- A slot is listed exactly when it lies in the half-open interval of the epoch. -/
theorem mem_epochSlots_iff {epoch : Epoch} {slots : List Slot} {slot : Slot}
    (listed : epochSlots preset epoch = .ok slots) :
    slot ∈ slots ↔
      epoch.toNat * preset.SLOTS_PER_EPOCH.toNat ≤ slot.toNat ∧
        slot.toNat < epoch.toNat * preset.SLOTS_PER_EPOCH.toNat +
          preset.SLOTS_PER_EPOCH.toNat := by
  obtain ⟨fits, rfl⟩ := epochSlots_eq_ok_iff.mp listed
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨offset, offsetLt, rfl⟩
    rw [toNat_epochSlot fits offsetLt]
    omega
  · rintro ⟨lower, upper⟩
    refine ⟨slot.toNat - epoch.toNat * preset.SLOTS_PER_EPOCH.toNat, by omega,
      UInt64.toNat_inj.mp ?_⟩
    rw [toNat_epochSlot fits (by omega)]
    omega

/-- Each slot of an epoch has that epoch. -/
theorem mem_epochSlots {epoch : Epoch} {slots : List Slot} (h : epochSlots preset epoch = .ok slots)
    {slot : Slot} (mem : slot ∈ slots) : computeEpochAtSlot preset slot = epoch := by
  obtain ⟨fits, rfl⟩ := epochSlots_eq_ok_iff.mp h
  simp only [List.mem_map, List.mem_range] at mem
  obtain ⟨offset, offsetLt, rfl⟩ := mem
  -- The slot is the first slot of the epoch plus an offset below the length of an epoch.
  have lengthPos : 0 < preset.SLOTS_PER_EPOCH.toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) offsetLt
  apply UInt64.toNat_inj.mp
  simp only [computeEpochAtSlot, UInt64.toNat_div, toNat_epochSlot fits offsetLt]
  rw [Nat.mul_comm, Nat.mul_add_div lengthPos, Nat.div_eq_of_lt offsetLt, Nat.add_zero]

/-- Each slot of an epoch is among its slots, when an epoch has at least one slot. -/
theorem mem_epochSlots_of_epoch {epoch : Epoch} {slots : List Slot}
    (positive : preset.SLOTS_PER_EPOCH ≠ 0) (h : epochSlots preset epoch = .ok slots)
    {slot : Slot} (slotEpoch : computeEpochAtSlot preset slot = epoch) : slot ∈ slots := by
  obtain ⟨fits, rfl⟩ := epochSlots_eq_ok_iff.mp h
  have lengthPos : 0 < preset.SLOTS_PER_EPOCH.toNat :=
    Nat.pos_of_ne_zero fun zero => positive (UInt64.toNat_inj.mp (by simpa using zero))
  have epochNat := congrArg UInt64.toNat slotEpoch
  simp only [computeEpochAtSlot, UInt64.toNat_div] at epochNat
  -- The slot is the first slot of the epoch plus its place in the epoch.
  have split := Nat.div_add_mod slot.toNat preset.SLOTS_PER_EPOCH.toNat
  rw [epochNat] at split
  have offsetLt := Nat.mod_lt slot.toNat lengthPos
  simp only [List.mem_map, List.mem_range]
  refine ⟨slot.toNat % preset.SLOTS_PER_EPOCH.toNat, offsetLt, ?_⟩
  apply UInt64.toNat_inj.mp
  rw [toNat_epochSlot fits offsetLt, Nat.mul_comm, split]

/-- The slots of an epoch strictly increase. -/
theorem epochSlots_pairwise {epoch : Epoch} {slots : List Slot}
    (h : epochSlots preset epoch = .ok slots) : slots.Pairwise (· < ·) := by
  obtain ⟨fits, rfl⟩ := epochSlots_eq_ok_iff.mp h
  rw [List.pairwise_map]
  refine (List.Pairwise.and_mem.mp List.pairwise_lt_range).imp fun ⟨first, second, lt⟩ => ?_
  rw [UInt64.lt_iff_toNat_lt, toNat_epochSlot fits (List.mem_range.mp first),
    toNat_epochSlot fits (List.mem_range.mp second)]
  omega

/-- The slots of an epoch, from its first slot, when that slot is known.

The first slot plus the length of an epoch is then below `2^64`. -/
theorem epochSlots_eq_ok_of_start {epoch : Epoch} {start : Slot} {slots : List Slot}
    (first : computeStartSlotAtEpoch preset epoch = .ok start)
    (h : epochSlots preset epoch = .ok slots) :
    start.toNat + preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 ∧
      slots = (List.range preset.SLOTS_PER_EPOCH.toNat).map fun k => start + k.toUInt64 := by
  unfold epochSlots at h
  rw [first] at h
  cases sum : addChecked start preset.SLOTS_PER_EPOCH with
  | error e => simp [sum, bind, Except.bind] at h
  | ok v =>
    simp only [sum, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    exact ⟨(addChecked_ok_iff.mp sum).1, h.symm⟩

/-- The slot after the last slot of an epoch is in the next epoch. -/
theorem nextSlot_epoch_of_boundary {slot next : Slot} (sum : next.toNat = slot.toNat + 1)
    (boundary : next % preset.SLOTS_PER_EPOCH = 0) :
    next.toNat / preset.SLOTS_PER_EPOCH.toNat =
      slot.toNat / preset.SLOTS_PER_EPOCH.toNat + 1 := by
  have boundary' : next.toNat % preset.SLOTS_PER_EPOCH.toNat = 0 := by
    simpa [UInt64.toNat_mod] using congrArg UInt64.toNat boundary
  rw [sum]
  exact Nat.succ_div_of_dvd (Nat.dvd_of_mod_eq_zero (sum ▸ boundary'))

/-- The slot after a slot that does not end an epoch is in the same epoch. -/
theorem nextSlot_epoch_of_inside {slot next : Slot} (sum : next.toNat = slot.toNat + 1)
    (inside : ¬next % preset.SLOTS_PER_EPOCH = 0) :
    next.toNat / preset.SLOTS_PER_EPOCH.toNat = slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
  have notDvd : ¬preset.SLOTS_PER_EPOCH.toNat ∣ slot.toNat + 1 := by
    intro divides
    apply inside
    apply UInt64.toNat_inj.mp
    simpa [UInt64.toNat_mod, sum] using Nat.mod_eq_zero_of_dvd divides
  rw [sum]
  exact Nat.succ_div_of_not_dvd notDvd

/-- A single slot advance into a later epoch lands on its first slot. -/
theorem nextSlot_boundary_of_crossing {slot next : Slot} (sum : next.toNat = slot.toNat + 1)
    (crossing : slot.toNat / preset.SLOTS_PER_EPOCH.toNat <
      next.toNat / preset.SLOTS_PER_EPOCH.toNat) : next % preset.SLOTS_PER_EPOCH = 0 := by
  exact Classical.byContradiction fun inside =>
    (Nat.ne_of_lt crossing) (nextSlot_epoch_of_inside sum inside).symm

/-- A defined slot stays defined at a later time, and does not decrease. -/
theorem exists_computeSlotAtTimeMs_of_le {config : Config} {g t later : UInt64} {slot : Slot}
    (le : t ≤ later) (ok : computeSlotAtTimeMs config g t = .ok slot) :
    ∃ next, computeSlotAtTimeMs config g later = .ok next ∧ slot ≤ next := by
  have original := ok
  unfold computeSlotAtTimeMs at ok
  simp only [bind_ok_iff, Uint64.subChecked_ok_iff, Uint64.divChecked_ok_iff] at ok
  obtain ⟨elapsed, ⟨before, _⟩, nonzero, _⟩ := ok
  have before' : g ≤ later := UInt64.le_trans (UInt64.le_iff_toNat_le.mpr before) le
  refine ⟨(later - g) / config.SLOT_DURATION_MS, ?_, ?_⟩
  · simp [computeSlotAtTimeMs, Uint64.subChecked, before', Uint64.divChecked, nonzero,
      bind, Except.bind]
  · apply computeSlotAtTimeMs_mono le
    · exact original
    · simp [computeSlotAtTimeMs, Uint64.subChecked, before', Uint64.divChecked, nonzero,
        bind, Except.bind]

/-- A slot of an earlier epoch is before the first slot of a later epoch. -/
theorem slot_le_of_epoch_lt (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    {slot : Slot}
    {epoch : Epoch} (earlier : computeEpochAtSlot preset slot < epoch) :
    slot.toNat ≤ epoch.toNat * preset.SLOTS_PER_EPOCH.toNat := by
  have lt := UInt64.lt_iff_toNat_lt.mp earlier
  simp only [computeEpochAtSlot, UInt64.toNat_div] at lt
  have := (Nat.div_lt_iff_lt_mul positive).mp lt
  omega

/-- The boundary of the epoch after an epoch is before a slot two epochs on. -/
theorem exists_nextEpochStart_lt {epoch : Epoch} {current : Slot}
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (late : epoch.toNat + 1 < (computeEpochAtSlot preset current).toNat) :
    ∃ (next : Epoch) (boundary : Slot),
      addChecked epoch 1 = .ok next ∧ computeStartSlotAtEpoch preset next = .ok boundary ∧
      boundary < current := by
  have curNat : (computeEpochAtSlot preset current).toNat =
      current.toNat / preset.SLOTS_PER_EPOCH.toNat := by
    simp only [computeEpochAtSlot, UInt64.toNat_div]
  rw [curNat] at late
  have twoBelow : (epoch.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat ≤ current.toNat :=
    (Nat.le_div_iff_mul_le positive).mp (by omega)
  have split : (epoch.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat =
      (epoch.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat + preset.SLOTS_PER_EPOCH.toNat := by
    simp only [Nat.add_mul]
    omega
  have fits : (epoch.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat < current.toNat := by omega
  have currentFits := current.toNat_lt
  have nextFits : epoch.toNat + 1 < 2 ^ 64 := by
    have := Nat.le_mul_of_pos_right (epoch.toNat + 1) positive
    omega
  have nextNat : (epoch + 1).toNat = epoch.toNat + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_one]
    exact Nat.mod_eq_of_lt nextFits
  have nextOk : addChecked epoch 1 = .ok (epoch + 1) :=
    addChecked_ok_iff.mpr ⟨by rw [UInt64.toNat_one]; exact nextFits,
      by rw [nextNat, UInt64.toNat_one]⟩
  have boundaryNat : (UInt64.ofNat ((epoch.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat)).toNat =
      (epoch.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  have boundaryOk : computeStartSlotAtEpoch preset (epoch + 1) =
      .ok (UInt64.ofNat ((epoch.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat)) :=
    computeStartSlotAtEpoch_ok_iff.mpr ⟨by rw [nextNat]; omega, by rw [boundaryNat, nextNat]⟩
  exact ⟨epoch + 1, _, nextOk, boundaryOk,
    UInt64.lt_iff_toNat_lt.mpr (by rw [boundaryNat]; exact fits)⟩

end EthLib.Consensus
