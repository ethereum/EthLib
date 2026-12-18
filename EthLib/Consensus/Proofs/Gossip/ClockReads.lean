module

public import EthLib.Consensus.Gossip.Seen
public import EthLib.Consensus.Gossip.Topics
import EthLib.Base.Proofs.MapM
import EthLib.Base.Proofs.Uint64

/-!
# Proofs: gossip clock ranges, signing roots and subnet parameters

A gossip check asks whether the clock lies in a range of slots, with a disparity at both ends.

An epoch is the range of its slots.

A slot is past when its start, plus the disparity, is before the clock.

Each check either returns its answer or fails with the first error of its steps.

A signature at an epoch signs the root of an object under the domain of that epoch.

The attestation subnets of an epoch follow the numbers of the fork of that epoch.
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

/-- Slot `s + r + 1` is computed exactly when it fits in 64 bits. -/
private theorem addChecked_add_one_ok_iff {a b c : UInt64} :
    (addChecked a b >>= (addChecked · 1)) = .ok c ↔
      a.toNat + b.toNat + 1 < 2 ^ 64 ∧ c = a + b + 1 := by
  rw [bind_ok_iff]
  simp only [addChecked_ok_iff_eq]
  constructor
  · rintro ⟨_, ⟨fits, rfl⟩, room, rfl⟩
    rw [toNat_add_of_lt fits, UInt64.toNat_one] at room
    exact ⟨room, rfl⟩
  · rintro ⟨room, rfl⟩
    have fits : a.toNat + b.toNat < 2 ^ 64 := by omega
    refine ⟨_, ⟨fits, rfl⟩, ?_, rfl⟩
    rw [toNat_add_of_lt fits, UInt64.toNat_one]
    exact room

/-- Slot `s + r + 1` fails to compute exactly when it does not fit in 64 bits, by overflow. -/
private theorem addChecked_add_one_eq_error_iff {a b : UInt64} {fault : ArithError} :
    (addChecked a b >>= (addChecked · 1)) = .error fault ↔
      fault = .overflow ∧ 2 ^ 64 ≤ a.toNat + b.toNat + 1 := by
  by_cases fits : a.toNat + b.toNat < 2 ^ 64
  · rw [addChecked_of_lt fits, ok_bind, Uint64.addChecked_error_iff, toNat_add_of_lt fits,
      UInt64.toNat_one]
  · rw [(Uint64.addChecked_error_iff (fault := .overflow)).mpr ⟨rfl, Nat.le_of_not_lt fits⟩]
    simp only [bind, Except.bind, Except.error.injEq, eq_comm, iff_self_and]
    intro _
    omega

namespace Store

variable {config : Config} {store : Store preset}

/-- The answer of the range check: false for a future slot, else a comparison with the clock. -/
theorem isWithinSlotRange_eq_ok_iff {slot : Slot} {slotRange currentTimeMs : UInt64}
    -- The check answers `within`.
    {within : Bool} :
    -- The range check returns `within` exactly in one of two cases.
    store.isWithinSlotRange config slot slotRange currentTimeMs = .ok within ↔
      -- The slot starts after the clock plus the maximum clock disparity, and the answer is false.
      (store.isFutureSlot config slot currentTimeMs = .ok true ∧
        within = false) ∨
      -- Or the future check returns false, so the slot does not start after that time.
      (store.isFutureSlot config slot currentTimeMs = .ok false ∧
        -- Slot `slot + slotRange + 1` fits in 64 bits.
        slot.toNat + slotRange.toNat + 1 < 2 ^ 64 ∧
        -- That slot has a start time `stop`.
        ∃ stop,
          computeTimeAtSlotMs config store.genesisTimeMs (slot + slotRange + 1) = .ok stop ∧
          -- The sum of `stop` and the disparity fits in 64 bits.
          stop.toNat + config.MAXIMUM_GOSSIP_CLOCK_DISPARITY.toNat < 2 ^ 64 ∧
          -- The answer is whether the clock is at most `stop` plus the disparity.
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

/-- The range check fails with the first error of its steps, in order. -/
theorem isWithinSlotRange_eq_error_iff {slot : Slot} {slotRange currentTimeMs : UInt64}
    -- The error of the check.
    {error : ForkChoiceError} :
    -- The range check fails with `error` exactly in one of these cases.
    store.isWithinSlotRange config slot slotRange currentTimeMs = .error error ↔
      -- The future check fails with `error`.
      store.isFutureSlot config slot currentTimeMs = .error error ∨
      -- Or the future check returns false, and a later step fails.
      (store.isFutureSlot config slot currentTimeMs = .ok false ∧
        -- Slot `slot + slotRange + 1` does not fit in 64 bits, and the error is an overflow.
        ((2 ^ 64 ≤ slot.toNat + slotRange.toNat + 1 ∧
            error = .arith .overflow) ∨
          -- Or that slot fits in 64 bits, and a later step fails.
          (slot.toNat + slotRange.toNat + 1 < 2 ^ 64 ∧
            -- Its start time fails with a fault.
            ((∃ fault, computeTimeAtSlotMs config store.genesisTimeMs (slot + slotRange + 1) =
                  .error fault ∧
                -- The error carries that fault.
                error = .arith fault) ∨
              -- Or that slot has a start time `stop`.
              ∃ stop, computeTimeAtSlotMs config store.genesisTimeMs (slot + slotRange + 1) =
                  .ok stop ∧
                -- The sum of `stop` and the maximum clock disparity does not fit in 64 bits.
                2 ^ 64 ≤ stop.toNat + config.MAXIMUM_GOSSIP_CLOCK_DISPARITY.toNat ∧
                -- The error is an overflow.
                error = .arith .overflow)))) := by
  unfold isWithinSlotRange
  rcases store.isFutureSlot config slot currentTimeMs with fault | _ | _
  · simp [bind, Except.bind]
  · -- Keep the two sums of slot `s + r + 1` together, so that the rewriting does not split them.
    generalize after : (addChecked slot slotRange >>= (addChecked · 1)) = sum
    simp only [bind_eq_error_iff, mapError_eq_error_iff, mapError_ok_iff, Except.ok.injEq,
      Bool.false_eq_true, ↓reduceIte, pure, Except.pure, reduceCtorEq, false_or, true_and,
      exists_eq_left', and_false, exists_false, or_false, Uint64.addChecked_error_iff]
    simp only [← after, addChecked_add_one_eq_error_iff, addChecked_add_one_ok_iff]
    constructor
    · rintro (⟨_, ⟨rfl, room⟩, rfl⟩ | ⟨_, ⟨fits, rfl⟩, time⟩)
      · exact .inl ⟨room, rfl⟩
      · refine .inr ⟨fits, ?_⟩
        rcases time with ⟨fault, time, rfl⟩ | ⟨stop, time, _, ⟨rfl, room⟩, rfl⟩
        · exact .inl ⟨fault, time, rfl⟩
        · exact .inr ⟨stop, time, room, rfl⟩
    · rintro (⟨room, rfl⟩ | ⟨fits, ⟨fault, time, rfl⟩ | ⟨stop, time, room, rfl⟩⟩)
      · exact .inl ⟨_, ⟨rfl, room⟩, rfl⟩
      · exact .inr ⟨_, ⟨fits, rfl⟩, .inl ⟨fault, time, rfl⟩⟩
      · exact .inr ⟨_, ⟨fits, rfl⟩, .inr ⟨stop, time, _, ⟨rfl, room⟩, rfl⟩⟩
  · simp [bind, Except.bind, pure, Except.pure]

/-- The past-slot check compares the slot start plus the disparity with the clock.

A slot that starts after the clock plus the disparity is not past.

Otherwise the start time and its sum with the disparity must both be computed. -/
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

/-- The past-slot check fails with the first error of its steps, in order. -/
theorem isPastSlot_eq_error_iff {slot : Slot} {currentTimeMs : UInt64}
    -- The error of the check.
    {error : ForkChoiceError} :
    -- The past-slot check fails with `error` exactly in one of these cases.
    store.isPastSlot config slot currentTimeMs = .error error ↔
      -- The future check fails with `error`.
      store.isFutureSlot config slot currentTimeMs = .error error ∨
      -- Or the future check returns false, and a later step fails.
      (store.isFutureSlot config slot currentTimeMs = .ok false ∧
        -- The start time of the slot fails with a fault, and the error carries that fault.
        ((∃ fault, computeTimeAtSlotMs config store.genesisTimeMs slot = .error fault ∧
            error = .arith fault) ∨
          -- Or the slot has a start time `start`.
          ∃ start, computeTimeAtSlotMs config store.genesisTimeMs slot = .ok start ∧
            -- The sum of `start` and the maximum clock disparity does not fit in 64 bits.
            2 ^ 64 ≤ start.toNat + config.MAXIMUM_GOSSIP_CLOCK_DISPARITY.toNat ∧
            -- The error is an overflow.
            error = .arith .overflow)) := by
  unfold isPastSlot
  rcases store.isFutureSlot config slot currentTimeMs with fault | _ | _
  · simp [bind, Except.bind]
  · simp only [bind_eq_error_iff, mapError_eq_error_iff, mapError_ok_iff, Except.ok.injEq,
      Bool.false_eq_true, ↓reduceIte, pure, Except.pure, reduceCtorEq, false_or, true_and,
      exists_eq_left', and_false, exists_false, or_false, Uint64.addChecked_error_iff]
    constructor
    · rintro (⟨fault, time, rfl⟩ | ⟨start, time, _, ⟨rfl, room⟩, rfl⟩)
      · exact .inl ⟨fault, time, rfl⟩
      · exact .inr ⟨start, time, room, rfl⟩
    · rintro (⟨fault, time, rfl⟩ | ⟨start, time, room, rfl⟩)
      · exact .inl ⟨fault, time, rfl⟩
      · exact .inr ⟨start, time, _, ⟨rfl, room⟩, rfl⟩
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

/-- When the first slot of an epoch fits in 64 bits, the epoch check is its range check. -/
theorem isWithinEpoch_eq_isWithinSlotRange {epoch : Epoch} {currentTimeMs : UInt64}
    (fits : epoch.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64) :
    store.isWithinEpoch config epoch currentTimeMs =
      store.isWithinSlotRange config (epoch * preset.SLOTS_PER_EPOCH)
        (preset.SLOTS_PER_EPOCH - 1) currentTimeMs := by
  have range := subChecked_one_ok_iff.mpr ⟨preset.SLOTS_PER_EPOCH_ne_zero, rfl⟩
  simp only [isWithinEpoch, computeStartSlotAtEpoch, mulChecked_of_lt fits, range,
    Except.mapError, ok_bind]

/-- The epoch check fails when its first slot leaves the 64-bit range, by overflow.

Otherwise it fails exactly when its range check fails, with the same error. -/
theorem isWithinEpoch_eq_error_iff {epoch : Epoch} {currentTimeMs : UInt64}
    {error : ForkChoiceError} :
    store.isWithinEpoch config epoch currentTimeMs = .error error ↔
      (2 ^ 64 ≤ epoch.toNat * preset.SLOTS_PER_EPOCH.toNat ∧ error = .arith .overflow) ∨
      (epoch.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 ∧
        store.isWithinSlotRange config (epoch * preset.SLOTS_PER_EPOCH)
          (preset.SLOTS_PER_EPOCH - 1) currentTimeMs = .error error) := by
  by_cases fits : epoch.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64
  · rw [isWithinEpoch_eq_isWithinSlotRange fits]
    simp [fits, Nat.not_le.mpr fits]
  · have overflow : mulChecked epoch preset.SLOTS_PER_EPOCH = .error .overflow :=
      Uint64.mulChecked_error_iff.mpr ⟨rfl, Nat.le_of_not_lt fits⟩
    simp [isWithinEpoch, computeStartSlotAtEpoch, overflow, fits, Nat.le_of_not_lt fits, bind,
      Except.bind, Except.mapError, eq_comm]

/-- The two-epoch check succeeds exactly when `e + 1` fits and both epoch checks succeed.

It is then true when the clock is in either epoch. -/
theorem isCurrentOrPreviousEpoch_eq_ok_iff {epoch : Epoch} {currentTimeMs : UInt64}
    {within : Bool} :
    store.isCurrentOrPreviousEpoch config epoch currentTimeMs = .ok within ↔
      epoch.toNat + 1 < 2 ^ 64 ∧
        ∃ current previous, store.isWithinEpoch config epoch currentTimeMs = .ok current ∧
          store.isWithinEpoch config (epoch + 1) currentTimeMs = .ok previous ∧
          within = (current || previous) := by
  simp only [isCurrentOrPreviousEpoch, bind_ok_iff, mapError_ok_iff, addChecked_ok_iff_eq,
    UInt64.toNat_one, pure, Except.pure, Except.ok.injEq]
  constructor
  · rintro ⟨current, first, _, ⟨fits, rfl⟩, previous, second, rfl⟩
    exact ⟨fits, current, previous, first, second, rfl⟩
  · rintro ⟨fits, current, previous, first, second, rfl⟩
    exact ⟨current, first, _, ⟨fits, rfl⟩, previous, second, rfl⟩

/-- The two-epoch check fails with the first error of its steps, in order. -/
theorem isCurrentOrPreviousEpoch_eq_error_iff {epoch : Epoch} {currentTimeMs : UInt64}
    -- The error of the check.
    {error : ForkChoiceError} :
    -- The two-epoch check fails with `error` exactly in one of these cases.
    store.isCurrentOrPreviousEpoch config epoch currentTimeMs = .error error ↔
      -- The check of epoch `epoch` fails with `error`.
      store.isWithinEpoch config epoch currentTimeMs = .error error ∨
        -- Or that check returns an answer `current`, even true, and a later step fails.
        ∃ current, store.isWithinEpoch config epoch currentTimeMs = .ok current ∧
          -- The sum `epoch + 1` does not fit in 64 bits, and the error is an overflow.
          ((2 ^ 64 ≤ epoch.toNat + 1 ∧
              error = .arith .overflow) ∨
            -- Or `epoch + 1` fits in 64 bits.
            (epoch.toNat + 1 < 2 ^ 64 ∧
              -- The check of epoch `epoch + 1` fails with `error`.
              store.isWithinEpoch config (epoch + 1) currentTimeMs = .error error)) := by
  simp only [isCurrentOrPreviousEpoch, bind_eq_error_iff, mapError_eq_error_iff, mapError_ok_iff,
    addChecked_ok_iff_eq, Uint64.addChecked_error_iff, UInt64.toNat_one, pure, Except.pure,
    reduceCtorEq, and_false, exists_false, or_false]
  constructor
  · rintro (first | ⟨current, first, (⟨_, ⟨rfl, room⟩, rfl⟩ | ⟨_, ⟨fits, rfl⟩, second⟩)⟩)
    · exact .inl first
    · exact .inr ⟨current, first, .inl ⟨room, rfl⟩⟩
    · exact .inr ⟨current, first, .inr ⟨fits, second⟩⟩
  · rintro (first | ⟨current, first, (⟨room, rfl⟩ | ⟨fits, second⟩)⟩)
    · exact .inl first
    · exact .inr ⟨current, first, .inl ⟨_, ⟨rfl, room⟩, rfl⟩⟩
    · exact .inr ⟨current, first, .inr ⟨_, ⟨fits, rfl⟩, second⟩⟩

end Store

/-- The signing root at an epoch is computed exactly when:

- the domain of the domain type at that epoch is computed in the state;
- and the signing root of the object under that domain is computed, and is the root. -/
theorem signingRootAtEpoch_eq_ok_iff {α : Type} [Serialization.Ssz.SszType α] {config : Config}
    {state : BeaconState preset fork} {domainType : DomainType} {epoch : Epoch} {object : α}
    {root : Root} :
    signingRootAtEpoch config state domainType epoch object = .ok root ↔
      ∃ domain, getDomain config state domainType (some epoch) = .ok domain ∧
        computeSigningRoot object domain = .ok root := by
  simp only [signingRootAtEpoch, bind_ok_iff, mapError_ok_iff]

/-- From PQ, the subnet parameters take the number of subnets of PQ.

They also take its number of subnets per node. -/
theorem subnetParametersAt_of_pq {config : Config} {epoch : Epoch}
    (pq : .pq ≤ config.consensusForkAtEpoch epoch) :
    config.subnetParametersAt epoch = { config.toSubnetParameters with
      ATTESTATION_SUBNET_COUNT := config.ATTESTATION_SUBNET_COUNT_PQ
      SUBNETS_PER_NODE := config.SUBNETS_PER_NODE_PQ } := by
  simp only [Config.subnetParametersAt, Config.attestationSubnetCount, Config.subnetsPerNode,
    pq, ↓reduceIte]

/-- In an epoch before PQ, the subnet parameters are those of the configuration. -/
theorem subnetParametersAt_of_lt_pq {config : Config} {epoch : Epoch}
    (before : config.consensusForkAtEpoch epoch < .pq) :
    config.subnetParametersAt epoch = config.toSubnetParameters := by
  have notPq : ¬ .pq ≤ config.consensusForkAtEpoch epoch := Nat.not_le.mpr before
  simp only [Config.subnetParametersAt, Config.attestationSubnetCount, Config.subnetsPerNode,
    notPq, ↓reduceIte]

end EthLib.Consensus
