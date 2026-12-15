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

/-- The range check fails with the first error of its steps, in order.

They are the future check, slot `s + r + 1`, its start time, and that time plus the disparity. -/
theorem isWithinSlotRange_eq_error_iff {slot : Slot} {slotRange currentTimeMs : UInt64}
    {error : ForkChoiceError} :
    store.isWithinSlotRange config slot slotRange currentTimeMs = .error error ↔
      store.isFutureSlot config slot currentTimeMs = .error error ∨
      (store.isFutureSlot config slot currentTimeMs = .ok false ∧
        ((2 ^ 64 ≤ slot.toNat + slotRange.toNat + 1 ∧ error = .arith .overflow) ∨
          (slot.toNat + slotRange.toNat + 1 < 2 ^ 64 ∧
            ((∃ fault,
                computeTimeAtSlotMs config store.genesisTimeMs (slot + slotRange + 1) =
                  .error fault ∧ error = .arith fault) ∨
              ∃ stop,
                computeTimeAtSlotMs config store.genesisTimeMs (slot + slotRange + 1) =
                  .ok stop ∧
                2 ^ 64 ≤ stop.toNat + config.MAXIMUM_GOSSIP_CLOCK_DISPARITY.toNat ∧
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

/-- The past-slot check fails with the first error of its steps, in order.

They are the future check, the start time of the slot, and its sum with the disparity. -/
theorem isPastSlot_eq_error_iff {slot : Slot} {currentTimeMs : UInt64}
    {error : ForkChoiceError} :
    store.isPastSlot config slot currentTimeMs = .error error ↔
      store.isFutureSlot config slot currentTimeMs = .error error ∨
      (store.isFutureSlot config slot currentTimeMs = .ok false ∧
        ((∃ fault, computeTimeAtSlotMs config store.genesisTimeMs slot = .error fault ∧
            error = .arith fault) ∨
          ∃ start, computeTimeAtSlotMs config store.genesisTimeMs slot = .ok start ∧
            2 ^ 64 ≤ start.toNat + config.MAXIMUM_GOSSIP_CLOCK_DISPARITY.toNat ∧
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

/-- The two-epoch check fails with the first error of its steps, in order.

They are the check of epoch `e`, the sum `e + 1`, and the check of epoch `e + 1`.

So an error of the second check wins even when the clock is in epoch `e`. -/
theorem isCurrentOrPreviousEpoch_eq_error_iff {epoch : Epoch} {currentTimeMs : UInt64}
    {error : ForkChoiceError} :
    store.isCurrentOrPreviousEpoch config epoch currentTimeMs = .error error ↔
      store.isWithinEpoch config epoch currentTimeMs = .error error ∨
        ∃ current, store.isWithinEpoch config epoch currentTimeMs = .ok current ∧
          ((2 ^ 64 ≤ epoch.toNat + 1 ∧ error = .arith .overflow) ∨
            (epoch.toNat + 1 < 2 ^ 64 ∧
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
