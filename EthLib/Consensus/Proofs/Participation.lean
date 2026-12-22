module

public import EthLib.Base.Except
public import EthLib.Base.Proofs.MapM
public import EthLib.Base.Proofs.Uint64
public import EthLib.Consensus.Participation
public import EthLib.Consensus.Proofs.Accessors
import Mathlib.Data.Nat.Sqrt

/-!
# Proofs: participation flags

A validator with a participation flag is active and not slashed, and its flag is set.

The other theorems give the flags an attestation earns, when a vote matches, and the base reward.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork}

/-- A flag that is added is set, at any index. -/
theorem hasFlag_addFlag (flags : ParticipationFlags) (flagIndex : UInt64) :
    hasFlag (addFlag flags flagIndex) flagIndex = true := by
  simp only [hasFlag, addFlag, beq_iff_eq]
  apply UInt8.toBitVec_inj.mp
  simp only [UInt8.toBitVec_and, UInt8.toBitVec_or]
  ext k
  simp only [BitVec.getElem_and, BitVec.getElem_or]
  cases (flagBit flagIndex).toBitVec[k] <;> simp

/-- A validator that participates with a flag in a recent epoch is active then and not slashed. -/
theorem mem_getUnslashedParticipatingIndices {state : BeaconState preset fork}
    -- The fork is Altair or later.
    {altair : .altair ≤ fork} {flagIndex : UInt64} {epoch : Epoch} {result : List ValidatorIndex}
    -- The unslashed validators with the flag in the epoch are `result`.
    (computed : getUnslashedParticipatingIndices state altair flagIndex epoch = .ok result) :
    -- Each of them is active in the epoch.
    ∀ index ∈ result, index ∈ getActiveValidatorIndices state epoch ∧
      -- The registry holds a validator at the index.
      (∃ validator, getValidator state index = .ok validator ∧
        -- That validator is not slashed.
        validator.slashed = false) ∧
      -- The participation of the epoch, current or previous, holds a byte `flags` at the index.
      ∃ flags,
        (if epoch = getCurrentEpoch state then (state.currentEpochParticipation altair).data
          else (state.previousEpochParticipation altair).data)[index.toNat]? = some flags ∧
        -- The flag is set in that byte.
        hasFlag flags flagIndex = true := by
  unfold getUnslashedParticipatingIndices at computed
  dsimp only at computed
  split at computed
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨activeIndices, checked, read, readOk, rfl⟩ := computed
    obtain rfl := getActiveValidatorIndicesChecked_ok checked
    intro index member
    simp only [List.mem_map, List.mem_filter] at member
    obtain ⟨⟨same, kept⟩, ⟨found, keptTrue⟩, rfl⟩ := member
    obtain ⟨candidate, active, step⟩ := mapM_ok_mem readOk _ found
    split at step
    · rename_i flags read
      split at step
      · cases step
      simp only [bind_ok_iff, Except.ok.injEq, Prod.mk.injEq] at step
      obtain ⟨validator, validatorOk, rfl, rfl⟩ := step
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at keptTrue
      exact ⟨active, ⟨validator, validatorOk, keptTrue.2⟩, flags, read, keptTrue.1⟩
    · cases step
  · cases computed

/-- A list of participants of a recent epoch exists only when the active indices of that epoch do.

The checked read of the active indices then succeeds and returns them. -/
theorem getActiveValidatorIndicesChecked_of_getUnslashedParticipatingIndices
    {state : BeaconState preset fork} {altair : .altair ≤ fork} {flagIndex : UInt64}
    {epoch : Epoch} {result : List ValidatorIndex}
    (computed : getUnslashedParticipatingIndices state altair flagIndex epoch = .ok result) :
    getActiveValidatorIndicesChecked state epoch = .ok (getActiveValidatorIndices state epoch) := by
  unfold getUnslashedParticipatingIndices at computed
  dsimp only at computed
  split at computed
  · simp only [bind_ok_iff] at computed
    obtain ⟨activeIndices, checked, -⟩ := computed
    rw [checked, getActiveValidatorIndicesChecked_ok checked]
  · cases computed

/-- The index of each flag that has a weight is below 8.

The Altair beacon chain specification sets the indices 0 to 2, §Participation flag indices. -/
theorem flagIndex_lt_eight (flag : Fin PARTICIPATION_FLAG_WEIGHTS.length) :
    flag.val.toUInt64 < 8 := by
  revert flag
  decide

/-- At a flag index of 8 or more, a lookup succeeds only when no validator is active.

The Altair beacon chain specification makes the flags one byte, §Types, ParticipationFlags. -/
theorem getActiveValidatorIndices_eq_nil_of_eight_le
    {state : BeaconState preset fork} {altair : .altair ≤ fork} {flagIndex : UInt64}
    {epoch : Epoch} {result : List ValidatorIndex} (large : 8 ≤ flagIndex)
    (computed : getUnslashedParticipatingIndices state altair flagIndex epoch = .ok result) :
    getActiveValidatorIndices state epoch = [] := by
  unfold getUnslashedParticipatingIndices at computed
  dsimp only at computed
  split at computed
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨activeIndices, checked, read, readOk, -⟩ := computed
    obtain rfl := getActiveValidatorIndicesChecked_ok checked
    cases hactive : getActiveValidatorIndices state epoch with
    | nil => rfl
    | cons first rest =>
      rw [hactive] at readOk
      obtain ⟨one, oneOk, -⟩ := bind_ok_iff.mp (by simpa only [List.mapM_cons] using readOk)
      -- The read of the first index fails: on its flags, or on the flag index.
      split at oneOk
      · simp only [throw, throwThe, MonadExceptOf.throw] at oneOk
        cases oneOk
      · cases oneOk
  · cases computed

/-- At a flag index of 8 or more, a lookup of participants that succeeds returns none.

The Altair beacon chain specification makes the flags one byte, §Types, ParticipationFlags. -/
theorem getUnslashedParticipatingIndices_eq_nil_of_eight_le {state : BeaconState preset fork}
    {altair : .altair ≤ fork} {flagIndex : UInt64} {epoch : Epoch} {result : List ValidatorIndex}
    (large : 8 ≤ flagIndex)
    (computed : getUnslashedParticipatingIndices state altair flagIndex epoch = .ok result) :
    result = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun index member => by
    have active := (mem_getUnslashedParticipatingIndices computed index member).1
    rw [getActiveValidatorIndices_eq_nil_of_eight_le large computed] at active
    cases active

/-- An attestation earns flags only when its source is the justified checkpoint to vote for. -/
theorem getAttestationParticipationFlagIndices_spec {state : BeaconState preset fork}
    {data : AttestationData} {inclusionDelay : UInt64} {parentSlot : Slot} {flags : List UInt64}
    -- The flags that the attestation earns are `flags`.
    (computed :
      getAttestationParticipationFlagIndices state data inclusionDelay parentSlot = .ok flags) :
    -- The source is the current justified checkpoint for a current target, else the previous one.
    data.source = (if data.target.epoch = getCurrentEpoch state then
        state.currentJustifiedCheckpoint else state.previousJustifiedCheckpoint) ∧
      -- The flags are the source, target and head flags, each at most once and in that order.
      flags.Sublist
        [TIMELY_SOURCE_FLAG_INDEX, TIMELY_TARGET_FLAG_INDEX, TIMELY_HEAD_FLAG_INDEX] := by
  unfold getAttestationParticipationFlagIndices at computed
  simp only [bind_ok_iff] at computed
  obtain ⟨_, _, _, _, _, _, computed⟩ := computed
  by_cases matching : data.source = (if data.target.epoch = getCurrentEpoch state then
      state.currentJustifiedCheckpoint else state.previousJustifiedCheckpoint)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true matching)] at computed
    cases computed
    refine ⟨matching, ?_⟩
    show List.Sublist _
      ([TIMELY_SOURCE_FLAG_INDEX] ++ [TIMELY_TARGET_FLAG_INDEX] ++ [TIMELY_HEAD_FLAG_INDEX])
    have single : ∀ (condition : Prop) [Decidable condition] (flag : UInt64),
        List.Sublist (if condition then [flag] else []) [flag] := by
      intro condition _ flag
      split <;> simp
    exact ((single _ _).append (single _ _)).append (single _ _)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false matching)] at computed
    cases computed

/-- From Gloas, a vote for the block of its own slot matches its payload when its index is zero.

Any other index is an error. -/
theorem payloadMatches_of_sameSlot {state : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {data : AttestationData} {parentSlot : Slot}
    (same : isAttestationSameSlot state data = .ok true) :
    payloadMatches state gloas data parentSlot =
      if data.index = 0 then .ok true else .error (.sameSlotIndexNotZero data.index) := by
  unfold payloadMatches
  simp only [same, bind, Except.bind, ↓reduceIte]
  split <;> rfl

/-- From Gloas, a vote for an earlier block matches its payload when its index is the bit.

The bit is the availability of the payload at the parent slot. -/
theorem payloadMatches_of_not_sameSlot {state : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {data : AttestationData} {parentSlot : Slot} {available : Bool}
    (notSame : isAttestationSameSlot state data = .ok false)
    (bit : (state.executionPayloadAvailability gloas).bits[
      (parentSlot % preset.SLOTS_PER_HISTORICAL_ROOT).toNat]? = some available) :
    payloadMatches state gloas data parentSlot =
      .ok (data.index == if available then 1 else 0) := by
  unfold payloadMatches
  simp only [notSame, bind, Except.bind, Bool.false_eq_true, ↓reduceIte,
    readCircular_ok_iff.mpr bit]
  rfl

/-- From Gloas, an attestation earns the head flag only when its payload vote matches. -/
theorem payloadMatches_of_head {state : BeaconState preset fork} (gloas : .glamsterdam ≤ fork)
    {data : AttestationData} {inclusionDelay : UInt64} {parentSlot : Slot} {flags : List UInt64}
    (computed :
      getAttestationParticipationFlagIndices state data inclusionDelay parentSlot = .ok flags)
    (head : TIMELY_HEAD_FLAG_INDEX ∈ flags) :
    payloadMatches state gloas data parentSlot = .ok true := by
  unfold getAttestationParticipationFlagIndices at computed
  simp only [gloas, ↓reduceDIte, bind_ok_iff] at computed
  obtain ⟨_, _, payload, payloadOk, _, _, computed⟩ := computed
  by_cases matching : data.source = (if data.target.epoch = getCurrentEpoch state then
      state.currentJustifiedCheckpoint else state.previousJustifiedCheckpoint)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true matching)] at computed
    cases computed
    simp only [List.mem_append] at head
    rcases head with (source | target) | head
    · split at source <;> simp_all [TIMELY_SOURCE_FLAG_INDEX, TIMELY_HEAD_FLAG_INDEX]
    · split at target <;> simp_all [TIMELY_TARGET_FLAG_INDEX, TIMELY_HEAD_FLAG_INDEX]
    · cases payload
      · simp at head
      · exact payloadOk
  · rw [ite_eq_right_of_eq_false _ _ (eq_false matching)] at computed
    cases computed

/-- From Altair, the base reward of a validator is the base reward per increment.

It counts once for each whole increment of the effective balance of the validator. -/
theorem getBaseReward_eq_mul_of_altair {state : BeaconState preset fork}
    -- The fork is Altair or later.
    (altair : .altair ≤ fork) {total base : Gwei} {index : ValidatorIndex}
    -- The base reward at the index is `base`, for the total active balance `total`.
    (computed : getBaseReward state total index = .ok base) :
    -- The index names some `validator`.
    ∃ validator perIncrement, state.validators.data[index.toNat]? = some validator ∧
      -- The base reward per increment at that total is `perIncrement`.
      getBaseRewardPerIncrement preset total = .ok perIncrement ∧
      -- The base reward is their product, with the effective balance in whole increments.
      base.toNat = validator.effectiveBalance.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
        perIncrement.toNat := by
  simp only [getBaseReward, altair, ↓reduceIte, bind_ok_iff, liftArith, mapError_ok_iff,
    mulChecked_ok_iff, divChecked_ok_iff_div_eq] at computed
  obtain ⟨validator, found, _, ⟨-, rfl⟩, perIncrement, per, -, product⟩ := computed
  refine ⟨validator, perIncrement, ?_, per, by rw [product, UInt64.toNat_div]⟩
  unfold getValidator at found
  split at found
  · rename_i read
    cases found
    exact read
  · cases found

/-- The base reward of a validator divides by zero exactly on a zero divisor that it reaches.

From Altair that divisor is the increment or the root of the total, and before it the root. -/
theorem getBaseReward_eq_divisionByZero_iff {state : BeaconState preset fork} {total : Gwei}
    {index : ValidatorIndex} {validator : Validator}
    -- The index names `validator`.
    (found : getValidator state index = .ok validator) :
    -- The base reward fails with a division by zero exactly in the cases below.
    getBaseReward state total index = .error (.arith .divisionByZero) ↔
      if .altair ≤ fork then
        -- From Altair, the increment is zero.
        preset.EFFECTIVE_BALANCE_INCREMENT = 0 ∨
          -- Or the total is zero, and the product for one increment fits in 64 bits.
          (total = 0 ∧ preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
            preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
      -- Before Altair, the total is zero, and the product for the validator fits in 64 bits.
      else total = 0 ∧
        validator.effectiveBalance.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64 := by
  have root (amount : Gwei) : integerSquareroot amount = 0 ↔ amount = 0 := by
    rw [← UInt64.toNat_inj, ← UInt64.toNat_inj, toNat_integerSquareroot]
    exact Nat.sqrt_eq_zero
  unfold getBaseReward getBaseRewardPerIncrement
  simp only [found, ok_bind]
  split
  · by_cases zero : preset.EFFECTIVE_BALANCE_INCREMENT = 0
    · simp [zero, divChecked, liftArith, Except.mapError, bind, Except.bind]
    · by_cases fits : preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
          preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64
      · by_cases empty : total = 0
        · simp [zero, divChecked, mulChecked_of_lt fits, root, empty, fits, liftArith,
            Except.mapError, bind, Except.bind]
        · simp only [divChecked, zero, root, empty, ↓reduceIte, mulChecked_of_lt fits, liftArith,
            Except.mapError, bind, Except.bind, false_and, or_self, iff_false]
          -- With both divisors positive, only the last product can fail, by an overflow.
          cases product : mulChecked
              (validator.effectiveBalance / preset.EFFECTIVE_BALANCE_INCREMENT)
              (preset.EFFECTIVE_BALANCE_INCREMENT * preset.BASE_REWARD_FACTOR /
                integerSquareroot total) with
          | ok _ => simp
          | error fault => rw [(mulChecked_error_iff.mp product).1]; simp
      · simp [zero, divChecked, mulChecked, fits, liftArith, Except.mapError, bind, Except.bind]
  · by_cases fits : validator.effectiveBalance.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64
    · by_cases empty : total = 0
      · simp [divChecked, mulChecked_of_lt fits, root, empty, fits, liftArith, Except.mapError,
          bind, Except.bind]
      · simp [divChecked, mulChecked_of_lt fits, root, empty, liftArith, Except.mapError, bind,
          Except.bind, pure, Except.pure]
    · simp [mulChecked, fits, liftArith, Except.mapError, bind, Except.bind]

/-- The base reward reads only the effective balance of its validator, the total and the fork. -/
theorem getBaseReward_congr {f h : Base.Fork} {a : BeaconState preset f}
    {b : BeaconState preset h} {total : Gwei} {first second : ValidatorIndex}
    -- The first index is in the registry, since the error of a missing validator names its index.
    (inside : first.toNat < a.validators.data.size)
    -- The two indices read the same effective balance, or both read no validator.
    (same : (a.validators.data[first.toNat]?).map (·.effectiveBalance) =
      (b.validators.data[second.toNat]?).map (·.effectiveBalance))
    -- The two validators may sit in one state, or in two states whose forks agree on Altair.
    (altair : Base.Fork.altair ≤ f ↔ Base.Fork.altair ≤ h := by rfl) :
    -- The two validators read the same base reward.
    getBaseReward a total first = getBaseReward b total second := by
  unfold getBaseReward getValidator
  rw [Array.getElem?_eq_getElem inside] at same ⊢
  -- The second index is in its registry too, with the same effective balance.
  cases found : b.validators.data[second.toNat]? <;>
    simp only [found, Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq] at same
  simp only [bind, Except.bind, same, altair]

end EthLib.Consensus
