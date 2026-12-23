module

public import EthLib.Consensus.Accessors
public import EthLib.Consensus.Churn
public import EthLib.Consensus.Participation
public import EthLib.Consensus.Proofs.Transition.EpochJustification
public import EthLib.Consensus.Transition.EpochJustification
public import EthLib.Consensus.Transition.Operations
import EthLib.Base.Except
import EthLib.Base.Proofs.MapM
import EthLib.Base.Proofs.Uint64
import EthLib.Consensus.Proofs.Churn
import EthLib.Consensus.Proofs.Transition.Block

/-!
# Proofs: churn, eligibility, flags and justification

These rules weigh balances at the end of an epoch, or when a vote is included.

From Electra activations and exits share a part of the churn, up to a maximum.

A validator joins the activation queue with enough effective balance.

A newly set participation flag adds its weighted base reward to a numerator.

Justification shifts its bits by one epoch, then weighs the target balances.

Each rule gets its full result here, as a value or as an exact condition.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz

variable {preset : Preset} {fork : Fork}

/-- From Electra the churn that activations and exits share, for the total active balance `T`.

It is `max(MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA, floor(T / CHURN_LIMIT_QUOTIENT))`.

That is rounded down to an increment.

That churn is then capped at `MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT`.

A quotient of 0 is an error, and so is an increment of 0. -/
theorem getActivationExitChurnLimit_ok_iff {config : Config} {state : BeaconState preset fork}
    {churn : Gwei} :
    getActivationExitChurnLimit config state = .ok churn ↔ ∃ total whole,
      getTotalActiveBalance state = .ok total ∧ config.CHURN_LIMIT_QUOTIENT ≠ 0 ∧
        roundToIncrement preset (max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA
          (total / config.CHURN_LIMIT_QUOTIENT)) = .ok whole ∧
        min config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT whole = churn := by
  simp only [getActivationExitChurnLimit, bind_ok_iff, getBalanceChurnLimit_ok_iff, pure,
    Except.pure, Except.ok.injEq]
  constructor
  · rintro ⟨whole, ⟨total, totalOk, quotient, rounded⟩, capped⟩
    exact ⟨total, whole, totalOk, quotient, rounded, capped⟩
  · rintro ⟨total, whole, totalOk, quotient, rounded, capped⟩
    exact ⟨whole, ⟨total, totalOk, quotient, rounded⟩, capped⟩

/-- From Electra a validator may join the activation queue exactly when:

- it is not in the queue yet;
- and its effective balance is at least the activation balance. -/
theorem isEligibleForActivationQueue_iff_of_electra (electra : .pectra ≤ fork)
    {validator : Validator} :
    isEligibleForActivationQueue preset fork validator = true ↔
      validator.activationEligibilityEpoch = FAR_FUTURE_EPOCH ∧
        preset.MIN_ACTIVATION_BALANCE ≤ validator.effectiveBalance := by
  simp [isEligibleForActivationQueue, electra]

/-- Before Electra a validator may join the activation queue exactly when:

- it is not in the queue yet;
- and its effective balance is the maximum. -/
theorem isEligibleForActivationQueue_iff_of_lt_electra (before : fork < .pectra)
    {validator : Validator} :
    isEligibleForActivationQueue preset fork validator = true ↔
      validator.activationEligibilityEpoch = FAR_FUTURE_EPOCH ∧
        validator.effectiveBalance = preset.MAX_EFFECTIVE_BALANCE := by
  have notElectra : ¬ Fork.pectra ≤ fork := Nat.not_le_of_lt before
  simp [isEligibleForActivationQueue, notElectra]

/-- The byte of the flag at an index below 8 is `2^i`, for the index `i`.

The Altair beacon chain specification makes the flags one byte, §Types, ParticipationFlags. -/
theorem flagBit_toNat {flagIndex : UInt64} (small : flagIndex < 8) :
    (flagBit flagIndex).toNat = 2 ^ flagIndex.toNat := by
  obtain ⟨index, rfl⟩ : ∃ index : Fin 8, index.val.toUInt64 = flagIndex :=
    ⟨⟨_, UInt64.lt_iff_toNat_lt.mp small⟩, UInt64.ofNat_toNat⟩
  revert index
  decide

/-- One flag of one attester, set when the attestation earns it and the attester lacks it. -/
theorem addFlagReward_eq_ok_iff {state : BeaconState preset fork} {total : Gwei}
    {earned : List UInt64} {index : ValidatorIndex} {flags : ParticipationFlags}
    {numerator : Gwei} {flag : Fin PARTICIPATION_FLAG_WEIGHTS.length}
    {result : ParticipationFlags × Gwei} :
    -- The step on one flag gives `result` exactly when the case below that applies holds.
    addFlagReward state total earned index (flags, numerator) flag = .ok result ↔
      -- The attestation earns the flag and the attester does not hold it yet.
      if flag.val.toUInt64 ∈ earned ∧ hasFlag flags flag.val.toUInt64 = false then
        -- The base reward of the attester is computed.
        ∃ reward, getBaseReward state total index = .ok reward ∧
          -- The numerator plus the reward times the weight of the flag stays below `2^64`.
          numerator.toNat + reward.toNat * PARTICIPATION_FLAG_WEIGHTS[flag].toNat < 2 ^ 64 ∧
          -- The flag is set, and the weighted reward is added to the numerator.
          result = (addFlag flags flag.val.toUInt64,
            numerator + reward * PARTICIPATION_FLAG_WEIGHTS[flag])
      -- Otherwise the flags and the numerator stay as they are.
      else result = (flags, numerator) := by
  unfold addFlagReward
  dsimp only
  by_cases set : flag.val.toUInt64 ∈ earned ∧ hasFlag flags flag.val.toUInt64 = false
  · rw [ite_eq_left set, ite_eq_left set]
    simp only [bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff, mulChecked_ok_iff,
      addChecked_ok_iff, pure, Except.pure, Except.ok.injEq]
    constructor
    · rintro ⟨reward, rewardOk, weighted, ⟨product, weightedValue⟩, sum, ⟨fits, sumValue⟩, rfl⟩
      have product : weighted = reward * PARTICIPATION_FLAG_WEIGHTS[flag] := UInt64.toNat_inj.mp
        (by rw [weightedValue, UInt64.toNat_mul, Nat.mod_eq_of_lt product])
      refine ⟨reward, rewardOk, by rw [← weightedValue]; exact fits, ?_⟩
      rw [Prod.mk.injEq]
      exact ⟨rfl, UInt64.toNat_inj.mp (by rw [sumValue, ← product, Uint64.toNat_add_of_lt fits])⟩
    · rintro ⟨reward, rewardOk, fits, rfl⟩
      have product : reward.toNat * PARTICIPATION_FLAG_WEIGHTS[flag].toNat < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.le_add_left _ _) fits
      have weighted : (reward * PARTICIPATION_FLAG_WEIGHTS[flag]).toNat =
          reward.toNat * PARTICIPATION_FLAG_WEIGHTS[flag].toNat := by
        rw [UInt64.toNat_mul, Nat.mod_eq_of_lt product]
      have sum := weighted ▸ fits
      exact ⟨reward, rewardOk, _, ⟨product, weighted⟩, _, ⟨sum, Uint64.toNat_add_of_lt sum⟩, rfl⟩
  · rw [ite_eq_right set, ite_eq_right set]
    simp only [pure, Except.pure, Except.ok.injEq]
    exact eq_comm

/-- The attesting balance of some pending attestations is computed exactly when:

- their unslashed signers are computed;
- and the total balance of those signers is computed, which it then is. -/
theorem getAttestingBalance_eq_ok_iff {config : Config} {state : BeaconState preset fork}
    {attestations : Array (PendingAttestation preset)} {balance : Gwei} :
    getAttestingBalance config state attestations = .ok balance ↔
      ∃ indices, getUnslashedAttestingIndices config state attestations = .ok indices ∧
        getTotalBalance state indices = .ok balance :=
  bind_ok_iff

/-- The bits of justification moved one epoch back: a cleared bit, then all but the oldest bit. -/
theorem shiftJustificationBits_toList (bits : Bitvector JUSTIFICATION_BITS_LENGTH.toNat) :
    (shiftJustificationBits bits).toList = false :: bits.bits.toList.dropLast := by
  obtain ⟨⟨⟨l⟩, size⟩⟩ := bits
  match l, size with
  | [_, _, _, _], _ => rfl

/-- From Altair, justification and finalization succeed exactly when one of two cases holds. -/
theorem processJustificationAndFinalizationAltair_eq_ok_iff
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    {state after : BeaconState preset fork} :
    -- Justification and finalization succeed with `after` exactly when one case below holds.
    processJustificationAndFinalizationAltair state altair = .ok after ↔
      -- In the first two epochs, the state stays as it is.
      (getCurrentEpoch state ≤ GENESIS_EPOCH + 1 ∧ after = state) ∨
      -- Or the current epoch comes after the first two epochs.
      GENESIS_EPOCH + 1 < getCurrentEpoch state ∧
      ∃ (previous current : List ValidatorIndex) (total previousBalance currentBalance : Gwei),
        -- The unslashed validators with the timely target flag in the previous epoch are computed.
        getUnslashedParticipatingIndices state altair TIMELY_TARGET_FLAG_INDEX
          (getPreviousEpoch state) = .ok previous ∧
        -- The unslashed validators with the timely target flag in the current epoch are computed.
        getUnslashedParticipatingIndices state altair TIMELY_TARGET_FLAG_INDEX
          (getCurrentEpoch state) = .ok current ∧
        -- The total active balance is computed.
        getTotalActiveBalance state = .ok total ∧
        -- The total balance of the previous target validators is computed.
        getTotalBalance state previous = .ok previousBalance ∧
        -- The total balance of the current target validators is computed.
        getTotalBalance state current = .ok currentBalance ∧
        -- Those three balances are weighed into the result.
        weighJustificationAndFinalization state total previousBalance currentBalance =
          .ok after := by
  unfold processJustificationAndFinalizationAltair
  split
  · next early =>
    simp only [pure, Except.pure, Except.ok.injEq]
    constructor
    · rintro rfl
      exact .inl ⟨early, rfl⟩
    · rintro (⟨-, rfl⟩ | ⟨late, -⟩)
      · rfl
      · exact absurd early (UInt64.not_le.mpr late)
  · next late =>
    simp only [bind_ok_iff, liftAccessor_ok]
    constructor
    · rintro ⟨p, pOk, c, cOk, t, tOk, pb, pbOk, cb, cbOk, weighed⟩
      exact .inr ⟨UInt64.not_le.mp late, p, c, t, pb, cb, pOk, cOk, tOk, pbOk, cbOk, weighed⟩
    · rintro (⟨early, -⟩ | ⟨-, p, c, t, pb, cb, pOk, cOk, tOk, pbOk, cbOk, weighed⟩)
      · exact absurd early late
      · exact ⟨p, pOk, c, cOk, t, tOk, pb, pbOk, cb, cbOk, weighed⟩

/-- Justification and finalization succeed exactly when one of two cases holds, at every fork. -/
theorem processJustificationAndFinalization_eq_ok_iff {config : Config}
    {state after : BeaconState preset fork} :
    -- Justification and finalization succeed with `after` exactly when one case below holds.
    processJustificationAndFinalization config state = .ok after ↔
      -- In the first two epochs, the state stays as it is.
      (getCurrentEpoch state ≤ GENESIS_EPOCH + 1 ∧ after = state) ∨
      -- Or the current epoch comes after the first two epochs.
      GENESIS_EPOCH + 1 < getCurrentEpoch state ∧
      ∃ (previous current : List ValidatorIndex) (total previousBalance currentBalance : Gwei),
        -- The target indices of the previous epoch are computed.
        targetIndices config state (getPreviousEpoch state) = .ok previous ∧
        -- The target indices of the current epoch are computed.
        targetIndices config state (getCurrentEpoch state) = .ok current ∧
        -- The total active balance is computed.
        getTotalActiveBalance state = .ok total ∧
        -- The total balance of the previous target validators is computed.
        getTotalBalance state previous = .ok previousBalance ∧
        -- The total balance of the current target validators is computed.
        getTotalBalance state current = .ok currentBalance ∧
        -- Those three balances are weighed into the result.
        weighJustificationAndFinalization state total previousBalance currentBalance =
          .ok after := by
  refine ⟨processJustificationAndFinalization_reads, ?_⟩
  rintro (⟨early, rfl⟩ | ⟨late, p, c, t, pb, cb, pOk, cOk, tOk, pbOk, cbOk, weighed⟩)
  · unfold processJustificationAndFinalization processJustificationAndFinalizationAltair
    by_cases altair : .altair ≤ fork
    · rw [dite_eq_left altair, ite_eq_left early]
      rfl
    · rw [dite_eq_right altair, ite_eq_left early]
      rfl
  · unfold processJustificationAndFinalization
    by_cases altair : .altair ≤ fork
    · rw [dite_eq_left altair]
      simp only [targetIndices, altair, ↓reduceDIte, liftAccessor_ok] at pOk cOk
      exact (processJustificationAndFinalizationAltair_eq_ok_iff altair).mpr
        (.inr ⟨late, p, c, t, pb, cb, pOk, cOk, tOk, pbOk, cbOk, weighed⟩)
    · rw [dite_eq_right altair, ite_eq_right (UInt64.not_le.mpr late)]
      simp only [targetIndices, altair, ↓reduceDIte, bind_ok_iff, liftAccessor_ok] at pOk cOk
      obtain ⟨pp, ppOk, pOk⟩ := pOk
      obtain ⟨cp, cpOk, cOk⟩ := cOk
      simp only [bind_ok_iff, liftAccessor_ok, getAttestingBalance]
      exact ⟨pp, ppOk, cp, cpOk, t, tOk, pb, ⟨p, pOk, pbOk⟩, cb, ⟨c, cOk, cbOk⟩, weighed⟩

end EthLib.Consensus
