module

public import EthLib.Consensus.Proofs.Transition.BalanceNotRaised
public import EthLib.Consensus.Proofs.Transition.InactivityLeak
public import EthLib.Consensus.Proofs.Transition.InactivityLeakEpoch
import EthLib.Consensus.Proofs.Transition.ValidatorKeys

/-!
# Proofs: one epoch of a leak for one validator, in the form of the trace bound

The trace bound of an inactivity leak follows one validator from epoch to epoch.

This module derives one step of that trace from one epoch transition, from Altair.

The blocks and slots before the next epoch are not covered here.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

/-- The update of the effective balances reads a balance at each position of the registry.

So it succeeds only when each validator has a balance. -/
private theorem balance_of_processEffectiveBalanceUpdates
    (computed : processEffectiveBalanceUpdates state = .ok after) {index : Nat}
    (inside : index < state.validators.data.size) :
    ∃ balance, state.balances.data[index]? = some balance :=
  processEffectiveBalanceUpdates_owned computed (Array.getElem?_eq_getElem inside)

/-- One leak epoch of a validator, from Altair: its balance does not rise. -/
theorem leakEpoch_processEpoch
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- The epoch transition succeeds.
    (computed : processEpoch config checks state = .ok after)
    -- The registry is within its limit.
    (within : state.RegistryWithinLimit)
    -- The state before the epoch leaks.
    (leak : isInInactivityLeak state = .ok true)
    -- The epoch transition does not raise the finalized epoch.
    (stalled : after.finalizedCheckpoint.epoch ≤ state.finalizedCheckpoint.epoch)
    -- Before the epoch, the registry holds `validator` at `index`.
    {index : Nat} {validator : Validator} (found : state.validators.data[index]? = some validator)
    -- From Electra, no pending deposit carries the key of the validator.
    (unnamed : ∀ electra : .pectra ≤ fork, ∀ deposit ∈ (state.pendingDeposits electra).data,
      deposit.pubkey ≠ validator.pubkey)
    -- From Electra, no pending consolidation targets the validator.
    (untargeted : ∀ electra : .pectra ≤ fork,
      ∀ consolidation ∈ (state.pendingConsolidations electra).data,
        consolidation.targetIndex.toNat ≠ index) :
    -- The step is the state after the epoch: its balance, its effective balance and its score.
    ∃ balance settled effective now,
      -- The trace bound reads its balance `balance`, score and effective balance before the epoch.
      state.balances.data[index]? = some balance ∧
      -- After the epoch it is `settled`, the balance the trace bound reads at the effective update.
      after.balances.data[index]? = some settled ∧
      -- In a leak the balance does not rise, for any validator: after the epoch it is no higher.
      settled ≤ balance ∧
      -- The update uses the largest effective balance of the validator before the epoch.
      updatedEffectiveBalance preset (maxEffectiveBalanceAtFork preset fork validator) settled
        -- From that balance, it takes the old effective balance to `effective`.
        validator.effectiveBalance = .ok effective ∧
      -- After the epoch the validator is `now`, with effective balance `effective`.
      after.validators.data[index]? = some now ∧ now.effectiveBalance = effective ∧
      -- It keeps its key and its withdrawal credentials.
      now.pubkey = validator.pubkey ∧
      now.withdrawalCredentials = validator.withdrawalCredentials ∧
      -- Suppose also that it is eligible.
      (isEligibleValidator (getPreviousEpoch state) validator = .ok true →
        -- Suppose also that its flags of the previous epoch lack the timely target.
        (∀ flags, (state.previousEpochParticipation altair).data[index]? = some flags →
          hasFlag flags TIMELY_TARGET_FLAG_INDEX = false) →
        -- Its score is `score` before the epoch and `score'` after it.
        ∃ score score',
          (state.inactivityScores altair).data[index]? = some score ∧
          (after.inactivityScores altair).data[index]? = some score' ∧
          -- Then its score gains the score bias.
          score'.toNat = score.toNat + config.INACTIVITY_SCORE_BIAS.toNat ∧
          -- Its balance falls by at least its old effective balance times the new score.
          settled.toNat ≤ balance.toNat - validator.effectiveBalance.toNat * score'.toNat /
            -- That product is divided by the score bias times the penalty quotient, rounding down.
            (config.INACTIVITY_SCORE_BIAS.toNat *
              -- The penalty quotient is that of the fork, and the subtraction stops at zero.
              (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat)) := by
  have altairRun : processEpochAltair config checks state altair = .ok after := by
    rwa [← processEpoch_of_altair altair]
  obtain ⟨justified, scored, rewarded, settledState, updated, kept, justifiedOk, sameBalances,
    sameValidators, scoredOk, rewardedOk, raised, atKept, keptEffective, keptCredentials,
    updatedOk, afterBalances, afterValidators, scoreKept⟩ :=
    balanceNotRaised_processEpochAltair altairRun found unnamed untargeted
  -- Finality does not advance, so the state after justification leaks.
  obtain ⟨justified', justifiedOk', advanced⟩ :=
    processEpoch_finalized_lt_or_isInInactivityLeak leak computed
  have sameJustified : justified' = justified :=
    Except.ok.inj (justifiedOk'.symm.trans justifiedOk)
  rw [sameJustified] at advanced
  have leaking : isInInactivityLeak justified = .ok true :=
    advanced.resolve_left fun lt => absurd stalled (UInt64.not_le.mpr lt)
  -- The state after justification has the same slot, registry, balances and flags.
  have keeps := processJustificationAndFinalization_keeps justifiedOk
  have previousEq : getPreviousEpoch justified = getPreviousEpoch state := by
    unfold getPreviousEpoch getCurrentEpoch
    rw [processJustificationAndFinalization_slot justifiedOk]
  have withinJustified : justified.RegistryWithinLimit := by
    unfold BeaconState.RegistryWithinLimit
    rw [sameValidators]
    exact within
  have inside : index < state.validators.data.size := (Array.getElem?_eq_some_iff.mp found).1
  have insideJustified : index < justified.validators.data.size := by
    rw [sameValidators]
    exact inside
  have atJustified : justified.validators.data[index] = validator := by
    have foundJustified := found
    rw [← sameValidators] at foundJustified
    exact (Array.getElem?_eq_some_iff.mp foundJustified).2
  obtain ⟨total, source, target, -, -, targetOk, facts⟩ :=
    processRewardsAndPenalties_of_leak altair withinJustified leaking scoredOk rewardedOk
  obtain ⟨isEligible, eligibleOk, notEligible, active⟩ := facts index insideJustified
  rw [atJustified, previousEq] at eligibleOk
  -- The later steps raise no balance, and the update of the effective balances keeps them.
  obtain ⟨settled, owned⟩ := balance_of_processEffectiveBalanceUpdates updatedOk
    (Array.getElem?_eq_some_iff.mp atKept).1
  obtain ⟨earlier, atEarlier, lower⟩ := raised settled owned
  -- In a leak the rewards raise no balance either.
  have rewardsLower : ∃ balance, justified.balances.data[index]? = some balance ∧
      earlier ≤ balance := by
    cases isEligible with
    | false =>
      refine ⟨earlier, ?_, UInt64.le_refl _⟩
      rw [← (notEligible rfl).1]
      exact atEarlier
    | true =>
      obtain ⟨base, balance, balance', score, score', -, atBalance, atBalance', -, -, -,
        balanceEq⟩ := active rfl
      rw [atBalance', Option.some.injEq] at atEarlier
      subst atEarlier
      refine ⟨balance, atBalance, ?_⟩
      rw [UInt64.le_iff_toNat_le, balanceEq]
      exact Nat.sub_le _ _
  obtain ⟨balance, atBalance, earlierLower⟩ := rewardsLower
  obtain ⟨effective, atUpdated, effectiveOk⟩ :=
    processEffectiveBalanceUpdates_effectiveBalance_eq updatedOk atKept owned
  rw [keptEffective, maxEffectiveBalanceAtFork_of_credentials keptCredentials]
    at effectiveOk
  -- The key of the validator stays at its position through the epoch.
  obtain ⟨justified'', justifiedOk'', frame⟩ := processEpoch_frame computed
  have sameJustified' : justified'' = justified :=
    Except.ok.inj (justifiedOk''.symm.trans justifiedOk)
  rw [sameJustified'] at frame
  have foundJustified := found
  rw [← sameValidators] at foundJustified
  obtain ⟨current, atCurrent, currentKey⟩ :=
    validators_getElem?_of_validatorKeys_prefix frame.pubkeysPrefix foundJustified
  rw [afterValidators, atUpdated, Option.some.injEq] at atCurrent
  subst atCurrent
  refine ⟨balance, settled, effective, { kept with effectiveBalance := effective }, ?_, ?_,
    UInt64.le_trans lower earlierLower, effectiveOk, ?_, rfl, currentKey, keptCredentials, ?_⟩
  · rw [← sameBalances]
    exact atBalance
  · rw [afterBalances, processEffectiveBalanceUpdates_balances updatedOk]
    exact owned
  · rw [afterValidators]
    exact atUpdated
  intro eligible untimely
  rw [eligible] at eligibleOk
  obtain ⟨base, balance', rewardedBalance, score, score', -, atBalance', atRewarded, atScore,
    atScore', scoreEq, balanceEq⟩ := active (Except.ok.inj eligibleOk).symm
  obtain rfl : balance' = balance := Option.some.inj (atBalance'.symm.trans atBalance)
  rw [atRewarded, Option.some.injEq] at atEarlier
  subst atEarlier
  -- The validator is not in the target set: its previous flags lack the target flag.
  have small : index < 2 ^ 64 := by
    have limit := preset.VALIDATOR_REGISTRY_LIMIT.toNat_lt
    unfold BeaconState.RegistryWithinLimit at within
    omega
  have differ : getPreviousEpoch justified ≠ getCurrentEpoch justified := by
    have later := getCurrentEpoch_ne_genesis_of_leak leaking
    have positive : (getCurrentEpoch justified).toNat ≠ 0 := fun zero =>
      later (UInt64.toNat_inj.mp (by simpa [GENESIS_EPOCH] using zero))
    intro same
    have := getPreviousEpoch_toNat justified
    rw [same] at this
    omega
  have notTarget : index.toUInt64 ∉ target := by
    intro member
    obtain ⟨-, -, flags, atFlags, set⟩ :=
      mem_getUnslashedParticipatingIndices targetOk _ member
    simp only [differ, ↓reduceIte, keeps.2.2.2.2.2.2.2.2.1] at atFlags
    simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small] at atFlags
    rw [untimely flags atFlags] at set
    exact Bool.false_ne_true set
  simp only [notTarget, ↓reduceIte] at scoreEq balanceEq
  rw [atJustified] at balanceEq
  refine ⟨score, score', ?_, ?_, scoreEq, ?_⟩
  · have scores : justified.inactivityScores = state.inactivityScores := by
      obtain rfl | ⟨_, _, _, weighed⟩ := processJustificationAndFinalization_ok justifiedOk
      · rfl
      · have rest := weighJustificationAndFinalization_frame weighed
        rw [← rest]
    rw [← scores]
    exact atScore
  · rw [scoreKept altair]
    exact atScore'
  · rw [UInt64.le_iff_toNat_le, balanceEq] at lower
    exact Nat.le_trans lower
      (Nat.sub_le_sub_left (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)) _)

/-- The slot that ends an epoch of a leak, for one validator, from Altair. -/
theorem leakEpoch_advanceSlot
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- The slot takes `state` to `after`.
    (computed : advanceSlot config checks state = .ok after)
    -- The next slot is the first of an epoch.
    (ends : (state.slot + 1) % preset.SLOTS_PER_EPOCH = 0)
    -- The registry of `state` is within its limit.
    (within : state.RegistryWithinLimit)
    -- The state before the slot is in an inactivity leak.
    (leak : isInInactivityLeak state = .ok true)
    -- The finalized epoch does not rise from `state` to `after`.
    (stalled : after.finalizedCheckpoint.epoch ≤ state.finalizedCheckpoint.epoch)
    -- The registry of `state` holds `validator` at the position `index`.
    {index : Nat} {validator : Validator} (found : state.validators.data[index]? = some validator)
    -- From Electra, no pending deposit of `state` carries the public key of `validator`.
    (unnamed : ∀ electra : .pectra ≤ fork, ∀ deposit ∈ (state.pendingDeposits electra).data,
      deposit.pubkey ≠ validator.pubkey)
    -- From Electra, no pending consolidation of `state` targets the position.
    (untargeted : ∀ electra : .pectra ≤ fork,
      ∀ consolidation ∈ (state.pendingConsolidations electra).data,
        consolidation.targetIndex.toNat ≠ index) :
    -- Some balances, an effective balance and a validator record exist.
    ∃ balance settled effective now,
      -- The balance at the position before the slot is `balance`.
      state.balances.data[index]? = some balance ∧
      -- The balance at the position after the slot is `settled`.
      after.balances.data[index]? = some settled ∧
      -- The balance does not rise.
      settled ≤ balance ∧
      -- The update of the effective balance from `settled` gives `effective`.
      updatedEffectiveBalance preset (maxEffectiveBalanceAtFork preset fork validator) settled
        validator.effectiveBalance = .ok effective ∧
      -- The registry of `after` holds `now` at the position.
      after.validators.data[index]? = some now ∧
      -- The effective balance of `now` is `effective`.
      now.effectiveBalance = effective ∧
      -- The public key stays.
      now.pubkey = validator.pubkey ∧
      -- The withdrawal credentials stay.
      now.withdrawalCredentials = validator.withdrawalCredentials ∧
      -- Assume the validator is eligible for the previous epoch.
      (isEligibleValidator (getPreviousEpoch state) validator = .ok true →
        -- Assume it has no target flag for the previous epoch.
        (∀ flags, (state.previousEpochParticipation altair).data[index]? = some flags →
          hasFlag flags TIMELY_TARGET_FLAG_INDEX = false) →
        -- Then the validator has an inactivity score before and after the slot.
        ∃ score score',
          -- The score before the slot is `score`.
          (state.inactivityScores altair).data[index]? = some score ∧
          -- The score after the slot is `score'`.
          (after.inactivityScores altair).data[index]? = some score' ∧
          -- The score rises by the bias.
          score'.toNat = score.toNat + config.INACTIVITY_SCORE_BIAS.toNat ∧
          -- The balance after the slot is at most the balance before less the penalty of `score'`.
          settled.toNat ≤ balance.toNat - validator.effectiveBalance.toNat * score'.toNat /
            (config.INACTIVITY_SCORE_BIAS.toNat *
              (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat)) := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  have same : run.next = state.slot + 1 := by
    apply UInt64.toNat_inj.mp
    have bound := run.next.toNat_lt_size
    have sum := run.next_toNat
    rw [sum, UInt64.toNat_add, UInt64.toNat_one]
    simp only [UInt64.size] at bound
    omega
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have epochedOk := run.epochedOk
  rw [same, processEpochIfLastSlot_of_boundary ends, cachedEq] at epochedOk
  -- The other steps of the slot keep these facts.
  exact leakEpoch_processEpoch altair epochedOk within leak stalled found unnamed untargeted

end EthLib.Consensus
