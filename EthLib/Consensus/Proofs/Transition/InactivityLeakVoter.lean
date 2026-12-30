module

public import EthLib.Consensus.Proofs.Transition.InactivityLeakTrace
import EthLib.Consensus.Proofs.Transition.Totality.EpochBeforeAltair

/-!
# Proofs: one epoch of a leak lowers no balance of a voter

In a leak the voters keep their stake, so their share can grow to two thirds of the active stake.

From Altair, one epoch lowers no balance of an unslashed voter, in a leak or not.

That voter must be the source of no pending consolidation.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

/-- The balance at a position does not fall from one state to another.

A position with no balance in the first state counts as not lowered. -/
def BalanceNotLowered (index : Nat) (state after : BeaconState preset fork) : Prop :=
  ∀ earlier, state.balances.data[index]? = some earlier →
    ∃ later, after.balances.data[index]? = some later ∧ earlier ≤ later

/-- A state lowers no balance under itself. -/
theorem BalanceNotLowered.refl (index : Nat) (state : BeaconState preset fork) :
    BalanceNotLowered index state state :=
  fun earlier found => ⟨earlier, found, UInt64.le_refl _⟩

/-- Two steps that lower no balance at a position lower none there. -/
theorem BalanceNotLowered.trans {index : Nat} {first second third : BeaconState preset fork}
    (one : BalanceNotLowered index first second) (two : BalanceNotLowered index second third) :
    BalanceNotLowered index first third := by
  intro earlier found
  obtain ⟨middle, atMiddle, low⟩ := one earlier found
  obtain ⟨later, atThird, lower⟩ := two middle atMiddle
  exact ⟨later, atThird, UInt64.le_trans low lower⟩

/-- A step that keeps the balances lowers none. -/
theorem BalanceNotLowered.of_balances (same : after.balances = state.balances) (index : Nat) :
    BalanceNotLowered index state after := by
  intro earlier found
  exact ⟨earlier, by rw [same]; exact found, UInt64.le_refl _⟩

/-- An active, unslashed validator with a flag of a recent epoch participates with it there. -/
theorem mem_getUnslashedParticipatingIndices_of_recent_flag
    -- The fork is Altair or later.
    {altair : .altair ≤ fork}
    -- The epoch is the current one when `current` holds, and the previous one otherwise.
    {flagIndex : UInt64} {result : List ValidatorIndex} (current : Bool)
    -- The read of the participants with the flag in that epoch succeeds with `result`.
    (computed : getUnslashedParticipatingIndices state altair flagIndex
      (if current then getCurrentEpoch state else getPreviousEpoch state) = .ok result)
    -- The previous epoch is not the current one.
    (differ : getPreviousEpoch state ≠ getCurrentEpoch state) {index : ValidatorIndex}
    -- The validator index is active in the epoch.
    (active : index ∈ getActiveValidatorIndices state
      (if current then getCurrentEpoch state else getPreviousEpoch state))
    -- The validator index names `validator`.
    {validator : Validator} (found : getValidator state index = .ok validator)
    -- The validator is not slashed.
    (unslashed : validator.slashed = false) {flags : ParticipationFlags}
    -- The participation of the epoch holds `flags` for the validator.
    (flagged : (if current then state.currentEpochParticipation altair
      else state.previousEpochParticipation altair).data[index.toNat]? = some flags)
    -- The flag is set in `flags`.
    (set : hasFlag flags flagIndex = true) :
    -- The validator index is among the participants.
    index ∈ result := by
  have recent : (if current then getCurrentEpoch state else getPreviousEpoch state) =
      getPreviousEpoch state ∨
      (if current then getCurrentEpoch state else getPreviousEpoch state) =
        getCurrentEpoch state := by
    cases current <;> simp
  have participation : (if (if current then getCurrentEpoch state else getPreviousEpoch state) =
      getCurrentEpoch state then (state.currentEpochParticipation altair).data
      else (state.previousEpochParticipation altair).data)[index.toNat]? = some flags := by
    cases current <;> simpa [differ] using flagged
  unfold getUnslashedParticipatingIndices at computed
  dsimp only at computed
  rw [ite_eq_left recent] at computed
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨activeIndices, checked, read, readOk, rfl⟩ := computed
  have member : index ∈ activeIndices := (getActiveValidatorIndicesChecked_ok checked).symm ▸ active
  obtain ⟨entry, listed, step⟩ := exists_mem_of_mapM_ok readOk member
  rw [participation] at step
  dsimp only at step
  -- The read succeeds, so the flag index is below 8.
  --
  -- The flags are one byte: Altair beacon chain specification, §Types.
  split at step
  · cases step
  simp only [found, bind, Except.bind, Except.ok.injEq] at step
  subst step
  simp only [List.mem_map, List.mem_filter]
  exact ⟨_, ⟨listed, by simp [set, unslashed]⟩, rfl⟩

/-- A validator with a flag of the previous epoch participates with it there. -/
theorem mem_getUnslashedParticipatingIndices_of_flag
    -- The fork is Altair or later.
    {altair : .altair ≤ fork}
    {flagIndex : UInt64} {result : List ValidatorIndex}
    -- The read of the participants with the flag in the previous epoch succeeds with `result`.
    (computed : getUnslashedParticipatingIndices state altair flagIndex (getPreviousEpoch state) =
      .ok result)
    -- The previous epoch is not the current one.
    (differ : getPreviousEpoch state ≠ getCurrentEpoch state)
    -- The position is below `2^64`.
    {index : Nat} (small : index < 2 ^ 64)
    -- The registry holds `validator` at the position.
    {validator : Validator} (found : state.validators.data[index]? = some validator)
    -- The validator is active in the previous epoch.
    (active : isActiveValidator validator (getPreviousEpoch state) = true)
    -- The validator is not slashed.
    (unslashed : validator.slashed = false) {flags : ParticipationFlags}
    -- The participation of the previous epoch holds `flags` at the position.
    (flagged : (state.previousEpochParticipation altair).data[index]? = some flags)
    -- The flag is set in `flags`.
    (set : hasFlag flags flagIndex = true) :
    -- The position, as a validator index, is among the participants.
    index.toUInt64 ∈ result := by
  have fits : index.toUInt64.toNat = index := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' small]
  refine mem_getUnslashedParticipatingIndices_of_recent_flag false computed differ
    (mem_getActiveValidatorIndices_of_isActiveAt
      (isActiveAt_eq_true_iff.mpr ⟨validator, by rw [fits]; exact found, active⟩))
    (getValidator_eq_ok_iff.mpr (by rw [fits]; exact found)) unslashed ?_ set
  rw [fits]
  exact flagged

/-- From Altair, a pending deposit keeps each validator and the consolidations.

It lowers no balance at a position that holds a validator. -/
theorem applyPendingDeposit_balanceNotLowered {deposit : PendingDeposit} (altair : .altair ≤ fork)
    (computed : applyPendingDeposit config checks state deposit = .ok after) {index : Nat}
    (inside : index < state.validators.data.size) :
    ValidatorsKept state after ∧ BalanceNotLowered index state after ∧
      after.pendingConsolidations = state.pendingConsolidations := by
  rcases applyPendingDeposit_cases computed with rfl | ⟨position, raised⟩ | ⟨-, added⟩
  · exact ⟨ValidatorsKept.refl _, BalanceNotLowered.refl index _, rfl⟩
  · refine ⟨ValidatorsKept.of_eq (increaseBalance_validators raised), fun earlier found => ?_, ?_⟩
    · obtain ⟨later, atLater, grown⟩ := balance_increaseBalance raised found
      refine ⟨later, atLater, UInt64.le_iff_toNat_le.mpr ?_⟩
      rw [grown]
      exact Nat.le_add_right _ _
    · obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
      rfl
  · obtain ⟨kept, balance, consolidations, -⟩ := addValidatorToRegistry_kept altair added inside
    exact ⟨kept, fun earlier found => ⟨earlier, by rw [balance]; exact found, UInt64.le_refl _⟩,
      consolidations⟩

private def PendingDepositVoterKept (index : Nat) (s t : BeaconState preset fork) : Prop :=
  index < s.validators.data.size → ValidatorsKept s t ∧ BalanceNotLowered index s t ∧
    t.pendingConsolidations = s.pendingConsolidations

private theorem PendingDepositVoterKept.refl (s : BeaconState preset fork) (index : Nat) :
    PendingDepositVoterKept index s s :=
  fun _ => ⟨ValidatorsKept.refl s, BalanceNotLowered.refl index s, rfl⟩

private theorem PendingDepositVoterKept.trans {s m t : BeaconState preset fork} {index : Nat}
    (one : PendingDepositVoterKept index s m) (two : PendingDepositVoterKept index m t) :
    PendingDepositVoterKept index s t := by
  intro inside
  obtain ⟨first, raised, same⟩ := one inside
  -- The position still holds a validator before the second step.
  obtain ⟨_, atMiddle, -⟩ := first index _ (Array.getElem?_eq_getElem inside)
  obtain ⟨second, raised', same'⟩ := two (Array.getElem?_eq_some_iff.mp atMiddle).1
  exact ⟨first.trans second, raised.trans raised', same'.trans same⟩

/-- A pass over pending deposits keeps each validator and the consolidations. -/
theorem passPendingDeposits_balanceNotLowered {stop : PendingDeposit → Bool} {nextEpoch : Epoch}
    -- The fork is Altair or later, and `index` is a position.
    {available : Gwei} (altair : .altair ≤ fork) {index : Nat} :
    -- For any deposits, state and running totals of the pass.
    ∀ {deposits : List PendingDeposit} {state : BeaconState preset fork} {processed : Gwei}
      {count : Nat} {postponed : Array PendingDeposit} {pass},
      -- The pass over the deposits succeeds with `pass`.
      passPendingDeposits config checks stop nextEpoch available state processed count postponed
        deposits = .ok pass →
      -- The position holds a validator.
      index < state.validators.data.size →
      -- Each validator keeps its position, key, effective balance, credentials and slashing.
      ValidatorsKept state pass.1.state ∧
        -- The balance at the position is not lowered.
        BalanceNotLowered index state pass.1.state ∧
        -- The pending consolidations stay.
        pass.1.state.pendingConsolidations = state.pendingConsolidations := fun computed =>
  passPendingDeposits_of (PendingDepositVoterKept index) (fun s => .refl s index)
    (fun one two => .trans one two) (fun credited =>
      applyPendingDeposit_balanceNotLowered altair credited) computed

/-- From Electra, the pending deposits keep each validator and the consolidations.

They lower no balance at a position that holds a validator. -/
theorem processPendingDeposits_balanceNotLowered {electra : .pectra ≤ fork}
    (computed : processPendingDeposits config checks state electra = .ok after) {index : Nat}
    (inside : index < state.validators.data.size) :
    ValidatorsKept state after ∧ BalanceNotLowered index state after ∧
      after.pendingConsolidations = state.pendingConsolidations := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) electra
  exact (processPendingDeposits_of (PendingDepositVoterKept index) (fun s => .refl s index)
    (fun one two => .trans one two) (fun credited =>
      applyPendingDeposit_balanceNotLowered altair credited)
    (fun s _ _ _ => ⟨ValidatorsKept.refl s, BalanceNotLowered.refl index s, rfl⟩) computed) inside

/-- A pass over pending consolidations lowers no balance of a validator that cannot yet leave. -/
theorem passPendingConsolidations_balanceNotLowered_of_waiting {nextEpoch : Epoch} {index : Nat} :
    -- The claim holds for every list of consolidations, starting state and result.
    ∀ {consolidations : List PendingConsolidation} {state : BeaconState preset fork} {result},
      -- The pass over the consolidations from `state` succeeds with `result`.
      passPendingConsolidations nextEpoch state consolidations = .ok result →
      -- For each consolidation from `index`, `nextEpoch` precedes its withdrawable epoch.
      (∀ c ∈ consolidations, c.sourceIndex.toNat = index → ∀ w,
        state.validators.data[index]? = some w → nextEpoch < w.withdrawableEpoch) →
      -- The pass lowers no balance of the validator at `index`.
      BalanceNotLowered index state result.1
  | [], _, _, computed, _ => by
    simp only [passPendingConsolidations, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact BalanceNotLowered.refl index _
  | consolidation :: rest, state, result, computed, apart => by
    have others : ∀ c ∈ rest, c.sourceIndex.toNat = index → ∀ w,
        state.validators.data[index]? = some w → nextEpoch < w.withdrawableEpoch :=
      fun c member => apart c (List.mem_cons_of_mem _ member)
    obtain ⟨source, sourceOk, ⟨-, _, _, recur, rfl⟩ | ⟨-, -, rfl⟩ |
      ⟨-, notWithdrawable, _, _, raised, _, _, -, lowerOk, raiseOk, recur, rfl⟩⟩ :=
      passPendingConsolidations_steps computed
    · exact (passPendingConsolidations_balanceNotLowered_of_waiting recur others :)
    · exact BalanceNotLowered.refl index _
    have sourceRead := getValidator_eq_ok_iff.mp sourceOk
    -- The source is not the validator, which is not yet withdrawable.
    have other : consolidation.sourceIndex.toNat ≠ index := by
      intro same
      rw [same] at sourceRead
      exact notWithdrawable (apart consolidation List.mem_cons_self same source sourceRead)
    have step : BalanceNotLowered index state raised := by
      intro earlier found
      obtain ⟨kept, keptAt, keptEq⟩ := balance_decreaseBalance lowerOk found
      rw [ite_eq_right_iff.mpr (fun h => absurd h other)] at keptEq
      obtain ⟨grown, grownAt, grownEq⟩ := balance_increaseBalance raiseOk keptAt
      refine ⟨grown, grownAt, UInt64.le_iff_toNat_le.mpr ?_⟩
      rw [grownEq, keptEq]
      exact Nat.le_add_right _ _
    have validators : raised.validators = state.validators :=
      (increaseBalance_validators raiseOk).trans (decreaseBalance_validators lowerOk)
    exact step.trans (passPendingConsolidations_balanceNotLowered_of_waiting recur
      fun c member same w read => others c member same w (by rw [← validators]; exact read) :)

/-- A pass over pending consolidations lowers no balance of a validator that is no source. -/
theorem passPendingConsolidations_balanceNotLowered {nextEpoch : Epoch} {index : Nat} :
    ∀ {consolidations : List PendingConsolidation} {state : BeaconState preset fork} {result},
      passPendingConsolidations nextEpoch state consolidations = .ok result →
      (∀ consolidation ∈ consolidations, consolidation.sourceIndex.toNat ≠ index) →
      BalanceNotLowered index state result.1 :=
  fun computed unsourced => passPendingConsolidations_balanceNotLowered_of_waiting computed
    fun c member same => absurd same (unsourced c member)

/-- From Electra, the pending consolidations lower no balance of a validator that is no source.

The consolidations are those of the queue before the step. -/
theorem processPendingConsolidations_balanceNotLowered {electra : .pectra ≤ fork}
    (computed : processPendingConsolidations state electra = .ok after) {index : Nat}
    (unsourced : ∀ consolidation ∈ (state.pendingConsolidations electra).data,
      consolidation.sourceIndex.toNat ≠ index) :
    BalanceNotLowered index state after := by
  obtain ⟨result, passed, balances, -⟩ := processPendingConsolidations_pass computed
  intro earlier found
  obtain ⟨later, atLater, low⟩ := passPendingConsolidations_balanceNotLowered passed
    (fun c member => unsourced c (by simpa using member)) earlier found
  exact ⟨later, by rw [balances]; exact atLater, low⟩


/-- Checked rewards with no penalty at a position lower nothing there. -/
private theorem deltas_fold_le {index : Nat} {deltas : List (RewardsAndPenalties)}
    (free : ∀ delta ∈ deltas, delta.penalties.getD index 0 = 0) {start result : Gwei}
    (folded : deltas.foldlM (fun balance delta =>
      Except.map (fun raised => Uint64.saturatingSub raised (delta.penalties.getD index 0))
        (Uint64.addChecked balance (delta.rewards.getD index 0))) start = .ok result) :
    start ≤ result := by
  have run := toNat_foldlM_addChecked_saturatingSub folded
  have total := unpaidPenalty_balance start.toNat (deltas.map fun delta =>
    ((delta.rewards.getD index 0).toNat, (delta.penalties.getD index 0).toNat))
  have none : ((deltas.map fun delta => ((delta.rewards.getD index 0).toNat,
      (delta.penalties.getD index 0).toNat)).map Prod.snd).sum = 0 :=
    List.sum_eq_zero fun penalty member => by
      obtain ⟨delta, inside, rfl⟩ := List.mem_map.mp (List.map_map ▸ member)
      show (delta.penalties.getD index 0).toNat = 0
      rw [free delta inside]
      rfl
  rw [UInt64.le_iff_toNat_le, run]
  omega

/-- With the timely source and target flags, the rewards and penalties lower no balance.

This holds in a leak too: a validator with the timely target flag pays no inactivity penalty. -/
private theorem rewards_not_lowered
    -- The fork is Altair or later, and the registry is within its limit.
    (altair : .altair ≤ fork) (within : state.RegistryWithinLimit)
    -- The rewards and penalties take `state` to `after`.
    (computed : processRewardsAndPenalties config state = .ok after)
    -- The registry holds `validator` at `index`.
    {index : Nat} {validator : Validator} (found : state.validators.data[index]? = some validator)
    -- The validator is not slashed.
    (unslashed : validator.slashed = false)
    -- If it is eligible, its flags of the previous epoch have the timely source and target.
    (voted : isEligibleValidator (getPreviousEpoch state) validator = .ok true →
      ∃ flags, (state.previousEpochParticipation altair).data[index]? = some flags ∧
        hasFlag flags TIMELY_SOURCE_FLAG_INDEX = true ∧
        hasFlag flags TIMELY_TARGET_FLAG_INDEX = true) :
    -- Its balance does not fall.
    BalanceNotLowered index state after := by
  by_cases genesis : getCurrentEpoch state = GENESIS_EPOCH
  · rw [processRewardsAndPenalties_genesis config genesis] at computed
    cases computed
    exact BalanceNotLowered.refl _ _
  obtain ⟨flagDeltas, inactivityDeltas, flagged, penalized, balances⟩ :=
    processRewardsAndPenalties_balances_of_altair altair genesis computed
  have finRange : List.finRange PARTICIPATION_FLAG_WEIGHTS.length =
      [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := rfl
  rw [finRange] at flagged
  simp only [List.mapM_cons, List.mapM_nil, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq] at flagged
  obtain ⟨⟨sourceRewards, sourcePenalties⟩, sourceOk, _, ⟨⟨targetRewards, targetPenalties⟩,
    targetOk, _, ⟨⟨headRewards, headPenalties⟩, headOk, _, rfl, rfl⟩, rfl⟩, rfl⟩ := flagged
  obtain ⟨inactivityRewards, inactivityPenalties⟩ := inactivityDeltas
  have inside : index < state.validators.data.size := (Array.getElem?_eq_some_iff.mp found).1
  have atIndex : state.validators.data[index] = validator := (Array.getElem?_eq_some_iff.mp found).2
  obtain ⟨source, _, _, sourceRead, -, -, sourceFacts⟩ :=
    getFlagIndexDeltas_getD within.indexable sourceOk
  obtain ⟨target, _, _, targetRead, -, -, targetFacts⟩ :=
    getFlagIndexDeltas_getD within.indexable targetOk
  obtain ⟨matching, matchingRead, inactivityFacts⟩ :=
    getInactivityPenaltyDeltas_getD_of_altair altair within.indexable penalized
  obtain rfl : target = matching :=
    (Except.ok.inj (matchingRead.symm.trans (by exact targetRead))).symm
  obtain ⟨eligible, eligibleOk, sourceNo, sourceYes⟩ := sourceFacts index inside
  obtain ⟨eligible₂, eligibleOk₂, targetNo, targetYes⟩ := targetFacts index inside
  obtain ⟨eligible₃, eligibleOk₃, inactivityReward, inactivityExempt, -⟩ :=
    inactivityFacts index inside
  obtain rfl : eligible = eligible₂ := Except.ok.inj (eligibleOk.symm.trans eligibleOk₂)
  obtain rfl : eligible = eligible₃ := Except.ok.inj (eligibleOk.symm.trans eligibleOk₃)
  have headZero : headPenalties.getD index 0 = 0 := getFlagIndexDeltas_head headOk (by decide) _
  have zeros : sourcePenalties.getD index 0 = 0 ∧ targetPenalties.getD index 0 = 0 ∧
      inactivityPenalties.getD index 0 = 0 := by
    cases eligible with
    | false => exact ⟨(sourceNo rfl).2, (targetNo rfl).2, inactivityExempt (.inl rfl)⟩
    | true =>
      rw [atIndex] at eligibleOk
      obtain ⟨flags, flaggedAt, sourceSet, targetSet⟩ := voted eligibleOk
      have active : isActiveValidator validator (getPreviousEpoch state) = true := by
        cases isActive : isActiveValidator validator (getPreviousEpoch state)
        · simp [isEligibleValidator, isActive, unslashed, pure, Except.pure] at eligibleOk
        · rfl
      have small : index < 2 ^ 64 := by
        have limit := preset.VALIDATOR_REGISTRY_LIMIT.toNat_lt
        unfold BeaconState.RegistryWithinLimit at within
        omega
      have differ : getPreviousEpoch state ≠ getCurrentEpoch state := by
        have positive : (getCurrentEpoch state).toNat ≠ 0 := fun zero =>
          genesis (UInt64.toNat_inj.mp (by simpa [GENESIS_EPOCH] using zero))
        intro same
        have := getPreviousEpoch_toNat state
        rw [same] at this
        omega
      have inSource := mem_getUnslashedParticipatingIndices_of_flag sourceRead differ small found
        active unslashed flaggedAt sourceSet
      have inTarget := mem_getUnslashedParticipatingIndices_of_flag targetRead differ small found
        active unslashed flaggedAt targetSet
      obtain ⟨_, -, paidSource, -⟩ := sourceYes rfl
      obtain ⟨_, -, paidTarget, -⟩ := targetYes rfl
      obtain ⟨_, -, -, sourceZero⟩ := paidSource inSource
      obtain ⟨_, -, -, targetZero⟩ := paidTarget inTarget
      exact ⟨sourceZero, targetZero, inactivityExempt (.inr inTarget)⟩
  intro earlier atEarlier
  have atLater := (balances index).1 inside
  rw [atEarlier] at atLater
  refine ⟨_, atLater, deltas_fold_le ?_ ((balances index).2.1 inside earlier atEarlier)⟩
  intro delta member
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact zeros.1
  · exact zeros.2.1
  · exact headZero
  · exact zeros.2.2

/-- From Altair, an epoch lowers no balance of an unslashed validator that voted in time.

This holds in a leak or not, as long as no pending consolidation has it as its source. -/
theorem processEpoch_balanceNotLowered_of_voted
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- The epoch transition takes `state` to `after`.
    (computed : processEpoch config checks state = .ok after)
    -- The registry is within its limit.
    (within : state.RegistryWithinLimit)
    -- The registry holds `validator` at `index`.
    {index : Nat} {validator : Validator} (found : state.validators.data[index]? = some validator)
    -- The validator is not slashed.
    (unslashed : validator.slashed = false)
    -- If it is eligible, its flags of the previous epoch have the timely source and target.
    (voted : isEligibleValidator (getPreviousEpoch state) validator = .ok true →
      ∃ flags, (state.previousEpochParticipation altair).data[index]? = some flags ∧
        hasFlag flags TIMELY_SOURCE_FLAG_INDEX = true ∧
        hasFlag flags TIMELY_TARGET_FLAG_INDEX = true)
    -- From Electra, no pending consolidation has it as its source.
    (unsourced : ∀ electra : .pectra ≤ fork,
      ∀ consolidation ∈ (state.pendingConsolidations electra).data,
        consolidation.sourceIndex.toNat ≠ index) :
    -- Its balance does not fall.
    BalanceNotLowered index state after := by
  have altairRun : processEpochAltair config checks state altair = .ok after := by
    rwa [← processEpoch_of_altair altair]
  rw [processEpochAltair_eq_run] at altairRun
  -- From Altair, an epoch lowers a balance in three ways.
  -- - The rewards and penalties charge a validator that misses the timely source or target flag.
  -- - The slashings charge a slashed validator.
  -- - From Electra, a pending consolidation moves the balance of its source.
  obtain ⟨run⟩ := (EpochTrace.run_ok_iff.mp altairRun).through_payments
  match run with
  | { justified, justifiedOk, scored, scoredOk, rewarded, rewardedOk, registered,
      registeredOk, slashed, slashedOk, reset, resetOk, deposited, depositedOk, consolidated,
      consolidatedOk, paid, paidOk, settled, settledOk := between, updated, updatedOk,
      laterOk := trace, .. } => ?_
  have justifiedEq : processJustificationAndFinalization config state = .ok justified :=
    EpochStage.action_cases.mp justifiedOk
  have scoredEq := EpochStage.action_cases.mp scoredOk
  simp only [EpochStage.Edge, altair, ↓reduceDIte] at scoredEq
  have rewardedEq : processRewardsAndPenalties config scored = .ok rewarded :=
    EpochStage.action_cases.mp rewardedOk
  have registeredEq : processRegistryUpdates config rewarded = .ok registered :=
    EpochStage.action_cases.mp registeredOk
  have slashedEq : processSlashings registered = .ok slashed :=
    EpochStage.action_cases.mp slashedOk
  have updatedEq : processEffectiveBalanceUpdates settled = .ok updated :=
    EpochStage.action_cases.mp updatedOk
  -- Justification keeps the balances, the registry, the consolidations and the flags.
  have justifiedSame : justified.balances = state.balances ∧
      justified.validators = state.validators ∧
      justified.pendingConsolidations = state.pendingConsolidations ∧
      justified.previousEpochParticipation = state.previousEpochParticipation := by
    obtain rfl | ⟨_, _, _, weighed⟩ := processJustificationAndFinalization_ok justifiedEq
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · have rest := weighJustificationAndFinalization_frame weighed
      exact ⟨by rw [← rest], by rw [← rest], by rw [← rest], by rw [← rest]⟩
  have previousEq : getPreviousEpoch justified = getPreviousEpoch state := by
    unfold getPreviousEpoch getCurrentEpoch
    rw [processJustificationAndFinalization_slot justifiedEq]
  have withinJustified : justified.RegistryWithinLimit := by
    unfold BeaconState.RegistryWithinLimit
    rw [justifiedSame.2.1]
    exact within
  have inside : index < state.validators.data.size := (Array.getElem?_eq_some_iff.mp found).1
  have insideJustified : index < justified.validators.data.size := by
    rw [justifiedSame.2.1]
    exact inside
  have foundJustified : justified.validators.data[index]? = some validator := by
    rw [justifiedSame.2.1]
    exact found
  have atJustified : justified.validators.data[index] = validator :=
    (Array.getElem?_eq_some_iff.mp foundJustified).2
  -- The scores and the rewards keep the registry and the consolidations.
  have scoredFrame := processInactivityUpdates_frame scoredEq
  have rewardedFrame := processRewardsAndPenalties_frame rewardedEq
  have rewardedValidators : rewarded.validators = state.validators :=
    (congrArg BeaconState.validators rewardedFrame).trans
      ((congrArg BeaconState.validators scoredFrame).trans justifiedSame.2.1)
  have rewardedConsolidations : rewarded.pendingConsolidations = state.pendingConsolidations :=
    (congrArg BeaconState.pendingConsolidations rewardedFrame).trans
      ((congrArg BeaconState.pendingConsolidations scoredFrame).trans justifiedSame.2.2.1)
  have scoredSlot : scored.slot = justified.slot :=
    (congrArg BeaconState.slot scoredFrame).trans rfl
  have scoredValidators : scored.validators = justified.validators :=
    (congrArg BeaconState.validators scoredFrame).trans rfl
  have withinScored : scored.RegistryWithinLimit := by
    unfold BeaconState.RegistryWithinLimit
    rw [scoredValidators]
    exact withinJustified
  have previousScored : getPreviousEpoch scored = getPreviousEpoch state := by
    rw [← previousEq]
    unfold getPreviousEpoch getCurrentEpoch
    rw [scoredSlot]
  have paidStep : BalanceNotLowered index scored rewarded := by
    refine rewards_not_lowered altair withinScored rewardedEq
      (by rw [scoredValidators]; exact foundJustified) unslashed fun eligible => ?_
    rw [previousScored] at eligible
    obtain ⟨flags, flagged, both⟩ := voted eligible
    refine ⟨flags, ?_, both⟩
    rw [show scored.previousEpochParticipation = justified.previousEpochParticipation from
      (congrArg BeaconState.previousEpochParticipation scoredFrame).trans rfl, justifiedSame.2.2.2]
    exact flagged
  have toRewarded : BalanceNotLowered index state rewarded :=
    (BalanceNotLowered.of_balances ((congrArg BeaconState.balances scoredFrame).trans
      justifiedSame.1) index).trans paidStep
  -- The registry updates keep the validator unslashed, and keep the balances.
  obtain ⟨registryKept, registryConsolidations⟩ := processRegistryUpdates_kept registeredEq
  have foundRewarded : rewarded.validators.data[index]? = some validator := by
    rw [rewardedValidators]
    exact found
  obtain ⟨atRegistered, foundRegistered, sameRegistered⟩ :=
    registryKept index validator foundRewarded
  have insideRegistered : index < registered.validators.data.size :=
    (Array.getElem?_eq_some_iff.mp foundRegistered).1
  -- The slashings charge only slashed validators.
  have slashedFrame := processSlashings_frame slashedEq
  have slashedBalance : slashed.balances.data[index]? = registered.balances.data[index]? := by
    have notDue : ∀ epoch, ¬ SlashingPenaltyDue preset epoch atRegistered := fun _ due => by
      have charged := due.1
      rw [sameRegistered.2.2.2, unslashed] at charged
      exact Bool.false_ne_true charged
    by_cases electra : .pectra ≤ fork
    · have withinRegistered : registered.RegistryWithinLimit := by
        unfold BeaconState.RegistryWithinLimit
        rw [(sameSizes_processRegistryUpdates registeredEq).1, rewardedValidators]
        exact within
      obtain ⟨_, _, _, _, each⟩ :=
        processSlashings_balances_of_electra electra withinRegistered.indexable slashedEq
      obtain ⟨charged, atCharged, balanceEq⟩ := (each index).1 insideRegistered
      rw [foundRegistered, Option.some.injEq] at atCharged
      subst atCharged
      rw [balanceEq]
      simp [notDue]
    · obtain ⟨_, _, _, _, each⟩ :=
        processSlashings_balances_of_lt_electra (Nat.lt_of_not_le electra) slashedEq
      obtain ⟨charged, atCharged, balanceEq⟩ := (each index).1 insideRegistered
      rw [foundRegistered, Option.some.injEq] at atCharged
      subst atCharged
      rw [balanceEq]
      simp [notDue]
  -- The eth1 vote reset keeps the registry, the balances and the consolidations.
  have resetSame : reset.validators = slashed.validators ∧ reset.balances = slashed.balances ∧
      reset.pendingConsolidations = slashed.pendingConsolidations := by
    have edge := EpochStage.action_cases.mp resetOk
    simp only [EpochStage.Edge] at edge
    split at edge
    · have frame := processEth1DataReset_frame edge
      exact ⟨by rw [frame], by rw [frame], by rw [frame]⟩
    · subst edge
      exact ⟨rfl, rfl, rfl⟩
  -- The deposits only raise balances.
  have insideReset : index < reset.validators.data.size := by
    rw [resetSame.1, congrArg BeaconState.validators slashedFrame]
    exact insideRegistered
  have depositedStep : ValidatorsKept reset deposited ∧ BalanceNotLowered index reset deposited ∧
      deposited.pendingConsolidations = reset.pendingConsolidations := by
    have edge := EpochStage.action_cases.mp depositedOk
    simp only [EpochStage.Edge] at edge
    split at edge
    · exact processPendingDeposits_balanceNotLowered edge insideReset
    · subst edge
      exact ⟨ValidatorsKept.refl _, BalanceNotLowered.refl index _, rfl⟩
  -- The consolidations lower only their sources.
  have consolidatedStep : consolidated.validators = deposited.validators ∧
      BalanceNotLowered index deposited consolidated := by
    have edge := EpochStage.action_cases.mp consolidatedOk
    simp only [EpochStage.Edge] at edge
    split at edge
    · rename_i electra
      refine ⟨(processPendingConsolidations_kept edge).1,
        processPendingConsolidations_balanceNotLowered edge ?_⟩
      rw [depositedStep.2.2, resetSame.2.2, congrArg BeaconState.pendingConsolidations slashedFrame,
        registryConsolidations, rewardedConsolidations]
      exact unsourced electra
    · subst edge
      exact ⟨rfl, BalanceNotLowered.refl index _⟩
  -- The builder payments keep the balances and the registry, and so do the later stages.
  have settledSame : settled.validators = consolidated.validators ∧
      settled.balances = consolidated.balances := by
    have edge := EpochStage.action_cases.mp paidOk
    have later := sameBalancesRegistryScores_between between
    simp only [EpochStage.Edge] at edge
    split at edge
    · have frame := processBuilderPendingPayments_eq edge
      exact ⟨by rw [later.2.1, frame], by rw [later.1, frame]⟩
    · subst edge
      exact ⟨later.2.1, later.1⟩
  have toSlashed : BalanceNotLowered index registered slashed := fun earlier atEarlier =>
    ⟨earlier, by rw [slashedBalance]; exact atEarlier, UInt64.le_refl _⟩
  have notLowered : BalanceNotLowered index state settled :=
    toRewarded.trans <| (BalanceNotLowered.of_balances
      (processRegistryUpdates_balances registeredEq) index).trans <| toSlashed.trans <|
      (BalanceNotLowered.of_balances resetSame.2.1 index).trans <| depositedStep.2.1.trans <|
      consolidatedStep.2.trans (BalanceNotLowered.of_balances settledSame.2 index)
  exact notLowered.trans (BalanceNotLowered.of_balances
    ((sameBalancesRegistryScores_tail altair trace).1.trans
      (processEffectiveBalanceUpdates_balances updatedEq)) index)

/-- One leak epoch of a voter, from Altair: its balance does not fall. -/
theorem voterEpoch_processEpoch
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- The epoch transition succeeds.
    (computed : processEpoch config checks state = .ok after)
    -- The registry is within its limit, and the state before the epoch leaks.
    (within : state.RegistryWithinLimit) (leak : isInInactivityLeak state = .ok true)
    -- The epoch transition does not raise the finalized epoch: one that does is not covered.
    (stalled : after.finalizedCheckpoint.epoch ≤ state.finalizedCheckpoint.epoch)
    -- Before the epoch, the registry holds `validator` at `index`.
    {index : Nat} {validator : Validator} (found : state.validators.data[index]? = some validator)
    -- The validator is unslashed.
    (unslashed : validator.slashed = false)
    -- If it is eligible, its flags of the previous epoch have the timely source and target.
    (voted : isEligibleValidator (getPreviousEpoch state) validator = .ok true →
      ∃ flags, (state.previousEpochParticipation altair).data[index]? = some flags ∧
        hasFlag flags TIMELY_SOURCE_FLAG_INDEX = true ∧
        hasFlag flags TIMELY_TARGET_FLAG_INDEX = true)
    -- No pending consolidation has it as its source.
    (unsourced : ∀ electra : .pectra ≤ fork,
      ∀ consolidation ∈ (state.pendingConsolidations electra).data,
        consolidation.sourceIndex.toNat ≠ index) :
    -- The validator has balances and effective balances around the epoch, and a record after it.
    ∃ balance settled effective now,
      -- Before the epoch its balance is `balance`.
      state.balances.data[index]? = some balance ∧
      -- After the epoch its balance is no lower.
      after.balances.data[index]? = some settled ∧ balance ≤ settled ∧
      -- The update uses the largest effective balance of the validator before the epoch.
      updatedEffectiveBalance preset (maxEffectiveBalanceAtFork preset fork validator) settled
        -- From that balance, it takes the old effective balance to `effective`.
        validator.effectiveBalance = .ok effective ∧
      -- After the epoch the validator is `now`, with effective balance `effective`.
      after.validators.data[index]? = some now ∧ now.effectiveBalance = effective ∧
      -- It keeps its key and its withdrawal credentials.
      now.pubkey = validator.pubkey ∧
      now.withdrawalCredentials = validator.withdrawalCredentials := by
  have altairRun : processEpochAltair config checks state altair = .ok after := by
    rwa [← processEpoch_of_altair altair]
  rw [processEpochAltair_eq_run] at altairRun
  obtain ⟨run⟩ := (EpochTrace.run_ok_iff.mp altairRun).through_payments
  match run with
  | { justified, justifiedOk, scored, scoredOk, rewarded, rewardedOk, registered,
      registeredOk, slashed, slashedOk, reset, resetOk, deposited, depositedOk, consolidated,
      consolidatedOk, paid, paidOk, settled, settledOk := between, updated, updatedOk,
      laterOk := trace, .. } => ?_
  have justifiedEq : processJustificationAndFinalization config state = .ok justified :=
    EpochStage.action_cases.mp justifiedOk
  have scoredEq := EpochStage.action_cases.mp scoredOk
  simp only [EpochStage.Edge, altair, ↓reduceDIte] at scoredEq
  have rewardedEq : processRewardsAndPenalties config scored = .ok rewarded :=
    EpochStage.action_cases.mp rewardedOk
  have registeredEq : processRegistryUpdates config rewarded = .ok registered :=
    EpochStage.action_cases.mp registeredOk
  have slashedEq : processSlashings registered = .ok slashed :=
    EpochStage.action_cases.mp slashedOk
  have updatedEq : processEffectiveBalanceUpdates settled = .ok updated :=
    EpochStage.action_cases.mp updatedOk
  -- Justification keeps the balances, the registry, the consolidations and the flags.
  have justifiedSame : justified.balances = state.balances ∧
      justified.validators = state.validators ∧
      justified.pendingConsolidations = state.pendingConsolidations ∧
      justified.previousEpochParticipation = state.previousEpochParticipation := by
    obtain rfl | ⟨_, _, _, weighed⟩ := processJustificationAndFinalization_ok justifiedEq
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · have rest := weighJustificationAndFinalization_frame weighed
      exact ⟨by rw [← rest], by rw [← rest], by rw [← rest], by rw [← rest]⟩
  -- Finality does not advance, so the state after justification leaks.
  obtain ⟨justified', justifiedOk', advanced⟩ :=
    processEpoch_finalized_lt_or_isInInactivityLeak leak computed
  have sameJustified : justified' = justified :=
    Except.ok.inj (justifiedOk'.symm.trans justifiedEq)
  rw [sameJustified] at advanced
  have leaking : isInInactivityLeak justified = .ok true :=
    advanced.resolve_left fun lt => absurd stalled (UInt64.not_le.mpr lt)
  have inside : index < state.validators.data.size := (Array.getElem?_eq_some_iff.mp found).1
  have insideJustified : index < justified.validators.data.size := by
    rw [justifiedSame.2.1]
    exact inside
  have foundJustified : justified.validators.data[index]? = some validator := by
    rw [justifiedSame.2.1]
    exact found
  -- The scores and the rewards keep the registry.
  have scoredFrame := processInactivityUpdates_frame scoredEq
  have rewardedFrame := processRewardsAndPenalties_frame rewardedEq
  have rewardedValidators : rewarded.validators = state.validators :=
    (congrArg BeaconState.validators rewardedFrame).trans
      ((congrArg BeaconState.validators scoredFrame).trans justifiedSame.2.1)
  -- The validator has a balance, since the rewards read one at each position.
  have later : getCurrentEpoch scored ≠ GENESIS_EPOCH := by
    have slot : scored.slot = justified.slot :=
      (congrArg BeaconState.slot scoredFrame).trans rfl
    unfold getCurrentEpoch
    rw [slot]
    exact getCurrentEpoch_ne_genesis_of_leak leaking
  obtain ⟨balance, atScored⟩ := balances_present_of_altair altair later rewardedEq index
    (by rw [congrArg BeaconState.validators scoredFrame]; exact insideJustified)
  have atBalance : state.balances.data[index]? = some balance := by
    rw [← justifiedSame.1, ← congrArg BeaconState.balances scoredFrame]
    exact atScored
  -- The registry updates keep the validator.
  obtain ⟨registryKept, -⟩ := processRegistryUpdates_kept registeredEq
  have foundRewarded : rewarded.validators.data[index]? = some validator := by
    rw [rewardedValidators]
    exact found
  obtain ⟨_, foundRegistered, -⟩ := registryKept index validator foundRewarded
  have insideRegistered : index < registered.validators.data.size :=
    (Array.getElem?_eq_some_iff.mp foundRegistered).1
  have slashedFrame := processSlashings_frame slashedEq
  -- The eth1 vote reset keeps the registry, the balances and the consolidations.
  have resetSame : reset.validators = slashed.validators ∧ reset.balances = slashed.balances ∧
      reset.pendingConsolidations = slashed.pendingConsolidations := by
    have edge := EpochStage.action_cases.mp resetOk
    simp only [EpochStage.Edge] at edge
    split at edge
    · have frame := processEth1DataReset_frame edge
      exact ⟨by rw [frame], by rw [frame], by rw [frame]⟩
    · subst edge
      exact ⟨rfl, rfl, rfl⟩
  -- The deposits only raise balances.
  have insideReset : index < reset.validators.data.size := by
    rw [resetSame.1, congrArg BeaconState.validators slashedFrame]
    exact insideRegistered
  have depositedStep : ValidatorsKept reset deposited ∧ BalanceNotLowered index reset deposited ∧
      deposited.pendingConsolidations = reset.pendingConsolidations := by
    have edge := EpochStage.action_cases.mp depositedOk
    simp only [EpochStage.Edge] at edge
    split at edge
    · exact processPendingDeposits_balanceNotLowered edge insideReset
    · subst edge
      exact ⟨ValidatorsKept.refl _, BalanceNotLowered.refl index _, rfl⟩
  -- The consolidations keep the registry.
  have consolidatedStep : consolidated.validators = deposited.validators := by
    have edge := EpochStage.action_cases.mp consolidatedOk
    simp only [EpochStage.Edge] at edge
    split at edge
    · exact (processPendingConsolidations_kept edge).1
    · subst edge
      rfl
  -- The builder payments keep the balances and the registry, and so do the later stages.
  have settledSame : settled.validators = consolidated.validators ∧
      settled.balances = consolidated.balances := by
    have edge := EpochStage.action_cases.mp paidOk
    have later := sameBalancesRegistryScores_between between
    simp only [EpochStage.Edge] at edge
    split at edge
    · have frame := processBuilderPendingPayments_eq edge
      exact ⟨by rw [later.2.1, frame], by rw [later.1, frame]⟩
    · subst edge
      exact ⟨later.2.1, later.1⟩
  -- The balance does not fall, and the steps after the effective balances keep it.
  have tail := sameBalancesRegistryScores_tail altair trace
  obtain ⟨settledBalance, owned, low⟩ := processEpoch_balanceNotLowered_of_voted altair computed
    within found unslashed voted unsourced balance atBalance
  rw [tail.1, processEffectiveBalanceUpdates_balances updatedEq] at owned
  -- The validator keeps its effective balance and its credentials until the update.
  have keptAll : ValidatorsKept rewarded settled :=
    registryKept.trans <|
      (ValidatorsKept.of_eq (congrArg BeaconState.validators slashedFrame)).trans <|
      (ValidatorsKept.of_eq resetSame.1).trans <| depositedStep.1.trans <|
      ValidatorsKept.of_eq (settledSame.1.trans consolidatedStep)
  obtain ⟨kept, atKept, sameKept⟩ := keptAll index validator foundRewarded
  obtain ⟨effective, atUpdated, effectiveOk⟩ :=
    processEffectiveBalanceUpdates_effectiveBalance_eq updatedEq atKept owned
  rw [sameKept.2.1, maxEffectiveBalanceAtFork_of_credentials sameKept.2.2.1] at effectiveOk
  refine ⟨balance, settledBalance, effective, { kept with effectiveBalance := effective },
    atBalance, ?_, low, effectiveOk, ?_, rfl, sameKept.1, sameKept.2.2.1⟩
  · rw [tail.1, processEffectiveBalanceUpdates_balances updatedEq]
    exact owned
  · rw [tail.2.1]
    exact atUpdated

/-- The slot that ends an epoch of a leak, for one voter, from Altair. -/
theorem voterEpoch_advanceSlot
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
    -- The validator is not slashed.
    (unslashed : validator.slashed = false)
    -- If it is eligible for the previous epoch, its flags of that epoch are `flags`.
    (voted : isEligibleValidator (getPreviousEpoch state) validator = .ok true →
      ∃ flags, (state.previousEpochParticipation altair).data[index]? = some flags ∧
        -- The source flag is set.
        hasFlag flags TIMELY_SOURCE_FLAG_INDEX = true ∧
        -- The target flag is set.
        hasFlag flags TIMELY_TARGET_FLAG_INDEX = true)
    -- From Electra, no pending consolidation of `state` has the position as source.
    (unsourced : ∀ electra : .pectra ≤ fork,
      ∀ consolidation ∈ (state.pendingConsolidations electra).data,
        consolidation.sourceIndex.toNat ≠ index) :
    -- Some balances, an effective balance and a validator record exist.
    ∃ balance settled effective now,
      -- The balance at the position before the slot is `balance`.
      state.balances.data[index]? = some balance ∧
      -- The balance at the position after the slot is `settled`.
      after.balances.data[index]? = some settled ∧
      -- The balance does not fall.
      balance ≤ settled ∧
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
      now.withdrawalCredentials = validator.withdrawalCredentials := by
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
  exact voterEpoch_processEpoch altair epochedOk within leak stalled found unslashed voted unsourced

end EthLib.Consensus
