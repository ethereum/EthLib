module

public import EthLib.Consensus.Proofs.Transition.InactivityLeakVoter
public import EthLib.Consensus.Proofs.Transition.RewardDeltas
public import EthLib.Consensus.Proofs.Transition.Totality.EpochBeforeAltair
public import EthLib.Consensus.Proofs.Transition.BlockLedger
public import EthLib.Consensus.Proofs.Transition.BlockStep
public import EthLib.Consensus.Proofs.Transition.BalanceCappedBlock
import EthLib.Consensus.Proofs.Transition.RegistryWrites

/-!
# Proofs: a validator that does its duty loses no balance

From Electra before PQ, an unslashed validator doing its duties loses balance only to withdrawals.

Each such withdrawal is expected by a block of the run and pays its own credential address.
-/

@[expose] public section

namespace EthLib.Consensus



open EthLib EthLib.Base EthLib.Consensus EthLib.Consensus.BlockLedger

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

/-! ## One epoch -/

/-- Checked rewards with no penalty at a position lower nothing there. -/
private theorem deltas_fold_le {index : Nat} {deltas : List (RewardsAndPenalties)}
    (free : ∀ delta ∈ deltas, delta.penalties.getD index 0 = 0) {start result : Gwei}
    (folded : deltas.foldlM (fun balance delta =>
      Except.map (fun raised => Uint64.saturatingSub raised (delta.penalties.getD index 0))
        (Uint64.addChecked balance (delta.rewards.getD index 0))) start = .ok result) :
    start ≤ result := by
  induction deltas generalizing start with
  | nil =>
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at folded
    exact folded ▸ UInt64.le_refl _
  | cons delta rest ih =>
    rw [List.foldlM_cons, bind_ok_iff] at folded
    obtain ⟨middle, first, others⟩ := folded
    refine UInt64.le_trans ?_ (ih (fun d m => free d (List.mem_cons_of_mem _ m)) others)
    rw [free delta List.mem_cons_self] at first
    cases added : Uint64.addChecked start (delta.rewards.getD index 0) with
    | error e => rw [added] at first; cases first
    | ok raised =>
      rw [added] at first
      have same : Uint64.saturatingSub raised 0 = middle := Except.ok.inj first
      have sum := (Uint64.addChecked_ok_iff.mp added).2
      rw [← same, UInt64.le_iff_toNat_le]
      simp only [Uint64.toNat_saturatingSub, UInt64.toNat_zero]
      omega

/-- With the timely source and target flags, the rewards and penalties lower no balance. -/
private theorem rewards_not_lowered (altair : .altair ≤ fork) (within : state.RegistryWithinLimit)
    -- Preconditions and conclusion for this step.
    (computed : processRewardsAndPenalties config state = .ok after)
    -- Hypothesis for this step.
    {index : Nat} {validator : Validator} (found : state.validators.data[index]? = some validator)
    -- Hypothesis for this step.
    (unslashed : validator.slashed = false)
    -- Hypothesis for this step.
    (voted : isEligibleValidator (getPreviousEpoch state) validator = .ok true →
      ∃ flags, (state.previousEpochParticipation altair).data[index]? = some flags ∧
        hasFlag flags TIMELY_SOURCE_FLAG_INDEX = true ∧
        hasFlag flags TIMELY_TARGET_FLAG_INDEX = true) :
    -- Conclusion for this step.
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

/-- An epoch lowers no balance of an unslashed validator that voted in time. -/
private theorem epoch_not_lowered (altair : .altair ≤ fork)
    -- Preconditions and conclusion for this step.
    (computed : processEpoch config checks state = .ok after)
    (within : state.RegistryWithinLimit)
    -- Hypothesis for this step.
    {index : Nat} {validator : Validator} (found : state.validators.data[index]? = some validator)
    -- Hypothesis for this step.
    (unslashed : validator.slashed = false)
    -- Hypothesis for this step.
    (voted : isEligibleValidator (getPreviousEpoch state) validator = .ok true →
      ∃ flags, (state.previousEpochParticipation altair).data[index]? = some flags ∧
        hasFlag flags TIMELY_SOURCE_FLAG_INDEX = true ∧
        hasFlag flags TIMELY_TARGET_FLAG_INDEX = true)
    -- Hypothesis for this step.
    (unsourced : ∀ electra : .pectra ≤ fork,
      ∀ consolidation ∈ (state.pendingConsolidations electra).data,
        consolidation.sourceIndex.toNat ≠ index) :
    -- Conclusion for this step.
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
  -- From Electra, a pending consolidation moves the balance of its source.

  -- The consolidations lower only their sources.

  -- The consolidations into a validator only raise its balance.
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
  -- The builder payments keep the balances and the registry.

  -- So do the stages after them and before the update.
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

/-! ## The operations of a block -/

/-- A validator that ends unslashed and did not switch to compounding holds no less.

A slashing mark and compounding credentials stay from the first state to the second. -/
private def Safe (i : ValidatorIndex) (s t : BeaconState preset fork) : Prop :=
  BalancesMatch s → BalancesMatch t ∧ ∀ v, s.validators.data[i.toNat]? = some v →
    ∃ w, t.validators.data[i.toNat]? = some w ∧
    (v.slashed = true → w.slashed = true) ∧
    (hasCompoundingWithdrawalCredential v = true → hasCompoundingWithdrawalCredential w = true) ∧
    (w.slashed = false →
      (hasCompoundingWithdrawalCredential w = true →
        hasCompoundingWithdrawalCredential v = true) →
      actualBalanceAt ⟨fork, s⟩ i.toNat ≤ actualBalanceAt ⟨fork, t⟩ i.toNat)

private theorem Safe.refl (i : ValidatorIndex) (s : BeaconState preset fork) : Safe i s s :=
  fun m => ⟨m, fun v found => ⟨v, found, id, id, fun _ _ => Nat.le_refl _⟩⟩

private theorem Safe.trans {i : ValidatorIndex} {s u t : BeaconState preset fork}
    (one : Safe i s u) (two : Safe i u t) : Safe i s t := by
  intro matched
  obtain ⟨matchedM, one⟩ := one matched
  obtain ⟨matchedT, two⟩ := two matchedM
  refine ⟨matchedT, fun v found => ?_⟩
  obtain ⟨m, atM, slashedM, compM, balM⟩ := one v found
  obtain ⟨w, atW, slashedW, compW, balW⟩ := two m atM
  refine ⟨w, atW, slashedW ∘ slashedM, compW ∘ compM, fun clean same => ?_⟩
  refine Nat.le_trans (balM ?_ fun c => same (compW c)) (balW clean fun c => compM (same c))
  cases flag : m.slashed with
  | false => rfl
  | true => rw [slashedW flag] at clean; cases clean

/-- A step that keeps the registry and the balances is safe. -/
private theorem Safe.of_eq {i : ValidatorIndex} {s t : BeaconState preset fork}
    (validators : t.validators = s.validators) (balances : t.balances = s.balances) :
    Safe i s t :=
  fun matched => ⟨by unfold BalancesMatch at matched ⊢; rw [validators, balances]; exact matched,
    fun v found => ⟨v, by rw [validators]; exact found, id, id, fun _ _ => by
      simp only [actualBalanceAt, balances]; exact Nat.le_refl _⟩⟩

/-- A balance ledger that charges only marked validators and pays no withdrawal is safe. -/
private theorem Safe.of_ledger {i : ValidatorIndex} {s t : BeaconState preset fork}
    (frame : Frame s t)
    {conv : Finset ValidatorIndex} {other slash : ValidatorIndex → ℕ}
    (ledger : Ledger s t ∅ conv 0 other slash)
    (marks : slash i ≠ 0 → ∃ w, t.validators.data[i.toNat]? = some w ∧ w.slashed = true) :
    Safe i s t := by
  refine fun matched => ⟨frame.balancesMatch matched, fun v found => ?_⟩
  have inside : i.toNat < t.validators.data.size :=
    Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp found).1 frame.registryGrows
  have atW := Array.getElem?_eq_getElem inside
  refine ⟨_, atW, frame.slashed _ _ _ found atW, fun comp => ?_, fun clean same => ?_⟩
  · by_cases switched : i ∈ conv
    · rw [ledger.fresh i switched v found] at comp
      cases comp
    · obtain ⟨w, atW', kept⟩ := ledger.kept i v switched found
      obtain rfl := Option.some.inj (atW.symm.trans atW')
      rw [kept]
      exact comp
  · have quiet : i ∉ conv := by
      intro switched
      obtain ⟨w, atW', comp⟩ := ledger.switched i switched
      obtain rfl := Option.some.inj (atW.symm.trans atW')
      have := same comp
      rw [ledger.fresh i switched v found] at this
      cases this
    have free : slash i = 0 := by
      by_contra charged
      obtain ⟨w, atW', marked⟩ := marks charged
      obtain rfl := Option.some.inj (atW.symm.trans atW')
      rw [marked] at clean
      cases clean
    have down := ledger.down i (Finset.notMem_empty i) quiet
    rw [free] at down
    simpa using down

private theorem safe_processProposerSlashing {i : ValidatorIndex} {s t : BeaconState preset fork}
    {slashing : ProposerSlashing _}
    (computed : processProposerSlashing config checks s slashing = .ok t) : Safe i s t := by
  obtain ⟨proposer, slashed, validator, -, -, -, marked, ledger, -⟩ :=
    ledger_processProposerSlashing computed
  refine Safe.of_ledger (frame_processProposerSlashing computed).toFrame ledger fun charged => ?_
  by_cases same : i = slashed
  · rw [same]
    exact marked
  · simp [same] at charged

private theorem safe_processAttesterSlashing {i : ValidatorIndex} {s t : BeaconState preset fork}
    {slashing : AttesterSlashing preset fork}
    (computed : processAttesterSlashing config checks s slashing = .ok t) : Safe i s t := by
  obtain ⟨proposer, slashed, -, marks, -, ledger⟩ := ledger_processAttesterSlashing computed
  refine Safe.of_ledger (frame_processAttesterSlashing computed).toFrame ledger fun charged => ?_
  by_cases member : i ∈ slashed
  · obtain ⟨_, later, -, -, atLater, marked⟩ := marks i member
    exact ⟨later, atLater, marked⟩
  · simp [member] at charged

/-- An attestation keeps the registry. -/
private theorem processAttestation_validators {s t : BeaconState preset fork} {parentSlot : Slot}
    {attestation : Attestation preset fork}
    (computed : processAttestation config checks s parentSlot attestation = .ok t) :
    t.validators = s.validators := by
  by_cases altair : Fork.altair ≤ fork
  · rw [processAttestation_of_altair altair] at computed
    obtain ⟨run, rfl⟩ := processAttestationAltair_steps computed
    have last : run.result.validators = run.raised.validators := by rw [run.result_writes]
    rw [last, increaseBalance_validators run.raisedOk, setEpochParticipation_eq]
  obtain ⟨_, _, _, _, _, recorded, _⟩ :=
    processAttestation_records (Nat.lt_of_not_le altair) computed
  have kept := recordPendingAttestation_ok recorded
  split at kept <;>
  · obtain ⟨_, rest⟩ := kept
    rw [← rest]

private theorem safe_processAttestation {i : ValidatorIndex} {s t : BeaconState preset fork}
    {parentSlot : Slot} {attestation : Attestation preset fork}
    (computed : processAttestation config checks s parentSlot attestation = .ok t) :
    Safe i s t := by
  refine fun matched => ⟨(frame_processAttestation computed).balancesMatch matched,
    fun v found => ?_⟩
  refine ⟨v, by rw [processAttestation_validators computed]; exact found, id, id, fun _ _ => ?_⟩
  have rises := balanceRises_processAttestation computed i.toNat
  cases read : s.balances.data[i.toNat]? with
  | none => simp [actualBalanceAt, read]
  | some earlier =>
    obtain ⟨later, atLater, low⟩ := rises earlier read
    simpa [actualBalanceAt, read, atLater] using UInt64.le_iff_toNat_le.mp low

/-- The operations of a block are safe for each validator. -/
private theorem safe_processOperations {i : ValidatorIndex} {s t : BeaconState preset fork}
    {body : BeaconBlockBody preset fork} {parentSlot : Slot}
    (computed : processOperations config checks s body parentSlot = .ok t) : Safe i s t := by
  obtain ⟨m, one, two⟩ := processOperations_parts_of (Safe i) (Safe i) (Safe.refl i) Safe.trans
    safe_processProposerSlashing safe_processAttesterSlashing safe_processAttestation
    (Safe.refl i) Safe.trans
    (fun ok => by
      intro matched
      obtain ⟨_, _, ledger, -⟩ := ledger_processDeposit matched ok
      exact Safe.of_ledger (frame_processDeposit ok).toFrame ledger (by simp) matched)
    (fun ok => Safe.of_ledger (frame_processVoluntaryExit ok).toFrame
      (ledger_processVoluntaryExit ok) (by simp))
    (fun ok => Safe.of_ledger (frame_processBlsToExecutionChange ok).toFrame
      (ledger_processBlsToExecutionChange ok) (by simp))
    (fun ok => by
      obtain ⟨conv, ledger, -⟩ := ledger_processExecutionRequests ok
      exact Safe.of_ledger (frame_processExecutionRequests ok).toFrame ledger (by simp))
    computed
  exact one.trans two

/-- The payload of the parent, with its requests, is safe for each validator. -/
private theorem safe_processParentExecutionPayload {i : ValidatorIndex}
    {s t : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks s gloas body = .ok t) :
    Safe i s t := by
  obtain ⟨conv, ledger, -⟩ := ledger_processParentExecutionPayload computed
  exact Safe.of_ledger (frame_processParentExecutionPayload computed).toFrame ledger (by simp)

/-! ## The index of the next withdrawal -/

/-- A step keeps the index of the next withdrawal. -/
private def Same (s t : BeaconState preset fork) : Prop :=
  t.nextWithdrawalIndex = s.nextWithdrawalIndex

private theorem Same.refl (s : BeaconState preset fork) : Same s s := rfl

private theorem Same.trans {s u t : BeaconState preset fork} (one : Same s u) (two : Same u t) :
    Same s t :=
  Eq.trans two one

private theorem Same.of_writes {s t : BeaconState preset fork} (step : WritesRegistry s t) :
    Same s t :=
  step.keeps fun _ _ => rfl

private theorem sameLaws : EpochFrameLaws (@Same preset fork) where
  refl := Same.refl
  trans one two := one.trans two
  setValidatorAt set _ _ _ _ _ := .of_writes (writesRegistry_setValidatorAt set)
  increaseBalance ok := .of_writes (writesRegistry_increaseBalance ok)
  decreaseBalance ok := .of_writes (writesRegistry_decreaseBalance ok)
  initiateValidatorExit ok := .of_writes (writesRegistry_initiateValidatorExit ok)
  addValidatorToRegistry added _ := .of_writes (writesRegistry_addValidatorToRegistry added)
  eth1DataVotes _ _ := rfl
  inactivityScores _ _ := rfl
  slashings _ _ := rfl
  randaoMixes _ _ := rfl
  historicalRoots _ _ := rfl
  historicalSummaries _ _ := rfl
  participationRecords _ := rfl
  pendingDeposits _ _ _ := rfl
  pendingConsolidations _ _ := rfl
  syncCommittees _ _ _ := rfl
  proposerLookahead _ _ := rfl
  ptcWindow _ _ := rfl
  aggregationWindow _ _ := rfl

private theorem same_parentPayload {s t : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (ok : processParentExecutionPayload config checks s gloas body = .ok t) : Same s t := by
  rcases processParentExecutionPayload_ok ok with ⟨-, -, rfl⟩ |
    ⟨-, settled, _, _, _, _, exited, validatorRegistrations, builderRegistrations, _, _, settledOk,
      depositsOk, withdrawalsOk, consolidationsOk, buildersOk, exitsOk, -, requestedOk, -, rfl⟩
  · exact .refl _
  · have first : Same s settled := by
      rw [settleParentPayment_eq settledOk]
      rfl
    have fold {α ε : Type} {step : BeaconState preset fork → α → Except ε _} {items : List α}
        {u v : BeaconState preset fork} (kept : ∀ a x b, step a x = .ok b → Same a b)
        (ok : items.foldlM step u = .ok v) : Same u v :=
      foldlM_ok_rel Same .refl .trans kept ok
    have kept := first.trans <|
      (fold (fun _ _ _ ok => .of_writes (writesRegistry_processDepositRequest ok))
        depositsOk).trans <|
      (fold (fun _ _ _ ok => .of_writes (writesRegistry_processWithdrawalRequest ok))
        withdrawalsOk).trans <|
      (fold (fun _ _ _ ok => .of_writes (writesRegistry_processConsolidationRequest ok))
        consolidationsOk).trans <|
      (fold (fun _ _ _ ok => by
        obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders ok
        exact rfl) buildersOk).trans <|
      (fold (fun _ _ _ ok => by
        obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders ok
        exact rfl) exitsOk).trans <|
      (show Same exited { exited with
        validatorPqRegistrations := validatorRegistrations
        builderPqRegistrations := builderRegistrations } from rfl).trans <|
      processParentVoluntaryExits_rel Same .refl .trans
        (fun ok => .of_writes (writesRegistry_processVoluntaryExitRequest ok)) requestedOk
    exact kept

private theorem same_attestation {s t : BeaconState preset fork} {parentSlot : Slot}
    {attestation : Attestation preset fork}
    (computed : processAttestation config checks s parentSlot attestation = .ok t) :
    Same s t := by
  by_cases altair : Fork.altair ≤ fork
  · rw [processAttestation_of_altair altair] at computed
    obtain ⟨run, rfl⟩ := processAttestationAltair_steps computed
    have last : Same run.raised run.result := by
      rw [run.result_writes]
      rfl
    refine Same.trans ?_ ((Same.of_writes (writesRegistry_increaseBalance run.raisedOk)).trans last)
    rw [setEpochParticipation_eq]
    rfl
  obtain ⟨_, _, _, _, _, recorded, _⟩ :=
    processAttestation_records (Nat.lt_of_not_le altair) computed
  have kept := recordPendingAttestation_ok recorded
  split at kept <;>
  · obtain ⟨_, rest⟩ := kept
    rw [← rest]
    rfl

private theorem same_operations {s t : BeaconState preset fork}
    {body : BeaconBlockBody preset fork} {parentSlot : Slot}
    (computed : processOperations config checks s body parentSlot = .ok t) : Same s t := by
  obtain ⟨m, one, two⟩ := processOperations_parts_of Same Same .refl .trans
    (fun ok => .of_writes
      (writesRegistry_slashValidator (slashValidator_of_processProposerSlashing ok)))
    (fun {s _ _} ok => by
      have folded := foldlM_slashIfSlashable_of_processAttesterSlashing ok
      refine foldlM_ok_invariant (fun step => Same s step.1)
        (fun step _ next before ok => ?_) (show Same s (s, false).1 from .refl s) folded
      obtain ⟨state, slashedAny⟩ := step
      obtain ⟨run, rfl⟩ := slashIfSlashable_steps ok
      exact before.trans (run.result_of slashedAny (.refl _) fun _ _ slashed =>
        .of_writes (writesRegistry_slashValidator slashed)))
    same_attestation .refl .trans
    (fun ok => .of_writes (writesRegistry_processDeposit ok))
    (fun ok => .of_writes
      (writesRegistry_initiateValidatorExit (processVoluntaryExit_initiates ok)))
    (fun ok => by
      obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok ok
      have set := run.nextOk
      exact .of_writes (writesRegistry_setValidator set))
    (fun ok => .of_writes (writesRegistry_processExecutionRequests ok)) computed
  exact one.trans two

private theorem same_stage {stage : EpochStage} {s t : BeaconState preset fork}
    (edge : EpochStage.Edge config checks stage s t) : Same s t := by
  cases stage <;> simp only [EpochStage.Edge] at edge
  case justification =>
    obtain rfl | ⟨_, _, _, weighed⟩ := processJustificationAndFinalization_ok edge
    · exact rfl
    · have rest := weighJustificationAndFinalization_frame weighed
      rw [← rest]
      exact rfl
  case inactivity =>
    split at edge
    · rw [processInactivityUpdates_frame edge]
      exact rfl
    · exact edge ▸ rfl
  case eth1Reset =>
    split at edge
    · rw [processEth1DataReset_frame edge]
      exact rfl
    · exact edge ▸ rfl
  case payments =>
    split at edge
    · rw [processBuilderPendingPayments_eq edge]
      exact rfl
    · exact edge ▸ rfl
  case slashingsReset =>
    obtain ⟨_, _, _, _, rfl⟩ := processSlashingsReset_eq edge
    exact rfl
  case randaoReset =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := processRandaoMixesReset_eq edge
    exact rfl
  case history =>
    split at edge
    · unfold processHistoricalSummariesUpdate at edge
      simp only [bind_ok_iff] at edge
      obtain ⟨_, _, edge⟩ := edge
      split at edge
      · cases edge
      split at edge
      · simp only [bind_ok_iff] at edge
        obtain ⟨_, _, _, _, edge⟩ := edge
        split at edge
        · simp only [pure, Except.pure, Except.ok.injEq] at edge
          exact edge ▸ rfl
        · cases edge
      · cases edge; rfl
    · unfold processHistoricalRootsUpdate at edge
      simp only [bind_ok_iff, liftAccessor_ok] at edge
      obtain ⟨_, _, edge⟩ := edge
      split at edge
      · cases edge
      split at edge
      · simp only [bind_ok_iff, liftSsz_ok, pure, Except.pure, Except.ok.injEq] at edge
        obtain ⟨_, _, _, _, rfl⟩ := edge
        exact rfl
      · cases edge; exact rfl
  case participation =>
    split at edge
    · subst edge
      exact rfl
    · rename_i early
      obtain ⟨u, computed, _, _, restored⟩ :=
        processParticipationRecordUpdates_eq (state := s) (Nat.lt_of_not_le early)
      obtain rfl := Except.ok.inj (computed.symm.trans edge)
      exact congrArg (·.nextWithdrawalIndex) restored
  case syncCommittees =>
    split at edge
    · unfold processSyncCommitteeUpdates at edge
      simp only [bind_ok_iff] at edge
      obtain ⟨_, _, edge⟩ := edge
      split at edge
      · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at edge
        obtain ⟨_, _, rfl⟩ := edge
        rfl
      · cases edge; rfl
    · exact edge ▸ rfl
  case proposerLookahead =>
    split at edge
    · simp only [processProposerLookahead, bind_ok_iff, pure, Except.pure,
        Except.ok.injEq] at edge
      obtain ⟨_, _, _, _, rfl⟩ := edge
      exact rfl
    · exact edge ▸ rfl
  case ptcWindow =>
    split at edge
    · simp only [processPtcWindow, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at edge
      obtain ⟨_, _, _, _, rfl⟩ := edge
      exact rfl
    · exact edge ▸ rfl
  case aggregationWindow =>
    split at edge
    · simp only [processAggregationCommitteeWindow, bind_ok_iff, pure, Except.pure,
        Except.ok.injEq] at edge
      obtain ⟨_, _, rfl⟩ := edge
      exact rfl
    · exact edge ▸ rfl
  case rewards => exact sameLaws.processRewardsAndPenalties edge
  case registry => exact sameLaws.processRegistryUpdates edge
  case slashings => exact sameLaws.processSlashings edge
  case effectiveBalances => exact sameLaws.processEffectiveBalanceUpdates edge
  case pendingDeposits =>
    split at edge
    · exact sameLaws.processPendingDeposits edge
    · exact edge ▸ rfl
  case pendingConsolidations =>
    split at edge
    · exact sameLaws.processPendingConsolidations edge
    · exact edge ▸ rfl

/-! ## Where a withdrawal goes -/

/-- Some withdrawals to a validator go to the address in its credentials. -/
private def Home (i : ValidatorIndex) (s : BeaconState preset fork)
    (paid : Array Withdrawal) : Prop :=
  ∀ w ∈ paid.toList, w.validatorIndex = i → ∃ v, s.validators.data[i.toNat]? = some v ∧
    w.address = credentialAddress v.withdrawalCredentials

private theorem Home.append {i : ValidatorIndex} {s : BeaconState preset fork}
    {paid more : Array Withdrawal} (one : Home i s paid) (two : Home i s more) :
    Home i s (paid ++ more) := by
  intro w member named
  rw [Array.toList_append, List.mem_append] at member
  exact member.elim (fun m => one w m named) fun m => two w m named

private theorem Home.empty {i : ValidatorIndex} {s : BeaconState preset fork} : Home i s #[] :=
  fun _ member => absurd member (by simp)

private theorem Home.push {i index : ValidatorIndex} {s : BeaconState preset fork}
    {paid appended : Array Withdrawal} {next following : WithdrawalIndex} {v : Validator}
    {amount : Gwei} (found : getValidator s index = .ok v) (home : Home i s paid)
    (ok : appendWithdrawal paid next index (credentialAddress v.withdrawalCredentials) amount =
      .ok (appended, following)) : Home i s appended := by
  simp only [appendWithdrawal, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
    Prod.mk.injEq] at ok
  obtain ⟨_, _, rfl, rfl⟩ := ok
  intro w member named
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at member
  rcases member with member | rfl
  · exact home w member named
  · simp only at named
    subst named
    exact ⟨v, getValidator_eq_ok_iff.mp found, rfl⟩

private theorem home_partials_loop {i : ValidatorIndex} {s : BeaconState preset fork}
    {epoch : Epoch} {limit : Nat} {prior : Array Withdrawal} :
    ∀ (queue : List PendingPartialWithdrawal) (paid : Array Withdrawal) (next : WithdrawalIndex)
      (processed : Nat) {result : WithdrawalsPart}, Home i s paid →
      getPendingPartialWithdrawals.loop s prior epoch limit queue paid next processed =
        .ok result → Home i s result.withdrawals
  | [], _, _, _, _, home, ok => by
    simp only [getPendingPartialWithdrawals.loop, pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    exact home
  | pending :: rest, _, _, _, _, home, ok => by
    simp only [getPendingPartialWithdrawals.loop] at ok
    split at ok
    · simp only [pure, Except.pure, Except.ok.injEq] at ok
      subst ok
      exact home
    · simp only [bind_ok_iff, liftAccessor_ok] at ok
      obtain ⟨v, found, _, _, ok⟩ := ok
      split at ok
      · simp only [bind_ok_iff, liftAccessor_ok] at ok
        obtain ⟨⟨appended, following⟩, appendedOk, ok⟩ := ok
        exact home_partials_loop rest _ _ _ (home.push found appendedOk) ok
      · exact home_partials_loop rest _ _ _ home ok

private theorem home_sweep_loop {i : ValidatorIndex} {s : BeaconState preset fork}
    {epoch : Epoch} {count limit : Nat} {prior : Array Withdrawal} :
    ∀ (visits : Nat) (paid : Array Withdrawal) (next : WithdrawalIndex) (index : ValidatorIndex)
      (processed : Nat) {result : WithdrawalsPart}, Home i s paid →
      getValidatorsSweepWithdrawals.loop s prior epoch count limit visits paid next index
        processed = .ok result → Home i s result.withdrawals
  | 0, _, _, _, _, _, home, ok => by
    simp only [getValidatorsSweepWithdrawals.loop, pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    exact home
  | visits + 1, _, _, _, _, _, home, ok => by
    simp only [getValidatorsSweepWithdrawals.loop] at ok
    split at ok
    · simp only [pure, Except.pure, Except.ok.injEq] at ok
      subst ok
      exact home
    · simp only [bind_ok_iff, liftAccessor_ok] at ok
      obtain ⟨v, found, _, _, ok⟩ := ok
      split at ok
      · simp only [bind_ok_iff, liftAccessor_ok] at ok
        obtain ⟨⟨appended, following⟩, appendedOk, _, _, ok⟩ := ok
        exact home_sweep_loop visits _ _ _ _ (home.push found appendedOk) ok
      · split at ok
        · simp only [bind_ok_iff, liftAccessor_ok] at ok
          obtain ⟨⟨appended, following⟩, appendedOk, _, _, ok⟩ := ok
          exact home_sweep_loop visits _ _ _ _ (home.push found appendedOk) ok
        · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, exists_eq_left'] at ok
          obtain ⟨_, _, ok⟩ := ok
          exact home_sweep_loop visits _ _ _ _ home ok

private theorem builders_sweep_loop {i : ValidatorIndex} (validator : isBuilderIndex i = false)
    {s : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {epoch : Epoch} {count : Nat} {limit : UInt64} {prior : Array Withdrawal} :
    ∀ (visits : Nat) (paid : Array Withdrawal) (next : WithdrawalIndex) (index : BuilderIndex)
      (processed : Nat) {result : WithdrawalsPart}, (∀ w ∈ paid.toList, w.validatorIndex ≠ i) →
      getBuildersSweepWithdrawals.loop s gloas prior epoch count limit visits paid next index
        processed = .ok result → ∀ w ∈ result.withdrawals.toList, w.validatorIndex ≠ i
  | 0, _, _, _, _, _, apart, ok => by
    simp only [getBuildersSweepWithdrawals.loop, pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    exact apart
  | visits + 1, _, _, _, _, _, apart, ok => by
    simp only [getBuildersSweepWithdrawals.loop] at ok
    split at ok
    · simp only [pure, Except.pure, Except.ok.injEq] at ok
      subst ok
      exact apart
    · simp only [bind_ok_iff, liftAccessor_ok] at ok
      obtain ⟨_, _, _, _, ok⟩ := ok
      split at ok
      · simp only [bind_ok_iff, liftAccessor_ok] at ok
        obtain ⟨⟨appended, following⟩, appendedOk, _, _, ok⟩ := ok
        refine builders_sweep_loop validator visits _ _ _ _ (fun w member => ?_) ok
        simp only [appendWithdrawal, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
          Prod.mk.injEq] at appendedOk
        obtain ⟨_, _, rfl, rfl⟩ := appendedOk
        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at member
        rcases member with member | rfl
        · exact apart w member
        · rintro rfl
          rw [isBuilderIndex_convertBuilderIndexToValidatorIndex] at validator
          cases validator
      · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, exists_eq_left'] at ok
        obtain ⟨_, _, ok⟩ := ok
        exact builders_sweep_loop validator visits _ _ _ _ apart ok

/-- The withdrawals that a state expects for a validator go to the address in its credentials. -/
private theorem home_expected {i : ValidatorIndex} (validator : isBuilderIndex i = false)
    {s : BeaconState preset fork} {capella : .shapella ≤ fork} {expected : ExpectedWithdrawals}
    (computed : getExpectedWithdrawals s capella = .ok expected) :
    Home i s expected.withdrawals := by
  unfold getExpectedWithdrawals at computed
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨⟨builders, index1, _⟩, buildersOk, ⟨partials, index2, _⟩, partialsOk,
    ⟨buildersSweep, index3, _⟩, buildersSweepOk, ⟨sweep, index4, _⟩, sweepOk,
    _, _, _, _, _, _, _, _, rfl⟩ := computed
  have one : Home i s builders := by
    split at buildersOk
    · intro w member named
      obtain ⟨_, _, builder, -⟩ := getBuilderWithdrawals_pays buildersOk w member
      rw [named] at builder
      rw [builder, isBuilderIndex_convertBuilderIndexToValidatorIndex] at validator
      cases validator
    · simp only [Except.ok.injEq] at buildersOk
      obtain ⟨rfl, rfl, rfl⟩ := buildersOk
      exact Home.empty
  have two : Home i s partials := by
    split at partialsOk
    · unfold getPendingPartialWithdrawals at partialsOk
      simp only [bind_ok_iff, ensure_ok_iff] at partialsOk
      obtain ⟨_, _, _, _, loopOk⟩ := partialsOk
      exact home_partials_loop _ _ _ _ Home.empty loopOk
    · simp only [Except.ok.injEq] at partialsOk
      obtain ⟨rfl, rfl, rfl⟩ := partialsOk
      exact Home.empty
  have three : Home i s buildersSweep := by
    split at buildersSweepOk
    · unfold getBuildersSweepWithdrawals at buildersSweepOk
      simp only [bind_ok_iff, ensure_ok_iff] at buildersSweepOk
      obtain ⟨_, _, _, _, loopOk⟩ := buildersSweepOk
      exact fun w member named => absurd named (builders_sweep_loop validator _ _ _ _ _
        (fun _ absent => absurd absent (by simp)) loopOk w member)
    · simp only [Except.ok.injEq] at buildersSweepOk
      obtain ⟨rfl, rfl, rfl⟩ := buildersSweepOk
      exact Home.empty
  have four : Home i s sweep := by
    unfold getValidatorsSweepWithdrawals at sweepOk
    simp only [bind_ok_iff, ensure_ok_iff] at sweepOk
    obtain ⟨_, _, loopOk⟩ := sweepOk
    exact home_sweep_loop _ _ _ _ _ Home.empty loopOk
  exact ((one.append two).append three).append four

/-! ## What a stretch of the chain owes a validator -/

/-- The index of the next withdrawal, or zero before Capella. -/
private def nextOf (x : ForkedBeaconState preset) : Nat :=
  if capella : .shapella ≤ x.fork then (x.state.nextWithdrawalIndex capella).toNat else 0

/-- The balance of a validator falls by no more than the withdrawals `paid`, each counted once. -/
private structure Owed (i : ValidatorIndex) (x y : ForkedBeaconState preset)
    (paid : List Withdrawal) :
    Prop where
  grows : nextOf x ≤ nextOf y
  once : paid.Pairwise fun a b => a.index < b.index
  between : ∀ w ∈ paid, nextOf x ≤ w.index.toNat ∧ w.index.toNat < nextOf y
  held : BalancesMatch x.state → BalancesMatch y.state ∧
    ∀ v, x.state.validators.data[i.toNat]? = some v →
      ∃ w, y.state.validators.data[i.toNat]? = some w ∧ w.pubkey = v.pubkey ∧
        (v.slashed = true → w.slashed = true) ∧
        (hasCompoundingWithdrawalCredential v = true →
          hasCompoundingWithdrawalCredential w = true) ∧
        (w.slashed = false →
          (hasCompoundingWithdrawalCredential w = true →
            hasCompoundingWithdrawalCredential v = true) →
          actualBalanceAt x i.toNat ≤
            actualBalanceAt y i.toNat + (paid.map (·.amount.toNat)).sum)

private theorem Owed.refl (i : ValidatorIndex) (x : ForkedBeaconState preset) : Owed i x x [] :=
  ⟨Nat.le_refl _, .nil, by simp, fun m => ⟨m, fun v found =>
    ⟨v, found, rfl, id, id, fun _ _ => by simp⟩⟩⟩

private theorem Owed.trans {i : ValidatorIndex} {x y z : ForkedBeaconState preset}
    {p q : List Withdrawal} (one : Owed i x y p) (two : Owed i y z q) :
    Owed i x z (p ++ q) := by
  refine ⟨Nat.le_trans one.grows two.grows, List.pairwise_append.mpr ⟨one.once, two.once,
    fun a inP b inQ => UInt64.lt_iff_toNat_lt.mpr
      (Nat.lt_of_lt_of_le (one.between a inP).2 (two.between b inQ).1)⟩, fun w member => ?_,
    fun matched => ?_⟩
  · rcases List.mem_append.mp member with inP | inQ
    · exact ⟨(one.between w inP).1, Nat.lt_of_lt_of_le (one.between w inP).2 two.grows⟩
    · exact ⟨Nat.le_trans one.grows (two.between w inQ).1, (two.between w inQ).2⟩
  · obtain ⟨matchedM, first⟩ := one.held matched
    obtain ⟨matchedT, second⟩ := two.held matchedM
    refine ⟨matchedT, fun v found => ?_⟩
    obtain ⟨m, atM, keyM, slashedM, compM, balM⟩ := first v found
    obtain ⟨w, atW, keyW, slashedW, compW, balW⟩ := second m atM
    refine ⟨w, atW, keyW.trans keyM, slashedW ∘ slashedM, compW ∘ compM, fun clean same => ?_⟩
    have a := balM (by
      cases flag : m.slashed with
      | false => rfl
      | true => rw [slashedW flag] at clean; cases clean) fun c => same (compW c)
    have b := balW clean fun c => compM (same c)
    rw [List.map_append, List.sum_append]
    omega

private theorem key_kept {s t : BeaconState preset fork}
    (keys : validatorKeys s <+: validatorKeys t)
    {i : Nat} {v w : Validator} (atV : s.validators.data[i]? = some v)
    (atW : t.validators.data[i]? = some w) : w.pubkey = v.pubkey := by
  have one : (validatorKeys s)[i]? = some v.pubkey := by simp [validatorKeys, atV]
  have two : (validatorKeys t)[i]? = some w.pubkey := by simp [validatorKeys, atW]
  obtain ⟨more, same⟩ := keys
  have inside := (List.getElem?_eq_some_iff.mp one).1
  rw [← same, List.getElem?_append_left inside, one] at two
  exact (Option.some.inj two).symm

private theorem Owed.of_safe {i : ValidatorIndex} {s t : BeaconState preset fork}
    (keys : validatorKeys s <+: validatorKeys t) (safe : Safe i s t) (same : Same s t) :
    Owed i ⟨fork, s⟩ ⟨fork, t⟩ [] := by
  refine ⟨Nat.le_of_eq ?_, .nil, by simp, fun matched => ?_⟩
  · simp only [nextOf]
    rw [same]
  · obtain ⟨matchedT, held⟩ := safe matched
    refine ⟨matchedT, fun v found => ?_⟩
    obtain ⟨w, atW, slashed, comp, bal⟩ := held v found
    exact ⟨w, atW, key_kept keys found atW, slashed, comp, fun a b => by simpa using bal a b⟩

/-! ## The sync aggregate -/

private theorem same_syncAggregate {s t : BeaconState preset fork}
    {altair : .altair ≤ fork ∧ fork < .pq}
    {aggregate : SyncAggregate preset}
    (computed : processSyncAggregate config checks s altair aggregate = .ok t) : Same s t :=
  sameLaws.processSyncAggregate computed

/-- The index found for a key holds that key. -/
private theorem pubkey_of_index {s : BeaconState preset fork}
    {key : Cryptography.Bls.BLSPubkey} {i : ValidatorIndex}
    {v : Validator} (found : validatorIndexOfPubkey s key = .ok i)
    (atV : s.validators.data[i.toNat]? = some v) : v.pubkey = key := by
  unfold validatorIndexOfPubkey at found
  cases position : s.validators.data.findIdx? (·.pubkey == key) with
  | none => rw [position] at found; cases found
  | some p =>
    rw [position] at found
    simp only [liftAccessor_ok, liftArith, mapError_ok_iff, Uint64.ofNatChecked_ok_iff] at found
    obtain ⟨inside, holds, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp position
    have same : p = i.toNat := found.2.symm
    subst same
    rw [Array.getElem?_eq_getElem inside] at atV
    rw [← Option.some.inj atV]
    simpa using holds

/-- A sync aggregate lowers no balance of a validator whose seats all signed. -/
private theorem safe_syncAggregate {i : ValidatorIndex} {s t : BeaconState preset fork}
    {altair : .altair ≤ fork ∧ fork < .pq} {aggregate : SyncAggregate preset}
    (computed : processSyncAggregate config checks s altair aggregate = .ok t)
    (signed : ∀ v, s.validators.data[i.toNat]? = some v → ∀ j : Nat,
      (s.currentSyncCommittee altair).value.pubkeys.toArray[j]? = some v.pubkey →
        aggregate.syncCommitteeBits.bits.toArray[j]? = some true) : Safe i s t := by
  intro matched
  have validators := (processSyncAggregate_kept computed).1
  refine ⟨(frame_processSyncAggregate computed).balancesMatch matched, fun v found => ?_⟩
  refine ⟨v, by rw [validators]; exact found, id, id, fun _ _ => ?_⟩
  obtain ⟨reward, proposerReward, members, chosen, -, -, membersOk, -, balances⟩ :=
    processSyncAggregate_balance computed
  have inside : i.toNat < s.balances.data.size := by
    have := (Array.getElem?_eq_some_iff.mp found).1
    unfold BalancesMatch at matched
    omega
  have atB := Array.getElem?_eq_getElem inside
  obtain ⟨final, atF, value⟩ := balances _ _ atB
  simp only [actualBalanceAt, atB, atF, Option.map_some, Option.getD_some]
  rw [value]
  refine (syncRewards_bounds _ _).2 fun member listed unset named => ?_
  obtain ⟨j, inZip, atJ⟩ := List.getElem_of_mem listed
  have zipped := List.getElem?_eq_getElem inZip
  rw [atJ, Array.getElem?_toList, Array.getElem?_zip_eq_some] at zipped
  obtain ⟨atMember, atBit⟩ := zipped
  rw [Array.mapM_eq_mapM_toList] at membersOk
  obtain ⟨indices, listOk, rfl⟩ := map_ok_iff.mp membersOk
  obtain ⟨inside', atMember⟩ := Array.getElem?_eq_some_iff.mp atMember
  simp only [List.size_toArray] at inside'
  have length := mapM_ok_length listOk
  have foundKey := mapM_ok_getElem listOk j (by omega)
  simp only [List.getElem_toArray] at atMember
  rw [atMember] at foundKey
  have atKey := Array.getElem?_eq_getElem (xs := (s.currentSyncCommittee
    altair).value.pubkeys.toArray) (i := j) (by simp at length ⊢; omega)
  simp only [Array.getElem_toList] at foundKey
  have same : member.1 = i := UInt64.toNat_inj.mp named
  rw [same] at foundKey
  have := signed v found j (by rw [atKey, pubkey_of_index foundKey found])
  rw [atBit, unset] at this
  cases this

/-! ## The withdrawals of a block -/

private theorem same_builderSweep {s t : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {count : UInt64} (ok : updateNextWithdrawalBuilderIndex s gloas count = .ok t) :
    Same s t := by
  unfold updateNextWithdrawalBuilderIndex at ok
  by_cases empty : (s.builders gloas).data.size = 0
  · simp only [empty, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at ok
    exact ok ▸ rfl
  · simp only [empty, ↓reduceIte, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨_, _, rfl⟩ := ok
    exact rfl

/-- The expected withdrawals move the index of the next withdrawal past the last of them. -/
private theorem next_applied {s t : BeaconState preset fork} {capella : .shapella ≤ fork}
    {expected : ExpectedWithdrawals} (found : getExpectedWithdrawals s capella = .ok expected)
    (computed : applyExpectedWithdrawals s capella expected = .ok t) :
    (t.nextWithdrawalIndex capella).toNat =
      (s.nextWithdrawalIndex capella).toNat + expected.withdrawals.size := by
  unfold applyExpectedWithdrawals at computed
  simp only [bind_ok_iff] at computed
  obtain ⟨applied, appliedOk, indexed, indexedOk, recorded, recordedOk, finished, sweptOk,
    last⟩ := computed
  have one : Same s applied := by
    unfold applyWithdrawals at appliedOk
    rw [← Array.foldlM_toList] at appliedOk
    refine foldlM_ok_rel Same .refl .trans (fun a w b ok => ?_) appliedOk
    obtain ⟨run, ⟨_, _, rfl⟩ | ⟨_, lowered⟩⟩ := applyWithdrawal_cases ok
    · exact rfl
    · exact sameLaws.decreaseBalance lowered
  have queued : Same indexed recorded := by
    rcases recordExpectedWithdrawals_ok recordedOk with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact rfl
  have partials : ∀ kept : BeaconState preset fork,
      Same kept (if electra : .pectra ≤ fork then
        updatePendingPartialWithdrawals kept electra expected.processedPartialWithdrawalsCount
      else kept) := by
    intro kept
    split <;> exact rfl
  have swept : ∀ kept : BeaconState preset fork,
      (if gloas : .glamsterdam ≤ fork then
        updateNextWithdrawalBuilderIndex kept gloas expected.processedBuildersSweepCount
      else pure kept) = .ok finished → Same kept finished := by
    intro kept ok
    split at ok
    · exact same_builderSweep ok
    · simp only [pure, Except.pure, Except.ok.injEq] at ok
      exact ok ▸ .refl _
  have rest : Same indexed t := queued.trans ((partials _).trans ((swept _ sweptOk).trans
    (EpochFrameLaws.updateNextWithdrawalValidatorIndex_of (fun _ _ _ => rfl) last)))
  rw [rest, ← one]
  have run := (getExpectedWithdrawals_run found).2
  unfold updateNextWithdrawalIndex at indexedOk
  cases final : expected.withdrawals.back? with
  | none =>
    rw [final] at indexedOk
    simp only [pure, Except.pure, Except.ok.injEq] at indexedOk
    subst indexedOk
    simp [Array.back?_eq_none_iff.mp final]
  | some w =>
    rw [final] at indexedOk
    simp only [bind_ok_iff, liftArith, mapError_ok_iff, Uint64.addChecked_ok_iff, pure,
      Except.pure, Except.ok.injEq] at indexedOk
    obtain ⟨next, ⟨_, value⟩, rfl⟩ := indexedOk
    rw [Array.back?_eq_getElem?] at final
    obtain ⟨inside, atLast⟩ := Array.getElem?_eq_some_iff.mp final
    have index := run _ inside
    rw [atLast] at index
    rw [one]
    simp only
    have : (1 : UInt64).toNat = 1 := rfl
    omega

private theorem validators_withdrawals {s t : BeaconState preset fork} {capella : .shapella ≤ fork}
    {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (computed : processWithdrawals s capella payload = .ok t) : t.validators = s.validators :=
  processWithdrawals_of (fun a b => b.validators = a.validators) rfl
    (fun _ ok => applyExpectedWithdrawals_of_updates
      (fun a b => b.validators = a.validators) (fun _ => rfl) (fun one two => two.trans one)
      (fun ok => by
        obtain ⟨run, ⟨_, _, rfl⟩ | ⟨_, lowered⟩⟩ := applyWithdrawal_cases ok
        · rfl
        · exact decreaseBalance_validators lowered)
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ _ => rfl) ok) computed

/-- The withdrawals that a state expects for one validator. -/
private abbrev toOne (expected : ExpectedWithdrawals) (i : ValidatorIndex) : List Withdrawal :=
  expected.withdrawals.toList.filter fun w => w.validatorIndex = i

/-- The withdrawal step takes from a validator only withdrawals to its own address. -/
private theorem owed_withdrawals {i : ValidatorIndex} (named : isBuilderIndex i = false)
    -- Preconditions and conclusion for this step.
    {s t : BeaconState preset fork} {capella : .shapella ≤ fork}
    {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    -- Hypothesis for this step.
    (computed : processWithdrawals s capella payload = .ok t) :
    -- Conclusion for this step.
    ∃ paid, Owed i ⟨fork, s⟩ ⟨fork, t⟩ paid ∧ ∀ w ∈ paid, w.validatorIndex = i ∧
      -- Conclusion for this step.
      (∀ gloas : .glamsterdam ≤ fork, isParentBlockFull s gloas = true) ∧
      -- Conclusion for this step.
      ∃ expected v, getExpectedWithdrawals s capella = .ok expected ∧
        -- Conclusion for this step.
        w ∈ expected.withdrawals.toList ∧ s.validators.data[i.toNat]? = some v ∧
        -- Conclusion for this step.
        w.address = credentialAddress v.withdrawalCredentials := by
  by_cases empty : ∃ gloas : .glamsterdam ≤ fork, isParentBlockFull s gloas = false
  · obtain ⟨gloas, flag⟩ := empty
    rw [processWithdrawals_of_parentEmpty payload gloas flag] at computed
    obtain rfl := Except.ok.inj computed
    exact ⟨[], .refl _ _, by simp⟩
  have full : ∀ gloas : .glamsterdam ≤ fork, isParentBlockFull s gloas = true :=
    fun gloas => Bool.not_eq_false _ |>.mp fun flag => empty ⟨gloas, flag⟩
  obtain ⟨expected, expectedOk, appliedOk⟩ : ∃ expected,
      getExpectedWithdrawals s capella = .ok expected ∧
        applyExpectedWithdrawals s capella expected = .ok t := by
    by_cases gloas : .glamsterdam ≤ fork
    · obtain ⟨e, a, b, -⟩ := processWithdrawals_recorded gloas (full gloas) computed
      exact ⟨e, a, b⟩
    · obtain ⟨e, a, -, b⟩ := processWithdrawals_expected (Nat.lt_of_not_le gloas) computed
      exact ⟨e, a, b⟩
  have run := (getExpectedWithdrawals_run expectedOk).2
  have next := next_applied expectedOk appliedOk
  have validators := validators_withdrawals computed
  have nextS : nextOf (⟨fork, s⟩ : ForkedBeaconState preset) =
      (s.nextWithdrawalIndex capella).toNat := by simp only [nextOf, capella, ↓reduceDIte]
  have nextT : nextOf (⟨fork, t⟩ : ForkedBeaconState preset) =
      (t.nextWithdrawalIndex capella).toNat := by simp only [nextOf, capella, ↓reduceDIte]
  refine ⟨toOne expected i, ⟨by omega, ?_, fun w member => ?_, fun matched => ?_⟩,
    fun w member => ?_⟩
  · refine List.Pairwise.filter _ (List.pairwise_iff_getElem.mpr fun a b ha hb lt => ?_)
    simp only [Array.length_toList] at ha hb
    rw [UInt64.lt_iff_toNat_lt, Array.getElem_toList, Array.getElem_toList, run a ha, run b hb]
    omega
  · obtain ⟨j, inside, atJ⟩ := List.getElem_of_mem (List.mem_filter.mp member).1
    simp only [Array.length_toList] at inside
    rw [Array.getElem_toList] at atJ
    have := run j inside
    rw [atJ] at this
    omega
  · refine ⟨(frame_processWithdrawals computed).balancesMatch matched, fun v found =>
      ⟨v, by dsimp only; rw [validators]; exact found, rfl, id, id, fun _ _ => ?_⟩⟩
    have inside : i.toNat < s.balances.data.size := by
      have := (Array.getElem?_eq_some_iff.mp found).1
      unfold BalancesMatch at matched
      dsimp only at this matched
      omega
    have atB := Array.getElem?_eq_getElem inside
    obtain ⟨-, value⟩ := processWithdrawals_balance_of_notBuilder computed expectedOk full
      (.inr named) atB
    have sum : ((toOne expected i).map (·.amount.toNat)).sum =
      withdrawnFrom expected.withdrawals i := rfl
    simp only [actualBalanceAt, atB, value, Option.map_some, Option.getD_some, sum]
    omega
  · obtain ⟨inList, isI⟩ := List.mem_filter.mp member
    have isI : w.validatorIndex = i := by simpa using isI
    obtain ⟨v, atV, address⟩ := home_expected named expectedOk w inList isI
    exact ⟨isI, full, expected, v, expectedOk, inList, atV, address⟩

/-! ## One slot, with its epoch and its upgrades -/

/-- An epoch owes nothing to a validator that voted in time. -/
private theorem owed_epoch {i : ValidatorIndex} {s t : BeaconState preset fork}
    -- Preconditions and conclusion for this step.
    (altair : .altair ≤ fork) (computed : processEpoch config checks s = .ok t)
    (within : s.RegistryWithinLimit)
    -- Hypothesis for this step.
    (voted : ∀ v, s.validators.data[i.toNat]? = some v →
      isEligibleValidator (getPreviousEpoch s) v = .ok true →
      ∃ flags, (s.previousEpochParticipation altair).data[i.toNat]? = some flags ∧
        hasFlag flags TIMELY_SOURCE_FLAG_INDEX = true ∧
        hasFlag flags TIMELY_TARGET_FLAG_INDEX = true)
    -- Hypothesis for this step.
    (unsourced : ∀ electra : .pectra ≤ fork,
      ∀ consolidation ∈ (s.pendingConsolidations electra).data,
        consolidation.sourceIndex ≠ i) :
    -- Conclusion for this step.
    Owed i ⟨fork, s⟩ ⟨fork, t⟩ [] := by
  have same : Same s t := (processEpoch_trace computed).transport Same .refl .trans
    fun _ _ _ _ ok => same_stage (EpochStage.action_cases.mp ok)
  obtain ⟨justified, justifiedOk, frame⟩ := processEpoch_frame computed
  have kept : justified.validators = s.validators ∧ justified.balances = s.balances := by
    have edge : EpochStage.Edge config checks .justification s justified := justifiedOk
    have := edge.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
    exact ⟨this.1, this.2.1⟩
  refine .of_safe ?_ (fun matched => ⟨?_, fun v found => ?_⟩) same
  · have := frame.pubkeysPrefix
    simpa only [validatorKeys, kept.1] using this
  · refine frame.balancesMatch ?_
    unfold BalancesMatch at matched ⊢
    rw [kept.1, kept.2]
    exact matched
  · obtain ⟨w, atW, credentials⟩ := processEpochAltair_credentials (altair := altair)
      (by rwa [← processEpoch_of_altair altair]) found
    have marks : v.slashed = true → w.slashed = true :=
      frame.slashed _ v w (by rw [kept.1]; exact found) atW
    refine ⟨w, atW, marks, fun comp => ?_, fun clean _ => ?_⟩
    · unfold hasCompoundingWithdrawalCredential at comp ⊢
      rwa [credentials]
    · have unslashed : v.slashed = false := by
        cases flag : v.slashed with
        | false => rfl
        | true => rw [marks flag] at clean; cases clean
      have lowered := epoch_not_lowered altair computed within found unslashed (voted v found)
        fun electra c member named => unsourced electra c member (UInt64.toNat_inj.mp named)
      have inside : i.toNat < s.balances.data.size := by
        have := (Array.getElem?_eq_some_iff.mp found).1
        unfold BalancesMatch at matched
        omega
      have atB := Array.getElem?_eq_getElem inside
      obtain ⟨later, atL, le⟩ := lowered _ atB
      simp only [actualBalanceAt, atB, atL, Option.map_some, Option.getD_some]
      exact UInt64.le_iff_toNat_le.mp le

/-- From Electra and before PQ, the upgrades of a slot keep what a validator owns. -/
private theorem owed_upgrades {i : ValidatorIndex} {s t : ForkedBeaconState preset}
    (ok : processUpgrades config checks s = .ok t) (electra : .pectra ≤ s.fork)
    (early : t.fork < .pq) : Owed i s t [] := by
  have step : ∀ {a b : ForkedBeaconState preset}, nextOf b = nextOf a →
      b.state.validators.data = a.state.validators.data →
      b.state.balances.data = a.state.balances.data → Owed i a b [] := by
    intro a b next validators balances
    refine ⟨Nat.le_of_eq next.symm, .nil, by simp, fun matched => ⟨?_, fun v found =>
      ⟨v, by rw [validators]; exact found, rfl, id, id, fun _ _ => ?_⟩⟩⟩
    · unfold BalancesMatch at matched ⊢
      rw [validators, balances]
      exact matched
    · simp [actualBalanceAt, balances]
  have lt := processUpgrades_fork_le ok
  fun_induction processUpgrades config checks s generalizing t with
  | case1 s due ih =>
    obtain ⟨next, nextOk, rest⟩ := bind_ok_iff.mp ok
    have later := processUpgrades_fork_le rest
    refine Owed.trans (p := []) (q := []) (y := next.val) ?_
      (ih next rest (Nat.le_trans electra (Nat.le_of_lt next.property)) early later)
    have nextEarly : next.val.fork < .pq := Nat.lt_of_le_of_lt later early
    obtain ⟨source, before⟩ := s
    cases source <;>
      simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
        throwThe, MonadExceptOf.throw, reduceCtorEq] at nextOk
    any_goals (exfalso; revert electra; dsimp only; decide)
    · obtain ⟨_, upgraded, rfl⟩ := nextOk
      have spec := upgradeToFulu_spec upgraded
      refine step ?_ spec.1 spec.2.1
      unfold upgradeToFulu at upgraded
      simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at upgraded
      obtain ⟨_, _, rfl⟩ := upgraded
      rfl
    · obtain ⟨_, upgraded, rfl⟩ := nextOk
      have spec := upgradeToGloas_spec upgraded
      refine step ?_ spec.1 spec.2.1
      unfold upgradeToGloas at upgraded
      obtain ⟨root, -, rest⟩ := bind_ok_iff.mp upgraded
      obtain ⟨window, -, onboarded⟩ := bind_ok_iff.mp rest
      obtain ⟨⟨builders, pending, rfl⟩, -⟩ := onboardBuildersFromPendingDeposits_spec onboarded
      rfl
    · obtain ⟨_, upgraded, rfl⟩ := nextOk
      obtain rfl := upgradeToHeze_ok_iff.mp upgraded
      exact step rfl rfl rfl
    · obtain ⟨_, _, rfl⟩ := nextOk
      exact absurd nextEarly (Nat.lt_irrefl _)
  | case2 s notDue =>
    cases ok
    exact .refl _ _

/-! ## One block -/

/-- A block takes from a validator only withdrawals to its own address. -/
private theorem owed_block {i : ValidatorIndex} (named : isBuilderIndex i = false)
    -- Preconditions and conclusion for this step.
    (electra : .pectra ≤ fork) (early : fork < .pq) {engine : ExecutionEngine preset fork}
    {s t : BeaconState preset fork} {block : BeaconBlock preset fork}
    -- Hypothesis for this step.
    (computed : processBlock config checks engine s block = .ok t)
    -- Hypothesis for this step.
    {old : Validator} (atOld : s.validators.data[i.toNat]? = some old)
    -- Hypothesis for this step.
    (signed : ∀ altair : .altair ≤ fork ∧ fork < .pq, ∀ j : Nat,
      (s.currentSyncCommittee altair).value.pubkeys.toArray[j]? = some old.pubkey →
        (block.body.syncAggregate altair).syncCommitteeBits.bits.toArray[j]? = some true) :
    -- Conclusion for this step.
    ∃ paid, Owed i ⟨fork, s⟩ ⟨fork, t⟩ paid ∧ ∀ w ∈ paid, w.validatorIndex = i ∧
      -- Conclusion for this step.
      ∃ (input : StateBeforeOperationsRun config checks engine s block)
        (capella : .shapella ≤ fork) (expected : ExpectedWithdrawals) (v : Validator),
        (∀ gloas : .glamsterdam ≤ fork, isParentBlockFull input.headed gloas = true) ∧
        -- Conclusion for this step.
        getExpectedWithdrawals input.headed capella = .ok expected ∧
        -- Conclusion for this step.
        w ∈ expected.withdrawals.toList ∧
        -- Conclusion for this step.
        input.headed.validators.data[i.toNat]? = some v ∧
        -- Conclusion for this step.
        w.address = credentialAddress v.withdrawalCredentials := by
  have capella : .shapella ≤ fork := Nat.le_trans (by decide) electra
  have altair : .altair ≤ fork ∧ fork < .pq := ⟨Nat.le_trans (by decide) electra, early⟩
  have committee := processBlock_currentSyncCommittee altair computed
  have keys := (frame_processBlock computed).pubkeysPrefix
  obtain ⟨run, rfl⟩ := processBlock_ok computed
  have still : ∀ {a b : BeaconState preset fork}, b.validators = a.validators →
      b.balances = a.balances → b.nextWithdrawalIndex = a.nextWithdrawalIndex →
      Owed i ⟨fork, a⟩ ⟨fork, b⟩ [] := fun validators balances next =>
    .of_safe (by simp only [validatorKeys, validators]; exact List.prefix_rfl)
      (.of_eq validators balances) next
  have one : Owed i ⟨fork, s⟩ ⟨fork, run.input.parented⟩ [] := by
    by_cases gloas : .glamsterdam ≤ fork
    · have ok := run.input.parentedOk gloas
      exact .of_safe (frame_processParentExecutionPayload ok).pubkeysPrefix
        (safe_processParentExecutionPayload ok) (same_parentPayload ok)
    · rw [run.input.parentedBefore (Nat.lt_of_not_le gloas)]
      exact .refl _ _
  have two : Owed i ⟨fork, run.input.parented⟩ ⟨fork, run.input.headed⟩ [] := by
    obtain ⟨_, -, headed⟩ := processBlockHeader_eq run.input.headedOk
    rw [headed]
    exact still rfl rfl rfl
  obtain ⟨execution, executed⟩ := processBlockExecution_ok
    (run.input.executedOk (Nat.le_trans (by decide) electra))
  obtain ⟨paid, three, source⟩ := owed_withdrawals named (execution.withdrawnOk capella)
  have four : Owed i ⟨fork, execution.withdrawn⟩ ⟨fork, run.input.executed⟩ [] := by
    rw [executed]
    exact still rfl rfl rfl
  have five : Owed i ⟨fork, run.input.executed⟩ ⟨fork, run.input.revealed⟩ [] := by
    obtain ⟨_, revealed⟩ := processRandao_eq run.input.revealedOk
    rw [revealed]
    exact still rfl rfl rfl
  have six : Owed i ⟨fork, run.input.revealed⟩ ⟨fork, run.input.voted⟩ [] := by
    by_cases vote : fork < .hegota
    · have rest := (processEth1Data_eq (run.input.votedOk vote)).2.2
      refine still ?_ ?_ ?_
      · exact (congrArg BeaconState.validators rest).trans rfl
      · exact (congrArg BeaconState.balances rest).trans rfl
      · exact (congrArg BeaconState.nextWithdrawalIndex rest).trans rfl
    · rw [run.input.votedSkipped (Nat.le_of_not_lt vote)]
      exact .refl _ _
  have seven : Owed i ⟨fork, run.input.result⟩ ⟨fork, run.operated⟩ [] :=
    .of_safe (frame_processOperations run.operatedOk).pubkeysPrefix
      (safe_processOperations run.operatedOk) (same_operations run.operatedOk)
  have synced := run.syncedOk altair
  have kept := processSyncAggregate_kept synced
  have eight : Owed i ⟨fork, run.operated⟩ ⟨fork, run.synced⟩ [] := by
    refine .of_safe (frame_processSyncAggregate synced).pubkeysPrefix
      (safe_syncAggregate synced fun v found j seat => signed altair j ?_)
      (same_syncAggregate synced)
    have key : v.pubkey = old.pubkey :=
      key_kept keys atOld (by rw [kept.1]; exact found)
    rw [← key, ← seat, ← committee, kept.2]
  refine ⟨paid, ?_, fun w member => ?_⟩
  · simpa using one.trans (two.trans (three.trans (four.trans (five.trans
      (six.trans (seven.trans eight))))))
  · obtain ⟨isI, full, expected, v, a, b, c, d⟩ := source w member
    exact ⟨isI, run.input, capella, expected, v, full, a, b, c, d⟩

/-! ## One slot step -/

/-- A slot, with the epoch and the upgrades at its end, owes nothing to a validator that voted. -/
private theorem owed_slot {i : ValidatorIndex} {s t : ForkedBeaconState preset}
    -- Preconditions and conclusion for this step.
    (ok : advanceSlotAcross config checks s = .ok t) (electra : .pectra ≤ s.fork)
    -- Hypothesis for this step.
    (early : t.fork < .pq) (within : s.state.RegistryWithinLimit)
    -- Hypothesis for this step.
    (duty : (s.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      (∀ (altair : .altair ≤ s.fork) (v : Validator),
        s.state.validators.data[i.toNat]? = some v →
        isEligibleValidator (getPreviousEpoch s.state) v = .ok true →
        ∃ flags, (s.state.previousEpochParticipation altair).data[i.toNat]? = some flags ∧
          hasFlag flags TIMELY_SOURCE_FLAG_INDEX = true ∧
          hasFlag flags TIMELY_TARGET_FLAG_INDEX = true) ∧
      ∀ (electra : .pectra ≤ s.fork),
        ∀ consolidation ∈ (s.state.pendingConsolidations electra).data,
          consolidation.sourceIndex ≠ i) : Owed i s t [] := by
  obtain ⟨next, advanced, upgraded⟩ := bind_ok_iff.mp ok
  have last := owed_upgrades (i := i) upgraded electra early
  obtain ⟨fork, state⟩ := s
  obtain ⟨run, rfl⟩ := advanceSlot_steps advanced
  obtain ⟨writes, cached⟩ := processSlot_ok run.cachedOk
  have still : ∀ {a b : BeaconState preset fork}, b.validators = a.validators →
      b.balances = a.balances → b.nextWithdrawalIndex = a.nextWithdrawalIndex →
      Owed i ⟨fork, a⟩ ⟨fork, b⟩ [] := fun validators balances next =>
    .of_safe (by simp only [validatorKeys, validators]; exact List.prefix_rfl)
      (.of_eq validators balances) next
  have one : Owed i ⟨fork, state⟩ ⟨fork, run.cached⟩ [] := by
    rw [cached]
    exact still rfl rfl rfl
  have two : Owed i ⟨fork, run.cached⟩ ⟨fork, run.epoched⟩ [] := by
    have epoched := run.epochedOk
    by_cases boundary : run.next % preset.SLOTS_PER_EPOCH = 0
    · rw [processEpochIfLastSlot_of_boundary boundary] at epoched
      have ends : (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 := by
        rw [← run.next_toNat, ← UInt64.toNat_mod, boundary]
        rfl
      obtain ⟨voted, unsourced⟩ := duty ends
      have altair : .altair ≤ fork := Nat.le_trans (by decide) electra
      refine owed_epoch altair epoched ?_ ?_ ?_
      · rw [cached]; exact within
      · rw [cached]; exact voted altair
      · rw [cached]; exact unsourced
    · rw [processEpochIfLastSlot_of_inside boundary] at epoched
      rw [← Except.ok.inj epoched]
      exact .refl _ _
  have three : Owed i ⟨fork, run.epoched⟩ ⟨fork, run.result⟩ [] := still rfl rfl rfl
  simpa using one.trans (two.trans (three.trans last))

/-! ## A whole run -/

/-- From Electra before PQ, a validator doing its duty loses balance only to its own withdrawals.

Each withdrawal is distinct, expected by a block of the run, and pays its credential address. -/
theorem Run.actualBalance_le_add_withdrawals_of_duty {x y : ForkedBeaconState preset}
    -- The run from start state to end state.
    (run : Run config checks x y)
    -- The run starts at Electra or later, and ends before PQ.
    (electra : .pectra ≤ x.fork) (early : y.fork < .pq)
    -- The registry has a balance for each validator, and stays within the limit of the preset.
    (matched : BalancesMatch x.state) (within : y.state.RegistryWithinLimit)
    -- The validator `v` is at the index `i` at the start, and is `w` at the end.
    {i : ValidatorIndex} (named : isBuilderIndex i = false) {v w : Validator}
    -- Hypothesis for this step.
    (atStart : x.state.validators.data[i.toNat]? = some v)
    -- Hypothesis for this step.
    (atEnd : y.state.validators.data[i.toNat]? = some w)
    -- It is not slashed, and does not switch to compounding credentials on the way.
    (unslashed : w.slashed = false)
    -- Hypothesis for this step.
    (unswitched : hasCompoundingWithdrawalCredential w = true →
      hasCompoundingWithdrawalCredential v = true)
    -- At the last slot of each epoch of the run:
    (duty : ∀ {a b : ForkedBeaconState preset} (ok : advanceSlotAcross config checks a = .ok b),
      run.Contains (.slot ok) →
      (a.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      -- If it had to vote in the previous epoch, its vote for the source and target was in time.
      (∀ (altair : .altair ≤ a.fork) (u : Validator),
        a.state.validators.data[i.toNat]? = some u →
        isEligibleValidator (getPreviousEpoch a.state) u = .ok true →
        ∃ flags, (a.state.previousEpochParticipation altair).data[i.toNat]? = some flags ∧
          hasFlag flags TIMELY_SOURCE_FLAG_INDEX = true ∧
          hasFlag flags TIMELY_TARGET_FLAG_INDEX = true) ∧
      -- And no pending consolidation moves its balance to another validator.
      ∀ (later : .pectra ≤ a.fork),
        ∀ consolidation ∈ (a.state.pendingConsolidations later).data,
          consolidation.sourceIndex ≠ i)
    -- In each block of the run, each sync committee seat that holds its key signed.
    (signed : ∀ {fork : Base.Fork} {before after : BeaconState preset fork}
      (engine : ExecutionEngine preset fork) (block : SignedBeaconBlock preset fork)
      (due : upgradeDue config ⟨fork, before⟩ = false)
      (ok : applySignedBlock config checks engine before block true = .ok after),
      run.Contains (.block engine block due ok) →
      ∀ (altair : .altair ≤ fork ∧ fork < .pq) (seat : Nat),
        (before.currentSyncCommittee altair).value.pubkeys.toArray[seat]? = some v.pubkey →
        (block.message.body.syncAggregate altair).syncCommitteeBits.bits.toArray[seat]? =
          some true) :
    -- There is a list of withdrawals.
    ∃ paid : List Withdrawal,
      -- The balance falls by no more than their sum.
      actualBalanceAt x i.toNat ≤
        actualBalanceAt y i.toNat + (paid.map (·.amount.toNat)).sum ∧
      -- Their indices rise, so none is listed twice.
      paid.Pairwise (fun a b => a.index < b.index) ∧
      ∀ withdrawal ∈ paid,
        -- Each names this validator.
        withdrawal.validatorIndex = i ∧
        -- And some block of the run pays it.
        ∃ (fork : Base.Fork) (before after : BeaconState preset fork)
          (engine : ExecutionEngine preset fork) (block : SignedBeaconBlock preset fork)
          (due : upgradeDue config ⟨fork, before⟩ = false)
          (ok : applySignedBlock config checks engine before block true = .ok after)
          (input : StateBeforeOperationsRun config checks engine before block.message)
          (capella : .shapella ≤ fork) (expected : ExpectedWithdrawals) (u : Validator),
          run.Contains (.block engine block due ok) ∧
          -- From Gloas the withdrawal step runs, as the parent block has its payload.
          (∀ gloas : .glamsterdam ≤ fork, isParentBlockFull input.headed gloas = true) ∧
          -- The state at that step expects the withdrawal.
          getExpectedWithdrawals input.headed capella = .ok expected ∧
          withdrawal ∈ expected.withdrawals.toList ∧
          -- It goes to the address in the credentials that the validator has at that step.
          input.headed.validators.data[i.toNat]? = some u ∧
          withdrawal.address = credentialAddress u.withdrawalCredentials := by
  suffices whole : ∃ paid : List Withdrawal, Owed i x y paid ∧ ∀ withdrawal ∈ paid,
      withdrawal.validatorIndex = i ∧
        ∃ (fork : Base.Fork) (before after : BeaconState preset fork)
          (engine : ExecutionEngine preset fork) (block : SignedBeaconBlock preset fork)
          (due : upgradeDue config ⟨fork, before⟩ = false)
          (ok : applySignedBlock config checks engine before block true = .ok after)
          (input : StateBeforeOperationsRun config checks engine before block.message)
          (capella : .shapella ≤ fork) (expected : ExpectedWithdrawals) (u : Validator),
          run.Contains (.block engine block due ok) ∧
          (∀ gloas : .glamsterdam ≤ fork, isParentBlockFull input.headed gloas = true) ∧
          getExpectedWithdrawals input.headed capella = .ok expected ∧
          withdrawal ∈ expected.withdrawals.toList ∧
          input.headed.validators.data[i.toNat]? = some u ∧
          withdrawal.address = credentialAddress u.withdrawalCredentials by
    obtain ⟨paid, owed, source⟩ := whole
    obtain ⟨-, held⟩ := owed.held matched
    obtain ⟨w', atW, -, -, -, balance⟩ := held v atStart
    obtain rfl := Option.some.inj (atEnd.symm.trans atW)
    exact ⟨paid, balance unslashed unswitched, owed.once, source⟩
  clear unswitched unslashed atEnd
  induction run with
  | nil => exact ⟨[], .refl _ _, by simp⟩
  | @snoc m z pre step ih =>
    have forks : m.fork ≤ z.fork := fork_le_of_chainSteps (.single step.chainStep)
    have size := (Run.snoc .nil step).validators_size_le
    have withinM : m.state.RegistryWithinLimit := Nat.le_trans size within
    obtain ⟨paid, owed, source⟩ := ih (Nat.lt_of_le_of_lt forks early) withinM
      (fun ok member => duty ok (.earlier member step))
      (fun engine block due ok member => signed engine block due ok (.earlier member step))
    have electraM : .pectra ≤ m.fork :=
      Nat.le_trans electra (fork_le_of_chainSteps pre.chainSteps)
    have lifted : ∀ withdrawal ∈ paid, withdrawal.validatorIndex = i ∧
        ∃ (fork : Base.Fork) (before after : BeaconState preset fork)
          (engine : ExecutionEngine preset fork) (block : SignedBeaconBlock preset fork)
          (due : upgradeDue config ⟨fork, before⟩ = false)
          (ok : applySignedBlock config checks engine before block true = .ok after)
          (input : StateBeforeOperationsRun config checks engine before block.message)
          (capella : .shapella ≤ fork) (expected : ExpectedWithdrawals) (u : Validator),
          (Run.snoc pre step).Contains (.block engine block due ok) ∧
          (∀ gloas : .glamsterdam ≤ fork, isParentBlockFull input.headed gloas = true) ∧
          getExpectedWithdrawals input.headed capella = .ok expected ∧
          withdrawal ∈ expected.withdrawals.toList ∧
          input.headed.validators.data[i.toNat]? = some u ∧
          withdrawal.address = credentialAddress u.withdrawalCredentials := by
      intro withdrawal member
      obtain ⟨isI, fork, before, after, engine, block, due, ok, input, capella, expected, u,
        inRun, rest⟩ := source withdrawal member
      exact ⟨isI, fork, before, after, engine, block, due, ok, input, capella, expected, u,
        .earlier inRun step, rest⟩
    cases step with
    | slot ok =>
      have more := owed_slot ok electraM early withinM (duty ok (.last pre _))
      exact ⟨paid, by simpa using owed.trans more, lifted⟩
    | block engine block due ok =>
      obtain ⟨-, held⟩ := owed.held matched
      obtain ⟨u, atU, key, -⟩ := held v atStart
      have asks := signed engine block due ok (.last pre _)
      obtain ⟨applied, final⟩ := applySignedBlock_steps ok
      subst final
      obtain ⟨more, owedMore, sourceMore⟩ := owed_block named electraM early
        applied.processedOk atU (fun altair j seat => asks altair j (by rw [← key]; exact seat))
      refine ⟨paid ++ more, owed.trans owedMore, fun withdrawal member => ?_⟩
      rcases List.mem_append.mp member with inPaid | inMore
      · exact lifted withdrawal inPaid
      · obtain ⟨isI, input, capella, expected, u, rest⟩ := sourceMore withdrawal inMore
        exact ⟨isI, _, _, _, engine, block, due, ok, input, capella, expected, u,
          .last pre _, rest⟩

end EthLib.Consensus
