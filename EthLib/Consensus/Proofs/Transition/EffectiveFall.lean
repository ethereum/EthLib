module

public import EthLib.Consensus.Proofs.Transition.EpochReads
public import EthLib.Consensus.Proofs.Transition.EpochUpdates
public import EthLib.Consensus.Proofs.Transition.PartialWithdrawalQueue
public import EthLib.Consensus.Proofs.Transition.PendingConsolidations
public import EthLib.Consensus.Proofs.Transition.FfgStake
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.BalanceNotRaised
import EthLib.Consensus.Proofs.Transition.BalanceCappedWithdrawals
import EthLib.Consensus.Proofs.Transition.BuilderPayments
import EthLib.Consensus.Proofs.Transition.EpochDecomposition
import EthLib.Consensus.Proofs.Transition.EpochJustification
import EthLib.Consensus.Proofs.Transition.InactivityLeakTrace
import EthLib.Consensus.Proofs.Transition.InactivityLeakVoter
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import EthLib.Consensus.Proofs.Transition.Requests
import EthLib.Consensus.Proofs.Transition.Totality.EffectiveBalances
import EthLib.Consensus.Proofs.Transition.WithdrawalAmounts
import EthLib.Consensus.Proofs.Transition.Withdrawals
import EthLib.Consensus.Proofs.Transition.BlockRewards
import EthLib.Consensus.Proofs.Transition.Block
import EthLib.Consensus.Proofs.Transition.ValidatorKeys
import EthLib.Consensus.Proofs.Transition.Slot
import EthLib.Consensus.Proofs.Transition.SlashedPersistence
import EthLib.Consensus.Proofs.Transition.ChainRoots
import EthLib.Consensus.Proofs.Transition.Genesis
import EthLib.Consensus.Proofs.Transition.ValidatorCaps
import EthLib.Consensus.Proofs.Transition.BalanceNotRaisedBlock
import EthLib.Consensus.Proofs.Transition.BalanceCappedBlock
import EthLib.Consensus.Proofs.Transition.BranchLedger
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import EthLib.Base.Proofs.Nat
import Batteries.Data.UInt

/-!
# The fall of an effective balance over the end of an epoch

A voter that is never slashed loses effective balance only at the end of an epoch.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## The fall that an update of effective balances allows -/

/-- How far an effective balance can fall when the update reads a balance of at least `low`. -/
private def fallGap (inc down effective low : ℕ) : ℕ :=
  if effective ≤ low + down then 0 else effective - (low - low % inc)

/-- The allowed fall shrinks as the balance read grows. -/
private theorem fallGap_anti (inc down effective : ℕ) {low high : ℕ} (le : low ≤ high) :
    fallGap inc down effective high ≤ fallGap inc down effective low := by
  have := rounded_mono inc le
  unfold fallGap
  split <;> split <;> omega

/-- Lowering the balance read by `c` raises the allowed fall by a bounded amount.

The rise is less than `c`, an increment and the downward band together. -/
private theorem fallGap_sub {inc : ℕ} (positive : 0 < inc) (down effective low c : ℕ) :
    fallGap inc down effective (low - c) ≤
      fallGap inc down effective low + c + inc + down - 1 := by
  have one := Nat.mod_lt (low - c) positive
  have two := Nat.mod_le low inc
  have three := rounded_mono inc (Nat.sub_le low c)
  have four := Nat.mod_add_div low inc
  have five := Nat.mod_add_div (low - c) inc
  -- The two rounded values differ by less than `c` plus an increment.
  have close : low - low % inc ≤ (low - c) - (low - c) % inc + c + inc - 1 := by
    have := Nat.mod_lt low positive
    omega
  unfold fallGap
  split <;> split <;> omega

/-- An update of one effective balance within its largest lowers it by at most the allowed fall.

The fall is read below the balance that the update reads. -/
private theorem updatedEffectiveBalance_fall {largest balance effective result : Gwei}
    (bands : preset.IncrementWithinUpwardBand) (capped : effective ≤ largest)
    (computed : updatedEffectiveBalance preset largest balance effective = .ok result) :
    effective.toNat ≤ result.toNat +
      fallGap preset.EFFECTIVE_BALANCE_INCREMENT.toNat preset.downwardBand effective.toNat
        balance.toNat := by
  have cap := UInt64.le_iff_toNat_le.mp capped
  have increment := bands.1
  have band := bands.2
  rcases updatedEffectiveBalance_split computed with ⟨rfl, -, -⟩ | ⟨rfl, crossed⟩
  · exact Nat.le_add_right _ _
  · have value : (min (balance - balance % preset.EFFECTIVE_BALANCE_INCREMENT) largest).toNat =
        min (balance.toNat - balance.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
          largest.toNat := by
      rw [UInt64.toNat_min, toNat_rounded]
    rw [value]
    have remainder := Nat.mod_lt balance.toNat increment
    have remainderLe := Nat.mod_le balance.toNat preset.EFFECTIVE_BALANCE_INCREMENT.toNat
    unfold fallGap
    generalize balance.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = r at *
    split <;> omega

/-! ## The epoch transition of a voter -/

/-- An epoch transition lowers the effective balance of an active voter by at most one fall. -/
private theorem epoch_fall {f : Fork} {c t : BeaconState preset f}
    -- The registry of `c` is within its limit.
    (within : c.RegistryWithinLimit)
    -- The increment is positive and at most the upward band.
    (bands : preset.IncrementWithinUpwardBand)
    -- The epoch transition takes `c` to `t`.
    (ok : processEpoch config checks c = .ok t)
    -- The pending consolidations of `c` meet their invariant.
    (holds : PendingConsolidationInvariant config c)
    -- The registry and the balances of `c` have one entry for each validator.
    (matched : BalancesMatch c)
    -- The withdrawability delay is not zero.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The registry holds the validator `old` at position `i`.
    {i : ℕ} {old : Validator} (found : c.validators.data[i]? = some old)
    -- It is active in the epoch of `c`.
    (active : isActiveAt c (getCurrentEpoch c) i = true)
    -- It is not slashed.
    (unslashed : old.slashed = false)
    -- Its effective balance is at most its largest effective balance.
    (capped : old.effectiveBalance ≤ maxEffectiveBalanceAtFork preset f old) :
    -- The transition passes through three states.
    ∃ justified scored rewarded : BeaconState preset f,
      -- Justification and finalization take `c` to `justified`.
      processJustificationAndFinalization config c = .ok justified ∧
      -- The inactivity stage takes `justified` to `scored`.
      EpochStage.Edge config checks .inactivity justified scored ∧
      -- The rewards pass takes `scored` to `rewarded`.
      processRewardsAndPenalties config scored = .ok rewarded ∧
      -- The effective balance falls by at most the fall allowed below the balance in `rewarded`.
      old.effectiveBalance.toNat ≤ effectiveAt ⟨f, t⟩ i +
        fallGap preset.EFFECTIVE_BALANCE_INCREMENT.toNat preset.downwardBand
          old.effectiveBalance.toNat (actualBalanceAt ⟨f, rewarded⟩ i) := by
  obtain ⟨run⟩ := (processEpoch_trace ok).through_payments
  match run with
  | { justified, justifiedOk, scored, scoredOk, rewarded, rewardedOk, registered,
      registeredOk, slashed, slashedOk, reset, resetOk, deposited, depositedOk, consolidated,
      consolidatedOk, paid, paidOk, settled, settledOk := between, updated, updatedOk,
      laterOk := trace, .. } => ?_
  have justifiedEdge := EpochStage.action_cases.mp justifiedOk
  have scoredEdge := EpochStage.action_cases.mp scoredOk
  have rewardedEq : processRewardsAndPenalties config scored = .ok rewarded :=
    EpochStage.action_cases.mp rewardedOk
  have registeredEq : processRegistryUpdates config rewarded = .ok registered :=
    EpochStage.action_cases.mp registeredOk
  have slashedEq : processSlashings registered = .ok slashed :=
    EpochStage.action_cases.mp slashedOk
  have updatedEq : processEffectiveBalanceUpdates settled = .ok updated :=
    EpochStage.action_cases.mp updatedOk
  have justifiedEq : processJustificationAndFinalization config c = .ok justified := justifiedEdge
  refine ⟨justified, scored, rewarded, justifiedEq, scoredEdge, rewardedEq, ?_⟩
  -- Justification, the scores and the rewards keep the registry and the slot.
  have justifiedSame := justifiedEdge.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
  have scoredSame := scoredEdge.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
  have rewardedFrame := processRewardsAndPenalties_frame rewardedEq
  have rewardedValidators : rewarded.validators = c.validators :=
    (congrArg BeaconState.validators rewardedFrame).trans (scoredSame.1.trans justifiedSame.1)
  have rewardedSlot : rewarded.slot = c.slot :=
    (congrArg BeaconState.slot rewardedFrame).trans
      (scoredSame.2.2.2.2.trans justifiedSame.2.2.2.2)
  -- The registry updates keep the validator, its flag and the balances.
  obtain ⟨registryKept, -⟩ := processRegistryUpdates_kept registeredEq
  have foundRewarded : rewarded.validators.data[i]? = some old := by
    rw [rewardedValidators]
    exact found
  obtain ⟨atRegistered, foundRegistered, sameRegistered⟩ :=
    registryKept i old foundRewarded
  have insideRegistered : i < registered.validators.data.size :=
    (Array.getElem?_eq_some_iff.mp foundRegistered).1
  -- The slashings charge only slashed validators, and read a registry within its limit.
  have withinRegistered : registered.RegistryWithinLimit := by
    unfold BeaconState.RegistryWithinLimit at within ⊢
    rw [(sameSizes_processRegistryUpdates registeredEq).1, rewardedValidators]
    exact within
  have slashedFrame := processSlashings_frame slashedEq
  have slashedBalance : slashed.balances.data[i]? = registered.balances.data[i]? := by
    have notDue : ∀ epoch, ¬ SlashingPenaltyDue preset epoch atRegistered := fun _ due => by
      have charged := due.1
      rw [sameRegistered.2.2.2, unslashed] at charged
      exact Bool.false_ne_true charged
    by_cases electra : .pectra ≤ f
    · obtain ⟨_, _, _, _, each⟩ :=
        processSlashings_balances_of_electra electra withinRegistered.indexable slashedEq
      obtain ⟨charged, atCharged, balanceEq⟩ := (each i).1 insideRegistered
      rw [foundRegistered, Option.some.injEq] at atCharged
      subst atCharged
      rw [balanceEq]
      simp [notDue]
    · obtain ⟨_, _, _, _, each⟩ :=
        processSlashings_balances_of_lt_electra (Nat.lt_of_not_le electra) slashedEq
      obtain ⟨charged, atCharged, balanceEq⟩ := (each i).1 insideRegistered
      rw [foundRegistered, Option.some.injEq] at atCharged
      subst atCharged
      rw [balanceEq]
      simp [notDue]
  have resetSame := (EpochStage.action_cases.mp resetOk).records
    ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
  -- The deposits only raise balances.
  have insideReset : i < reset.validators.data.size := by
    rw [resetSame.1, congrArg BeaconState.validators slashedFrame]
    exact insideRegistered
  have depositedStep : ValidatorsKept reset deposited ∧ BalanceNotLowered i reset deposited ∧
      deposited.pendingConsolidations = reset.pendingConsolidations ∧
      deposited.slot = reset.slot := by
    have edge := EpochStage.action_cases.mp depositedOk
    simp only [EpochStage.Edge] at edge
    split at edge
    · obtain ⟨one, two, three⟩ := processPendingDeposits_balanceNotLowered edge insideReset
      exact ⟨one, two, three, (frame_processPendingDeposits edge).slot⟩
    · subst edge
      exact ⟨ValidatorsKept.refl _, BalanceNotLowered.refl i _, rfl, rfl⟩
  have depositedSlot : deposited.slot = c.slot :=
    depositedStep.2.2.2.trans <| resetSame.2.2.2.2.trans <|
      (congrArg BeaconState.slot slashedFrame).trans <|
      (frame_processRegistryUpdates registeredEq).slot.trans rewardedSlot
  -- The validator keeps its effective balance, flag and credentials up to the update.
  have consolidatedEdge := EpochStage.action_cases.mp consolidatedOk
  have consolidatedValidators : consolidated.validators = deposited.validators := by
    have edge := consolidatedEdge
    simp only [EpochStage.Edge] at edge
    split at edge
    · exact (processPendingConsolidations_kept edge).1
    · subst edge; rfl
  have settledSame : settled.validators = consolidated.validators ∧
      settled.balances = consolidated.balances := by
    have edge := EpochStage.action_cases.mp paidOk
    have later := sameBalancesRegistryScores_between between
    exact ⟨later.2.1.trans (edge.validators_eq ⟨nofun, nofun, nofun⟩),
      later.1.trans (edge.balances_eq ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩)⟩
  have keptAll : ValidatorsKept rewarded deposited :=
    registryKept.trans <|
      (ValidatorsKept.of_eq (congrArg BeaconState.validators slashedFrame)).trans <|
      (ValidatorsKept.of_eq resetSame.1).trans depositedStep.1
  obtain ⟨kept, atKept, sameKept⟩ := keptAll i old foundRewarded
  have atSettled : settled.validators.data[i]? = some kept := by
    rw [settledSame.1, consolidatedValidators]
    exact atKept
  -- The validator stays active through the transition, so it exits after the next epoch.
  have tailSame : t.validators = updated.validators := (EpochTrace.records (by decide) trace).1
  have activeAfter : isActiveAt t (getCurrentEpoch c) i = true := by
    rw [activeKept_processEpoch ok _ (getCurrentEpoch_le_activityFixedEpoch c) i]
    exact active
  -- The consolidations do not take from the validator.
  have consolidatedStep : BalanceNotLowered i deposited consolidated := by
    have edge := consolidatedEdge
    simp only [EpochStage.Edge] at edge
    split at edge
    · rename_i electra
      obtain ⟨result, passed, balances, -⟩ := processPendingConsolidations_pass edge
      intro earlier atEarlier
      obtain ⟨later, atLater, low⟩ := passPendingConsolidations_balanceNotLowered_of_waiting passed
        (fun cons member same w read => by
        -- The invariant puts the source's exit after its activation, with the delay.
        have invariant : PendingConsolidationInvariant config deposited := by
          have one := justifiedEdge.pendingConsolidationInvariant holds
          have two := scoredEdge.pendingConsolidationInvariant one
          have three := (EpochStage.action_cases.mp rewardedOk).pendingConsolidationInvariant two
          have four := (EpochStage.action_cases.mp registeredOk).pendingConsolidationInvariant
            three
          have five := (EpochStage.action_cases.mp slashedOk).pendingConsolidationInvariant four
          have six := (EpochStage.action_cases.mp resetOk).pendingConsolidationInvariant five
          exact (EpochStage.action_cases.mp depositedOk).pendingConsolidationInvariant six
        obtain ⟨w', read', -, ordered, assigned⟩ := (invariant electra).2 cons member
        rw [same, read, Option.some.injEq] at read'
        subst w'
        rw [atKept, Option.some.injEq] at read
        subst w
        -- The validator after the transition keeps that exit and is active, so it exits later.
        obtain ⟨u, atU, life⟩ :=
          (registryLifecycle_processEffectiveBalanceUpdates updatedEq).validators i kept atSettled
        have exitSame := life.exitEpoch assigned
        have atT : t.validators.data[i]? = some u := by rw [tailSame]; exact atU
        obtain ⟨u', atT', isActive⟩ := isActiveAt_eq_true_iff.mp activeAfter
        rw [atT, Option.some.injEq] at atT'
        subst u'
        simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at isActive
        have exitLt := UInt64.lt_iff_toNat_lt.mp isActive.2
        rw [exitSame] at exitLt
        have depositedEpoch : getCurrentEpoch deposited = getCurrentEpoch c := by
          simp only [getCurrentEpoch, depositedSlot]
        rw [depositedEpoch]
        refine UInt64.lt_iff_toNat_lt.mpr ?_
        have bound := kept.exitEpoch.toNat_lt
        rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
        omega) earlier atEarlier
      exact ⟨later, by rw [balances]; exact atLater, low⟩
    · subst edge
      exact BalanceNotLowered.refl i _
  -- The balance after the rewards reaches the update, no lower.
  have notLowered : BalanceNotLowered i rewarded settled :=
    (BalanceNotLowered.of_balances (processRegistryUpdates_balances registeredEq) i).trans <|
      BalanceNotLowered.trans (fun earlier atEarlier => ⟨earlier,
        by rw [slashedBalance]; exact atEarlier, UInt64.le_refl _⟩ :
          BalanceNotLowered i registered slashed) <|
      (BalanceNotLowered.of_balances resetSame.2.1 i).trans <| depositedStep.2.1.trans <|
      consolidatedStep.trans (BalanceNotLowered.of_balances settledSame.2 i)
  -- Every state of the transition has one balance for each validator.
  have settledMatch : BalancesMatch settled := by
    have scoredMatch : BalancesMatch scored := by
      unfold BalancesMatch at matched ⊢
      rw [scoredSame.1, scoredSame.2.1, justifiedSame.1, justifiedSame.2.1]
      exact matched
    have resetMatch : BalancesMatch reset := by
      have one := (frame_processSlashings slashedEq).balancesMatch <|
        (frame_processRegistryUpdates registeredEq).balancesMatch <|
        (frame_processRewardsAndPenalties rewardedEq).balancesMatch scoredMatch
      unfold BalancesMatch at one ⊢
      rw [resetSame.1, resetSame.2.1]
      exact one
    have depositedMatch : BalancesMatch deposited := by
      have edge := EpochStage.action_cases.mp depositedOk
      simp only [EpochStage.Edge] at edge
      split at edge
      · exact (frame_processPendingDeposits edge).balancesMatch resetMatch
      · subst edge; exact resetMatch
    have consolidatedMatch : BalancesMatch consolidated := by
      have edge := consolidatedEdge
      simp only [EpochStage.Edge] at edge
      split at edge
      · exact (frame_processPendingConsolidations edge).balancesMatch depositedMatch
      · subst edge; exact depositedMatch
    unfold BalancesMatch at consolidatedMatch ⊢
    rw [settledSame.1, settledSame.2]
    exact consolidatedMatch
  obtain ⟨settledBalance, owned⟩ : ∃ b, settled.balances.data[i]? = some b :=
    ⟨_, Array.getElem?_eq_getElem (by
      unfold BalancesMatch at settledMatch
      rw [settledMatch]
      exact (Array.getElem?_eq_some_iff.mp atSettled).1)⟩
  obtain ⟨effective, atUpdated, effectiveOk⟩ :=
    processEffectiveBalanceUpdates_effectiveBalance_eq updatedEq atSettled owned
  rw [sameKept.2.1, maxEffectiveBalanceAtFork_of_credentials sameKept.2.2.1] at effectiveOk
  have fall := updatedEffectiveBalance_fall bands capped effectiveOk
  have effectiveT : effectiveAt ⟨f, t⟩ i = effective.toNat := by
    simp [effectiveAt, tailSame, atUpdated]
  have low : actualBalanceAt ⟨f, rewarded⟩ i ≤ settledBalance.toNat := by
    cases atRewarded : rewarded.balances.data[i]? with
    | none => simp [actualBalanceAt, atRewarded]
    | some earlier =>
      obtain ⟨later, atLater, le⟩ := notLowered earlier atRewarded
      rw [owned, Option.some.injEq] at atLater
      subst later
      simpa [actualBalanceAt, atRewarded] using UInt64.le_iff_toNat_le.mp le
  have anti := fallGap_anti preset.EFFECTIVE_BALANCE_INCREMENT.toNat preset.downwardBand
    old.effectiveBalance.toNat low
  rw [effectiveT]
  omega

/-- A slot that ends an epoch lowers an active voter's effective balance by at most one fall. -/
private theorem crossing_fall {z z' : ForkedBeaconState preset}
    -- One slot, with its upgrades, takes `z` to `z'`.
    (ok : advanceSlotAcross config checks z = .ok z')
    -- The registry of `z` is within its limit.
    (within : z.state.RegistryWithinLimit)
    -- The slot ends the epoch of `z`.
    (next : (getCurrentEpoch z'.state).toNat = (getCurrentEpoch z.state).toNat + 1)
    -- The increment is positive and at most the upward band.
    (bands : preset.IncrementWithinUpwardBand)
    -- The pending consolidations of `z` meet their invariant.
    (holds : PendingConsolidationInvariant config z.state)
    -- The registry and the balances of `z` have one entry for each validator.
    (matched : BalancesMatch z.state)
    -- The withdrawability delay is not zero.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The registry holds the validator `old` at position `i`.
    {i : ℕ} {old : Validator} (found : z.state.validators.data[i]? = some old)
    -- It is active in the epoch of `z`.
    (active : isActiveAt z.state (getCurrentEpoch z.state) i = true)
    -- It is not slashed.
    (unslashed : old.slashed = false)
    -- Its effective balance is at most its largest effective balance.
    (capped : old.effectiveBalance ≤ maxEffectiveBalanceAtFork preset z.fork old) :
    -- The slot passes through four states.
    ∃ cached justified scored rewarded : BeaconState preset z.fork,
      -- The slot processing takes `z` to `cached`.
      processSlot z.state = .ok cached ∧
      -- Justification and finalization take `cached` to `justified`.
      processJustificationAndFinalization config cached = .ok justified ∧
      -- The inactivity stage takes `justified` to `scored`.
      EpochStage.Edge config checks .inactivity justified scored ∧
      -- The rewards pass takes `scored` to `rewarded`.
      processRewardsAndPenalties config scored = .ok rewarded ∧
      -- After the upgrades, the effective balance falls by at most the fall below `rewarded`.
      old.effectiveBalance.toNat ≤ effectiveAt z' i +
        fallGap preset.EFFECTIVE_BALANCE_INCREMENT.toNat preset.downwardBand
          old.effectiveBalance.toNat (actualBalanceAt ⟨z.fork, rewarded⟩ i) := by
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
  obtain ⟨run, advancedEq⟩ := advanceSlot_steps advancedOk
  have slotAfter : z'.state.slot = run.next := by
    rw [processUpgrades_slot upgraded, advancedEq]
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  obtain ⟨_, epochedOk⟩ | ⟨inside, _⟩ := processEpochIfLastSlot_cases run.epochedOk
  swap
  · have same := nextSlot_epoch_of_inside run.next_toNat inside
    rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, slotAfter] at next
    omega
  -- The slot runs the epoch transition from the cached state, which keeps the registry.
  have cachedSame : run.cached.validators = z.state.validators ∧
      run.cached.balances = z.state.balances ∧ run.cached.slot = z.state.slot ∧
      run.cached.pendingConsolidations = z.state.pendingConsolidations := by
    rw [cachedEq]; exact ⟨rfl, rfl, rfl, rfl⟩
  have cachedHolds : PendingConsolidationInvariant config run.cached := by
    rw [cachedEq]; exact holds
  have cachedMatch : BalancesMatch run.cached := by
    rw [cachedEq]; exact matched
  have cachedFound : run.cached.validators.data[i]? = some old := by
    rw [cachedSame.1]; exact found
  have cachedActive : isActiveAt run.cached (getCurrentEpoch run.cached) i = true := by
    rw [cachedEq]; exact active
  have cachedWithin : run.cached.RegistryWithinLimit := by
    unfold BeaconState.RegistryWithinLimit at within ⊢
    rw [cachedSame.1]
    exact within
  obtain ⟨justified, scored, rewarded, justifiedOk, scoredOk, rewardedOk, fall⟩ :=
    epoch_fall cachedWithin bands epochedOk cachedHolds cachedMatch delay cachedFound
      cachedActive unslashed capped
  refine ⟨run.cached, justified, scored, rewarded, run.cachedOk, justifiedOk, scoredOk,
    rewardedOk, ?_⟩
  -- The upgrades keep the effective balance of a validator that was activated.
  obtain ⟨a, aRead, life⟩ := (registryLifecycle_advanceSlot advancedOk).validators i old found
  have activated : old.activationEpoch ≠ FAR_FUTURE_EPOCH := by
    obtain ⟨old', read', isActive⟩ := isActiveAt_eq_true_iff.mp active
    rw [found, Option.some.injEq] at read'
    subst old'
    exact Internal.assigned_of_active isActive
  have upgradedSame := balanceDrift_upgrades_active upgraded i a aRead
    (by rwa [life.activationEpoch activated])
  rw [upgradedSame, advancedEq]
  exact fall

/-! ## The floor of a balance under the withdrawals of a block -/

/-- The state that the withdrawals of a block start from.

From Gloas the payload of the parent runs first, then the header. -/
private def withdrawalState {f : Fork} (before : BeaconState preset f)
    (block : BeaconBlock preset f) : Except TransitionError (BeaconState preset f) := do
  let parented ← (if gloas : .glamsterdam ≤ f then
      processParentExecutionPayload config checks before gloas block.body else pure before)
  processBlockHeader parented block

/-- The read of the queued partial withdrawals of a payload, from Electra.

It gives what they pay and how many entries of the queue they read.

From Gloas they follow the queued builder withdrawals, and an empty parent reads nothing. -/
private def queueRead {f : Fork} (s : BeaconState preset f) (electra : .pectra ≤ f) :
    Except TransitionError (Array Withdrawal × ℕ) :=
  if gloas : .glamsterdam ≤ f then
    if isParentBlockFull s gloas then do
      let builders ← getBuilderWithdrawals s gloas
        (s.nextWithdrawalIndex (Nat.le_trans (by decide) electra)) #[]
      let partials ← getPendingPartialWithdrawals s electra builders.withdrawalIndex
        builders.withdrawals
      pure (partials.withdrawals, partials.processedCount)
    else pure (#[], 0)
  else do
    let partials ← getPendingPartialWithdrawals s electra
      (s.nextWithdrawalIndex (Nat.le_trans (by decide) electra)) #[]
    pure (partials.withdrawals, partials.processedCount)

/-- What the queued partial withdrawals of a payload pay a validator. -/
private def queuePaidAt {f : Fork} (s : BeaconState preset f) (electra : .pectra ≤ f)
    (v : ValidatorIndex) : ℕ :=
  (((queueRead s electra).map fun read => withdrawnFrom read.1 v).toOption).getD 0

/-- What the queued partial withdrawals of a payload pay a validator, at any fork.

Before Electra there is no queue, so they pay nothing. -/
private def queuePaidOf {f : Fork} (s : BeaconState preset f) (v : ValidatorIndex) : ℕ :=
  if electra : .pectra ≤ f then queuePaidAt s electra v else 0

/-- Queued partial withdrawals pay a validator only above the activation balance. -/
private theorem partials_floor {f : Fork} {s : BeaconState preset f}
    -- The fork is Electra or later.
    {electra : .pectra ≤ f}
    {start : WithdrawalIndex} {prior partials : Array Withdrawal} {next : WithdrawalIndex}
    {count : ℕ}
    -- From Electra, the pass over the queue after the withdrawals `prior` pays `partials`.
    (computed : getPendingPartialWithdrawals s electra start prior =
      .ok { withdrawals := partials, withdrawalIndex := next, processedCount := count })
    -- The withdrawals before them pay the validator `v` nothing.
    {v : ValidatorIndex} {val : Validator} (clear : withdrawnFrom prior v = 0)
    -- The registry holds `val` at the index of `v`.
    (found : s.validators.data[v.toNat]? = some val)
    -- The balance of `v` is `balance`.
    {balance : Gwei} (read : s.balances.data[v.toNat]? = some balance)
    -- The partial withdrawals pay `v` something.
    (paid : 0 < withdrawnFrom partials v) :
    -- They pay at most the balance above the activation balance.
    withdrawnFrom partials v + preset.MIN_ACTIVATION_BALANCE.toNat ≤ balance.toNat ∧
      -- The effective balance of `v` is at least the activation balance.
      preset.MIN_ACTIVATION_BALANCE ≤ val.effectiveBalance := by
  have pays := getPendingPartialWithdrawals_pays computed
  have prefixes : ∀ j ≤ partials.size, withdrawnFrom (partials.extract 0 j) v = 0 ∨
      (withdrawnFrom (partials.extract 0 j) v + preset.MIN_ACTIVATION_BALANCE.toNat ≤
        balance.toNat ∧ preset.MIN_ACTIVATION_BALANCE ≤ val.effectiveBalance) := by
    intro j
    induction j with
    | zero => intro _; left; simp [withdrawnFrom]
    | succ j ih =>
      intro small
      have earlier := ih (by omega)
      rw [Array.extract_succ_right (by omega) (by omega), withdrawnFrom_push]
      split
      · rename_i named
        obtain ⟨pending, -, validator, left, -, index, validatorOk, leftOk, eligible, amount⟩ :=
          pays j (by omega)
        rw [named] at index
        rw [← index] at validatorOk leftOk
        rw [getValidator_eq_ok_iff, found, Option.some.injEq] at validatorOk
        subst validator
        obtain ⟨balance', read', sum⟩ := getBalanceAfterWithdrawals_ok leftOk
        rw [read, Option.some.injEq] at read'
        subst balance'
        simp only [withdrawnFrom_append, clear, Nat.zero_add] at sum
        simp only [isEligibleForPartialWithdrawals, Bool.and_eq_true, beq_iff_eq,
          decide_eq_true_eq] at eligible
        have amountLe :
            partials[j].amount.toNat ≤ left.toNat - preset.MIN_ACTIVATION_BALANCE.toNat := by
          rw [amount, UInt64.toNat_min,
            UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt eligible.2)]
          exact Nat.min_le_left _ _
        have above := UInt64.lt_iff_toNat_lt.mp eligible.2
        right
        exact ⟨by omega, eligible.1.2⟩
      · simpa using earlier
  rcases prefixes partials.size (Nat.le_refl _) with zero | holds
  · rw [Array.extract_eq_self_of_le (Nat.le_refl _)] at zero
    omega
  · rw [Array.extract_eq_self_of_le (Nat.le_refl _)] at holds
    exact holds

/-- An index that names no builder is paid nothing by either builder list of a payload.

Those are the queued builder withdrawals and the sweep of builders. -/
private theorem builders_unflagged_zero {f : Fork} {s : BeaconState preset f}
    {gloas : .glamsterdam ≤ f} {start start' : WithdrawalIndex}
    {prior prior' builders swept : Array Withdrawal} {next next' : WithdrawalIndex} {c c' : ℕ}
    -- The queued builder withdrawals are `builders`.
    (buildersOk : getBuilderWithdrawals s gloas start prior =
      .ok { withdrawals := builders, withdrawalIndex := next, processedCount := c })
    -- The sweep of builders pays `swept`.
    (sweptOk : getBuildersSweepWithdrawals s gloas start' prior' =
      .ok { withdrawals := swept, withdrawalIndex := next', processedCount := c' })
    -- The index `v` names no builder.
    {v : ValidatorIndex} (unflagged : isBuilderIndex v = false) :
    -- Neither list pays `v` anything.
    withdrawnFrom builders v = 0 ∧ withdrawnFrom swept v = 0 := by
  refine ⟨withdrawnFrom_eq_zero fun w member same => ?_,
    withdrawnFrom_eq_zero fun w member same => ?_⟩
  · obtain ⟨pending, -, named, -, -⟩ := getBuilderWithdrawals_pays buildersOk w member
    have flag := isBuilderIndex_convertBuilderIndexToValidatorIndex pending.builderIndex
    rw [← named, same, unflagged] at flag
    exact Bool.false_ne_true flag
  · obtain ⟨k, inside, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp member)
    obtain ⟨index, -, -, named, -⟩ := getBuildersSweepWithdrawals_pays sweptOk k inside
    have flag := isBuilderIndex_convertBuilderIndexToValidatorIndex index
    rw [← named, same, unflagged] at flag
    exact Bool.false_ne_true flag

/-- The withdrawals of a payload leave a validator that cannot withdraw in full above a floor. -/
private theorem withdrawals_floor {f : Fork} {s t : BeaconState preset f}
    -- The fork is Capella or later, and `payload` is an execution payload before Gloas.
    {capella : .shapella ≤ f} {payload : Until .glamsterdam f (ExecutionPayload preset f)}
    -- The registry of `s` is within its limit.
    (within : s.RegistryWithinLimit)
    -- The withdrawals of the payload take `s` to `t`.
    (computed : processWithdrawals s capella payload = .ok t)
    -- The registry holds `val` at the index of the validator `v`.
    {v : ValidatorIndex} {val : Validator} (found : s.validators.data[v.toNat]? = some val)
    -- The epoch of `s` is before the withdrawable epoch of `val`.
    (later : getCurrentEpoch s < val.withdrawableEpoch) :
    -- The lesser of the balance and the effective balance of `v` in `s` is at most a bound.
    min (actualBalanceAt ⟨f, s⟩ v.toNat) val.effectiveBalance.toNat ≤
      -- The bound is the balance of `v` in `t`, plus a payout.
      actualBalanceAt ⟨f, t⟩ v.toNat +
        -- The payout is the lesser of what the queued partial withdrawals of `s` pay `v` and a cap.
        min (queuePaidOf s v)
          -- The cap is the effective balance of `val` above the activation balance.
          (val.effectiveBalance.toNat - preset.MIN_ACTIVATION_BALANCE.toNat) := by
  -- From Gloas an empty parent pays no withdrawals.
  by_cases skipped : ∃ gloas : .glamsterdam ≤ f, isParentBlockFull s gloas = false
  · obtain ⟨gloas, empty⟩ := skipped
    rw [processWithdrawals_of_parentEmpty payload gloas empty, Except.ok.injEq] at computed
    subst computed
    exact (Nat.min_le_left _ _).trans (Nat.le_add_right _ _)
  have full : ∀ gloas : .glamsterdam ≤ f, isParentBlockFull s gloas = true := fun gloas => by
    cases parent : isParentBlockFull s gloas
    · exact absurd ⟨gloas, parent⟩ skipped
    · rfl
  obtain ⟨expected, expectedOk⟩ : ∃ expected, getExpectedWithdrawals s capella = .ok expected := by
    by_cases gloas : .glamsterdam ≤ f
    · obtain ⟨expected, expectedOk, -, -⟩ := processWithdrawals_recorded gloas (full gloas) computed
      exact ⟨expected, expectedOk⟩
    · obtain ⟨expected, expectedOk, -, -⟩ :=
        processWithdrawals_expected (Nat.lt_of_not_le gloas) computed
      exact ⟨expected, expectedOk⟩
  obtain ⟨builders, partials, buildersSweep, sweep, index1, index2, index3, index4, count1,
    count2, count3, count4, split, -, buildersOk, buildersEmpty, partialsOk, partialsEmpty,
    buildersSweepOk,
    buildersSweepEmpty, sweepOk⟩ := getExpectedWithdrawals_parts expectedOk
  -- The read of the queue is the part of the expected withdrawals that follows the builders.
  have paidEq : queuePaidOf s v = withdrawnFrom partials v := by
    by_cases electra : .pectra ≤ f
    swap
    · obtain ⟨rfl, -⟩ := partialsEmpty (Nat.lt_of_not_le electra)
      simp [queuePaidOf, electra, withdrawnFrom]
    simp only [queuePaidOf, electra, ↓reduceDIte]
    have readOk : queueRead s electra = .ok (partials, count2) := by
      unfold queueRead
      by_cases gloas : .glamsterdam ≤ f
      · simp only [gloas, ↓reduceDIte, full gloas, ↓reduceIte, buildersOk gloas,
          partialsOk electra, bind, Except.bind, pure, Except.pure]
      · obtain ⟨rfl, rfl⟩ := buildersEmpty (Nat.lt_of_not_le gloas)
        simp only [gloas, ↓reduceDIte, partialsOk electra, bind, Except.bind, pure, Except.pure]
    simp only [queuePaidAt, readOk, Except.map, Except.toOption, Option.getD_some]
  rw [paidEq]
  -- From Gloas an index that names a builder keeps its balance.
  by_cases flagged : .glamsterdam ≤ f ∧ isBuilderIndex v = true
  · obtain ⟨gloas, flag⟩ := flagged
    obtain ⟨found', foundOk, appliedOk, -⟩ :=
      processWithdrawals_recorded gloas (full gloas) computed
    obtain ⟨applied, applyOk, balances, -⟩ := applyExpectedWithdrawals_balances appliedOk
    unfold applyWithdrawals at applyOk
    rw [← Array.foldlM_toList] at applyOk
    have same : actualBalanceAt ⟨f, t⟩ v.toNat = actualBalanceAt ⟨f, s⟩ v.toNat := by
      -- A withdrawal for that index debits the builder, and any other names another index.
      simp only [actualBalanceAt, balances, applyWithdrawals_unnamed (index := v.toNat) _ _ _
        applyOk fun _ _ named => ⟨gloas, UInt64.toNat_inj.mp named ▸ flag⟩]
    rw [same]
    exact (Nat.min_le_left _ _).trans (Nat.le_add_right _ _)
  have named : f < .glamsterdam ∨ isBuilderIndex v = false := by
    by_cases gloas : .glamsterdam ≤ f
    · exact .inr (by simpa [gloas] using flagged)
    · exact .inl (Nat.lt_of_not_le gloas)
  have zeros : withdrawnFrom builders v = 0 ∧ withdrawnFrom buildersSweep v = 0 := by
    by_cases gloas : .glamsterdam ≤ f
    · exact builders_unflagged_zero (buildersOk gloas) (buildersSweepOk gloas)
        (by simpa [gloas] using flagged)
    · obtain ⟨rfl, -⟩ := buildersEmpty (Nat.lt_of_not_le gloas)
      obtain ⟨rfl, -⟩ := buildersSweepEmpty (Nat.lt_of_not_le gloas)
      simp [withdrawnFrom]
  cases read : s.balances.data[v.toNat]? with
  | none => simp [actualBalanceAt, read]
  | some balance =>
    obtain ⟨bounded, lowered⟩ :=
      processWithdrawals_balance_of_notBuilder computed expectedOk full named read
    have after : actualBalanceAt ⟨f, t⟩ v.toNat =
        balance.toNat - withdrawnFrom expected.withdrawals v := by
      simp only [actualBalanceAt]
      cases h : t.balances.data[v.toNat]? <;> rw [h] at lowered <;> simp_all
    have before : actualBalanceAt ⟨f, s⟩ v.toNat = balance.toNat := by
      simp [actualBalanceAt, read]
    rw [after, before]
    rw [split] at bounded ⊢
    simp only [withdrawnFrom_append, zeros.1, zeros.2, Nat.zero_add, Nat.add_zero] at bounded ⊢
    by_cases swept : ∃ k, ∃ inside : k < sweep.size, sweep[k].validatorIndex = v
    · -- The sweep pays the validator its excess, down to its largest effective balance.
      --
      -- Here, that largest effective balance is its effective balance.
      obtain ⟨k, inside, named⟩ := swept
      obtain ⟨pays, distinct⟩ := getValidatorsSweepWithdrawals_pays within sweepOk
      obtain ⟨validator, left, validatorOk, leftOk, kind⟩ := pays k inside
      have total := withdrawnFrom_split distinct inside
      rw [named] at validatorOk leftOk total
      rw [getValidator_eq_ok_iff, found, Option.some.injEq] at validatorOk
      subst validator
      obtain ⟨balance', read', sum⟩ := getBalanceAfterWithdrawals_ok leftOk
      rw [read, Option.some.injEq] at read'
      subst balance'
      simp only [withdrawnFrom_append, zeros.1, zeros.2, Nat.zero_add, Nat.add_zero] at sum
      rcases kind with ⟨full, -⟩ | ⟨-, excess, amount⟩
      · simp only [isFullyWithdrawableValidator, Bool.and_eq_true, decide_eq_true_eq] at full
        exact absurd full.1.2 (UInt64.not_le.mpr later)
      · simp only [isPartiallyWithdrawableValidator, Bool.and_eq_true, beq_iff_eq,
          decide_eq_true_eq] at excess
        rw [amount, UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt excess.2)] at total
        have above := UInt64.lt_iff_toNat_lt.mp excess.2
        rw [← excess.1.2] at above total
        omega
    · -- Otherwise only the queued partial withdrawals pay it.
      have zero : withdrawnFrom sweep v = 0 := withdrawnFrom_eq_zero fun w member same => by
        obtain ⟨k, inside, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp member)
        exact swept ⟨k, inside, same⟩
      rw [zero] at bounded ⊢
      by_cases positive : 0 < withdrawnFrom partials v
      · by_cases electra : .pectra ≤ f
        swap
        · obtain ⟨rfl, -⟩ := partialsEmpty (Nat.lt_of_not_le electra)
          simp [withdrawnFrom] at positive
        obtain ⟨floor, effective⟩ :=
          partials_floor (partialsOk electra) zeros.1 found read positive
        have := UInt64.le_iff_toNat_le.mp effective
        omega
      · omega

/-- The execution part of a block keeps the withdrawals' floor. -/
private theorem execution_floor {f : Fork} {s t : BeaconState preset f}
    {engine : ExecutionEngine preset f} {body : BeaconBlockBody preset f}
    -- The fork is Bellatrix or later.
    {bellatrix : .bellatrix ≤ f}
    -- The registry of `s` is within its limit.
    (within : s.RegistryWithinLimit)
    -- The execution part of the block takes `s` to `t`.
    (computed : processBlockExecution config checks engine s body bellatrix = .ok t)
    -- The registry holds `val` at the index of the validator `v`.
    {v : ValidatorIndex} {val : Validator} (found : s.validators.data[v.toNat]? = some val)
    -- The epoch of `s` is before the withdrawable epoch of `val`.
    (later : getCurrentEpoch s < val.withdrawableEpoch) :
    -- The lesser of the balance and the effective balance of `v` in `s` is at most a bound.
    min (actualBalanceAt ⟨f, s⟩ v.toNat) val.effectiveBalance.toNat ≤
      -- The bound is the balance of `v` in `t`, plus a payout.
      actualBalanceAt ⟨f, t⟩ v.toNat +
        -- It is the lesser of the queue payments and the effective balance above activation.
        min (queuePaidOf s v)
          (val.effectiveBalance.toNat - preset.MIN_ACTIVATION_BALANCE.toNat) := by
  obtain ⟨run, rfl⟩ := processBlockExecution_ok computed
  -- Before Capella no withdrawals run.
  have floor : min (actualBalanceAt ⟨f, s⟩ v.toNat) val.effectiveBalance.toNat ≤
      actualBalanceAt ⟨f, run.withdrawn⟩ v.toNat +
        min (queuePaidOf s v)
          (val.effectiveBalance.toNat - preset.MIN_ACTIVATION_BALANCE.toNat) := by
    by_cases capella : .shapella ≤ f
    · exact withdrawals_floor within (run.withdrawnOk capella) found later
    · rw [run.withdrawnBefore (Nat.lt_of_not_le capella)]
      omega
  -- The fields written after the withdrawals keep the balances.
  simpa [actualBalanceAt] using floor

/-! ## The sync aggregate of a block -/

/-- A member index that a key reads names the validator that holds that key. -/
private theorem validatorIndexOfPubkey_key {f : Fork} {s : BeaconState preset f}
    {key : Cryptography.Bls.BLSPubkey} {member : ValidatorIndex}
    (computed : validatorIndexOfPubkey s key = .ok member) {index : Nat} {validator : Validator}
    (found : s.validators.data[index]? = some validator) (named : member.toNat = index) :
    validator.pubkey = key := by
  unfold validatorIndexOfPubkey at computed
  split at computed
  · rename_i position located
    simp only [liftAccessor_ok, liftArith, mapError_ok_iff] at computed
    obtain ⟨there, keyed⟩ := Array.findIdx?_eq_some_iff_getElem.mp located
    rw [(Uint64.ofNatChecked_ok_iff.mp computed).2] at named
    subst named
    rw [Array.getElem?_eq_getElem there, Option.some.injEq] at found
    subst found
    exact beq_iff_eq.mp keyed.1
  · cases computed

/-- Members read from a committee's keys name a validator at most as often as its key appears. -/
private theorem members_count_le {f : Fork} {s : BeaconState preset f} {index : Nat}
    {validator : Validator} (found : s.validators.data[index]? = some validator) :
    ∀ {keys : List Cryptography.Bls.BLSPubkey} {members : List ValidatorIndex},
      keys.mapM (validatorIndexOfPubkey s) = .ok members →
      (members.filter (·.toNat = index)).length ≤
        (keys.filter fun key => validator.pubkey == key).length
  | [], members, computed => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    simp
  | key :: keys, members, computed => by
    simp only [List.mapM_cons, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨member, memberOk, rest, restOk, rfl⟩ := computed
    have tail := members_count_le found restOk
    simp only [List.filter_cons]
    by_cases named : member.toNat = index
    · have keyed := validatorIndexOfPubkey_key memberOk found named
      subst keyed
      simp only [named, decide_true, ↓reduceIte, beq_self_eq_true, List.length_cons]
      omega
    · by_cases keyed : (validator.pubkey == key) = true <;> simp [named, keyed] <;> omega

/-- Applying the sync rewards and penalties lowers a balance by at most one reward per member.

Only the members that name its position count. -/
private theorem syncFold_floor {j : Nat} {reward proposerReward : Nat} {chosen : ValidatorIndex} :
    ∀ (members : List (ValidatorIndex × Bool)) (balance : Nat),
      balance ≤ members.foldl (fun balance member =>
          if member.2 then balance + (if member.1.toNat = j then reward else 0) +
            (if chosen.toNat = j then proposerReward else 0)
          else if member.1.toNat = j then balance - reward else balance) balance +
        (members.filter (·.1.toNat = j)).length * reward
  | [], balance => by simp
  | member :: members, balance => by
    rw [List.foldl_cons, List.filter_cons]
    have rest := syncFold_floor (j := j) (reward := reward) (proposerReward := proposerReward)
      (chosen := chosen) members (if member.2 then
      balance + (if member.1.toNat = j then reward else 0) +
        (if chosen.toNat = j then proposerReward else 0)
      else if member.1.toNat = j then balance - reward else balance)
    by_cases named : member.1.toNat = j <;> by_cases signed : member.2 <;>
      simp only [named, signed, ↓reduceIte, decide_true, decide_false, List.length_cons,
        Bool.false_eq_true] at rest ⊢ <;>
      first
      | (rw [Nat.add_mul, Nat.one_mul]; omega)
      | omega

/-- From Altair, the sync aggregate lowers the balance of a validator by a bounded amount. -/
theorem syncAggregate_floor {f : Fork} {s t : BeaconState preset f}
    -- The fork is Altair or later, and `aggregate` is a sync aggregate.
    {altair : .altair ≤ f ∧ f < .pq} {aggregate : SyncAggregate preset}
    -- From Altair, the sync aggregate takes `s` to `t`.
    (computed : processSyncAggregate config checks s altair aggregate = .ok t)
    -- The registry holds `validator` at position `index`.
    {index : Nat} {validator : Validator} (found : s.validators.data[index]? = some validator) :
    -- The reward of a participant of `s` is `reward`.
    ∃ reward : Gwei, syncParticipantReward s = .ok reward ∧
      -- The balance falls by at most that reward for each seat of its public key in the committee.
      actualBalanceAt ⟨f, s⟩ index ≤ actualBalanceAt ⟨f, t⟩ index +
        ((s.currentSyncCommittee altair).value.pubkeys.toList.filter fun key =>
          validator.pubkey == key).length * reward.toNat := by
  obtain ⟨reward, proposerReward, members, chosen, rewardOk, -, membersOk, -, balances⟩ :=
    processSyncAggregate_balance computed
  refine ⟨reward, rewardOk, ?_⟩
  cases atIndex : s.balances.data[index]? with
  | none => simp [actualBalanceAt, atIndex]
  | some earlier =>
    obtain ⟨final, atFinal, value⟩ := balances index earlier atIndex
    simp only [actualBalanceAt, atIndex, atFinal, Option.map_some, Option.getD_some, value]
    refine (syncFold_floor (j := index) (reward := reward.toNat)
      (proposerReward := proposerReward.toNat) (chosen := chosen)
      (members.zip aggregate.syncCommitteeBits.bits.toArray).toList earlier.toNat).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) _)
    have onList : (s.currentSyncCommittee altair).value.pubkeys.toArray.toList.mapM
        (validatorIndexOfPubkey s) = .ok members.toList := by
      rw [← Array.toList_mapM, membersOk]
      rfl
    have counted := members_count_le found onList
    have prefixed : ((members.zip aggregate.syncCommitteeBits.bits.toArray).toList.map
        Prod.fst).Sublist members.toList := by
      rw [Array.toList_zip]
      exact (map_fst_zip_prefix _ _).sublist
    have sub := (prefixed.filter (·.toNat = index)).length_le
    rw [List.filter_map, List.length_map] at sub
    exact sub.trans counted

/-! ## The floor of a balance under a block -/

/-- What the queued partial withdrawals of a block pay a validator, from Electra.

They are read at the state that the withdrawals start from, as the execution part reads them. -/
private def blockQueuePaid {f : Fork} (before : BeaconState preset f)
    (block : BeaconBlock preset f) (v : ValidatorIndex) : ℕ :=
  if electra : .pectra ≤ f then
    (((withdrawalState (config := config) (checks := checks) before block).map
      fun headed => queuePaidAt headed electra v).toOption).getD 0
  else 0

/-- No epoch is later than the far future. -/
private theorem le_farFuture (epoch : Epoch) : epoch ≤ FAR_FUTURE_EPOCH := by
  have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  have small := epoch.toNat_lt
  exact UInt64.le_iff_toNat_le.mpr (by omega)

/-- From Gloas, the parent payload leaves a validator that cannot withdraw in full above a floor. -/
private theorem parent_floor {f : Fork} {s parented t : BeaconState preset f}
    -- The fork is Gloas or later, and `body` is a block body.
    {gloas : .glamsterdam ≤ f} {body : BeaconBlockBody preset f}
    -- The activation balance must be at most the largest effective balance of Electra.
    (compounding : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    -- Each validator of `s` becomes withdrawable no earlier than it exits.
    (ordered : ExitsOrdered s)
    -- The payload of the parent block, read from `body`, takes `s` to `parented`.
    (computed : processParentExecutionPayload config checks s gloas body = .ok parented)
    -- Each validator of `parented` stays at its index in `t`, with its assigned epochs.
    (life : RegistryLifecycle parented t)
    -- The registry holds `val` at the index of the validator `v`.
    {v : ValidatorIndex} {val : Validator} (found : s.validators.data[v.toNat]? = some val)
    -- The epoch of `s` is before the withdrawable epoch of `val`.
    (later : getCurrentEpoch s < val.withdrawableEpoch)
    -- The effective balance of `val` is at most its largest effective balance.
    (capped : val.effectiveBalance ≤ maxEffectiveBalanceAtFork preset f val)
    -- In `t`, the validator `v` exits after the epoch of `s`.
    (exiting : ∀ w, t.validators.data[v.toNat]? = some w → getCurrentEpoch s < w.exitEpoch) :
    -- The registry of `parented` holds a record `wp` at the index of `v`.
    ∃ wp, parented.validators.data[v.toNat]? = some wp ∧
      -- Its record keeps its effective balance.
      wp.effectiveBalance = val.effectiveBalance ∧
      -- It still cannot withdraw in full when a later state of the epoch has it exiting later.
      getCurrentEpoch s < wp.withdrawableEpoch ∧
      -- Its record stays within its own largest effective balance.
      wp.effectiveBalance ≤ maxEffectiveBalanceAtFork preset f wp ∧
      -- Its balance in `parented` is at least the lesser of its old balance and effective balance.
      min (actualBalanceAt ⟨f, s⟩ v.toNat) val.effectiveBalance.toNat ≤
        actualBalanceAt ⟨f, parented⟩ v.toNat := by
  have electra : .pectra ≤ f := Nat.le_trans (by decide) gloas
  obtain ⟨conv, ledger, -⟩ := BlockLedger.ledger_processParentExecutionPayload computed
  obtain ⟨kept, size⟩ := effectiveKept_parentPayload computed
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  obtain ⟨wp, foundP⟩ : ∃ wp, parented.validators.data[v.toNat]? = some wp :=
    ⟨_, Array.getElem?_eq_getElem (by rw [size]; exact inside)⟩
  have effP : wp.effectiveBalance = val.effectiveBalance := by
    have same := kept v.toNat inside
    simp only [effectiveAt, foundP, found, Option.map_some, Option.getD_some] at same
    exact UInt64.toNat_inj.mp same
  -- The record exits after the epoch, and withdraws no earlier than it exits.
  have exitP : getCurrentEpoch s < wp.exitEpoch := by
    by_cases far : wp.exitEpoch = FAR_FUTURE_EPOCH
    · rw [far]
      exact UInt64.lt_of_lt_of_le later (le_farFuture _)
    · obtain ⟨wt, foundT, lifeT⟩ := life.validators v.toNat wp foundP
      rw [← lifeT.exitEpoch far]
      exact exiting wt foundT
  have laterP := UInt64.lt_of_lt_of_le exitP
    ((frame_processParentExecutionPayload computed).exitsOrdered ordered wp
      (Array.mem_of_getElem? foundP))
  by_cases converted : v ∈ conv
  · -- A converted validator did not compound, so its cap was the activation balance.
    --
    -- So its effective balance is within the activation balance.
    have fresh := ledger.fresh v converted val found
    obtain ⟨wp', foundP', switched⟩ := ledger.switched v converted
    rw [foundP, Option.some.injEq] at foundP'
    subst wp'
    have lowered := ledger.lowered v converted (Finset.notMem_empty v)
    have small : val.effectiveBalance ≤ preset.MIN_ACTIVATION_BALANCE := by
      simpa [maxEffectiveBalanceAtFork, electra, getMaxEffectiveBalance, fresh] using capped
    refine ⟨wp, foundP, effP, laterP, ?_, ?_⟩
    · simp only [maxEffectiveBalanceAtFork, electra, ↓reduceIte, getMaxEffectiveBalance,
        switched]
      rw [effP]
      exact UInt64.le_trans small compounding
    · have := UInt64.le_iff_toNat_le.mp small
      simp only [Pi.zero_apply, Nat.add_zero] at lowered
      omega
  · have down := ledger.down v (Finset.notMem_empty v) converted
    obtain ⟨wp', foundP', sameCredential⟩ := ledger.kept v val converted found
    rw [foundP, Option.some.injEq] at foundP'
    subst wp'
    refine ⟨wp, foundP, effP, laterP, ?_, ?_⟩
    · simp only [maxEffectiveBalanceAtFork, getMaxEffectiveBalance, sameCredential] at capped ⊢
      rw [effP]
      exact capped
    · simp only [Pi.zero_apply, Nat.add_zero] at down
      omega

/-- A validator unslashed at the end of a step was unslashed before it. -/
private theorem unslashed_before {x y : ForkedBeaconState preset}
    (persists : SlashedPersistence x.state y.state) {i : ℕ}
    (clear : ∀ w, y.state.validators.data[i]? = some w → w.slashed = false) :
    ∀ w, x.state.validators.data[i]? = some w → w.slashed = false := by
  intro w read
  cases flag : w.slashed
  · rfl
  · obtain ⟨w', read', marked⟩ := persists i w read flag
    rw [clear w' read'] at marked
    cases marked

/-- A balance read through a relation that keeps it from falling does not fall. -/
private theorem actualBalanceAt_le_of_rises {f : Fork} {s t : BeaconState preset f} {i : ℕ}
    (rises : BalanceRises i s t) : actualBalanceAt ⟨f, s⟩ i ≤ actualBalanceAt ⟨f, t⟩ i := by
  cases read : s.balances.data[i]? with
  | none => simp [actualBalanceAt, read]
  | some earlier =>
    obtain ⟨later, read', le⟩ := rises earlier read
    simpa [actualBalanceAt, read, read'] using UInt64.le_iff_toNat_le.mp le

/-- Before Electra, the operations of a block keep the balance of a validator that stays unslashed.

The validator must be in the registry before them.

Before Electra, no operation lowers a balance but a slashing, and a deposit only raises one. -/
private theorem operations_floor_of_lt_electra {fork : Fork} {s t : BeaconState preset fork}
    {body : BeaconBlockBody preset fork} {parentSlot : Slot} (early : fork < .pectra)
    (computed : processOperations config checks s body parentSlot = .ok t)
    {v : ValidatorIndex} (inside : v.toNat < s.validators.data.size)
    (unslashed : ∀ w, t.validators.data[v.toNat]? = some w → w.slashed = false) :
    actualBalanceAt ⟨fork, s⟩ v.toNat ≤ actualBalanceAt ⟨fork, t⟩ v.toNat := by
  -- Each step forms a frame, and keeps the balance of a member that ends it unslashed.
  let R (u u' : BeaconState preset fork) : Prop := Frame u u' ∧
    (v.toNat < u.validators.data.size →
      (∀ w, u'.validators.data[v.toNat]? = some w → w.slashed = false) →
      actualBalanceAt ⟨fork, u⟩ v.toNat ≤ actualBalanceAt ⟨fork, u'⟩ v.toNat)
  have refl : ∀ u, R u u := fun u => ⟨Frame.refl u, fun _ _ => Nat.le_refl _⟩
  have trans : ∀ {u u' u''}, R u u' → R u' u'' → R u u'' := by
    intro u u' u'' one two
    refine ⟨one.1.trans two.1, fun member clear => ?_⟩
    have middle := unslashed_before (x := ⟨fork, u'⟩) (y := ⟨fork, u''⟩)
      (SlashedPersistence.of_frame two.1) clear
    exact (one.2 member middle).trans
      (two.2 (Nat.lt_of_lt_of_le member one.1.registryGrows) clear)
  -- A step that charges only validators it slashes keeps the balance of the others.
  have charged : ∀ {u u' : BeaconState preset fork} {sync other slash : ValidatorIndex → ℕ},
      Frame u u' → BlockLedger.Ledger u u' ∅ ∅ sync other slash → sync v = 0 →
      (slash v ≠ 0 → ∃ later, u'.validators.data[v.toNat]? = some later ∧ later.slashed = true) →
      R u u' := by
    intro u u' sync other slash frame ledger noSync marked
    refine ⟨frame, fun _ clear => ?_⟩
    have down := ledger.down v (Finset.notMem_empty v) (Finset.notMem_empty v)
    by_cases zero : slash v = 0
    · omega
    · obtain ⟨later, found, flag⟩ := marked zero
      rw [clear later found] at flag
      cases flag
  obtain ⟨attested, first, last⟩ := processOperations_parts_of R R refl
    (fun one two => trans one two)
    (fun {u u'} {slashing} ok => by
      obtain ⟨proposer, slashed, validator, -, -, -, ⟨later, found, flag⟩, ledger, -⟩ :=
        BlockLedger.ledger_processProposerSlashing ok
      refine charged (frame_processProposerSlashing ok).toFrame ledger rfl fun positive => ?_
      by_cases same : v = slashed
      · exact ⟨later, same ▸ found, flag⟩
      · simp [same] at positive)
    (fun {u u'} {slashing} ok => by
      obtain ⟨proposer, slashed, -, marks, -, ledger⟩ :=
        BlockLedger.ledger_processAttesterSlashing ok
      refine charged (frame_processAttesterSlashing ok).toFrame ledger rfl fun positive => ?_
      by_cases member : v ∈ slashed
      · obtain ⟨-, later, -, -, found, flag⟩ := marks v member
        exact ⟨later, found, flag⟩
      · simp [member] at positive)
    (fun ok => ⟨frame_processAttestation ok,
      fun _ _ => actualBalanceAt_le_of_rises (balanceRises_processAttestation ok v.toNat)⟩)
    refl (fun one two => trans one two)
    (fun ok => ⟨(frame_processDeposit ok).toFrame,
      fun member _ => actualBalanceAt_le_of_rises (balanceRises_processDeposit ok member)⟩)
    (fun ok => charged (frame_processVoluntaryExit ok).toFrame
      (BlockLedger.ledger_processVoluntaryExit ok) rfl fun positive => (positive rfl).elim)
    (fun ok => ⟨(frame_processBlsToExecutionChange ok).toFrame, fun _ _ => by
      rw [processBlsToExecutionChange_frame ok]
      exact Nat.le_refl _⟩)
    (fun {_ _ _ electra} _ => absurd electra.1 (Nat.not_le_of_lt early))
    computed
  exact (trans first last).2 inside unslashed

/-- A block leaves a validator that cannot withdraw in full above a floor, less two amounts. -/
private theorem block_floor {f : Fork}
    {s t : BeaconState preset f} {engine : ExecutionEngine preset f}
    {block : BeaconBlock preset f}
    -- From Gloas the activation balance must be at most the largest effective balance of Electra.
    (compounding : .glamsterdam ≤ f →
      preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    -- The registry after the block must be within its limit.
    (within : t.RegistryWithinLimit)
    -- The registry and the balances of `s` have one entry for each validator.
    (matched : BalancesMatch s)
    -- Each validator of `s` becomes withdrawable no earlier than it exits.
    (ordered : ExitsOrdered s)
    -- The block takes `s` to `t`.
    (computed : processBlock config checks engine s block = .ok t)
    -- The registry holds `val` at the index of the validator `v`.
    {v : ValidatorIndex} {val : Validator} (found : s.validators.data[v.toNat]? = some val)
    -- The epoch of `s` is before the withdrawable epoch of `val`.
    (later : getCurrentEpoch s < val.withdrawableEpoch)
    -- Its effective balance is within its largest.
    (capped : val.effectiveBalance ≤ maxEffectiveBalanceAtFork preset f val)
    -- In `t`, it exits after the epoch of `s`.
    (exiting : ∀ w, t.validators.data[v.toNat]? = some w → getCurrentEpoch s < w.exitEpoch)
    -- In `t`, it is not slashed.
    (unslashed : ∀ w, t.validators.data[v.toNat]? = some w → w.slashed = false) :
    -- The lesser of the balance and the effective balance of `v` in `s` is at most a bound.
    min (actualBalanceAt ⟨f, s⟩ v.toNat) val.effectiveBalance.toNat ≤
      -- The bound is the balance of `v` in `t`, plus two amounts.
      actualBalanceAt ⟨f, t⟩ v.toNat +
        -- From Altair to Heze, the first amount is its seats times the sync participant reward.
        -- That reward is read after the block.
        (if altair : .altair ≤ f ∧ f < .pq then syncSeats t altair v.toNat *
          ((syncParticipantReward t).toOption.getD 0).toNat else 0) +
        -- The second is what the queued partial withdrawals pay it.
        min (blockQueuePaid (config := config) (checks := checks) s block v)
          -- That second amount is capped at its effective balance above the activation balance.
          (val.effectiveBalance.toNat - preset.MIN_ACTIVATION_BALANCE.toNat) := by
  obtain ⟨run, processed⟩ := processBlock_ok computed
  have startedFrame := frame_operationsInput (.of_run run.input)
  have stateOk :
      withdrawalState (config := config) (checks := checks) s block = .ok run.input.headed := by
    simp only [withdrawalState, run.input.parentedStepOk, bind, Except.bind, run.input.headedOk]
  -- The sync aggregate, from Altair, keeps the registry.
  have syncedValidators : t.validators = run.operated.validators := by
    rw [processed]
    exact run.syncedStep_of (fun a b => b.validators = a.validators) (fun _ => rfl)
      fun _ synced => by
        obtain ⟨_, syncedEq⟩ := processSyncAggregate_eq synced
        rw [syncedEq]
  -- The header keeps the registry, the balances and the slot.
  obtain ⟨_, _, headedEq⟩ := processBlockHeader_eq run.input.headedOk
  -- The RANDAO reveal and the vote keep the registry and the balances.
  obtain ⟨_, revealedEq⟩ := processRandao_eq run.input.revealedOk
  have inputSame : run.input.result.validators = run.input.executed.validators ∧
      run.input.result.balances = run.input.executed.balances := by
    by_cases early : f < .hegota
    · obtain ⟨-, -, votedEq⟩ := processEth1Data_eq (run.input.votedOk early)
      exact ⟨(congrArg BeaconState.validators votedEq).trans (by rw [revealedEq]),
        (congrArg BeaconState.balances votedEq).trans (by rw [revealedEq])⟩
    · rw [StateBeforeOperationsRun.result, run.input.votedSkipped (Nat.le_of_not_lt early),
        revealedEq]
      exact ⟨rfl, rfl⟩
  -- From Bellatrix the execution part keeps the registry, and before it nothing runs.
  have executedValidators : run.input.executed.validators = run.input.headed.validators := by
    by_cases bellatrix : .bellatrix ≤ f
    · exact processBlockExecution_validators (run.input.executedOk bellatrix)
    · rw [run.input.executedBefore (Nat.lt_of_not_le bellatrix)]
  have inputValidators : run.input.result.validators = run.input.parented.validators := by
    rw [inputSame.1, executedValidators, headedEq]
  -- After the payload of the parent, the registry lives on to the end of the block.
  have lifeTail : RegistryLifecycle run.input.parented t :=
    (RegistryLifecycle.of_data (congrArg (·.data) inputValidators)).trans <|
      (registryLifecycle_processOperations run.operatedOk).trans
        (RegistryLifecycle.of_data (by rw [syncedValidators]))
  -- The payload of the parent keeps the floor and the record of the validator.
  obtain ⟨wp, foundP, effP, laterP, cappedP, floorP, sizeP, slotP⟩ : ∃ wp,
      run.input.parented.validators.data[v.toNat]? = some wp ∧
      wp.effectiveBalance = val.effectiveBalance ∧
      getCurrentEpoch s < wp.withdrawableEpoch ∧
      wp.effectiveBalance ≤ maxEffectiveBalanceAtFork preset f wp ∧
      min (actualBalanceAt ⟨f, s⟩ v.toNat) val.effectiveBalance.toNat ≤
        actualBalanceAt ⟨f, run.input.parented⟩ v.toNat ∧
      run.input.parented.validators.data.size = s.validators.data.size ∧
      run.input.parented.slot = s.slot := by
    by_cases gloas : .glamsterdam ≤ f
    · have paid := run.input.parentedOk gloas
      obtain ⟨wp, rest⟩ := parent_floor (compounding gloas) ordered paid lifeTail found later
        capped exiting
      exact ⟨wp, rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1, rest.2.2.2.2,
        (effectiveKept_parentPayload paid).2, (frame_processParentExecutionPayload paid).slot⟩
    · rw [run.input.parentedBefore (Nat.lt_of_not_le gloas)]
      exact ⟨val, found, rfl, later, capped, Nat.min_le_left _ _, rfl, rfl⟩
  -- The withdrawals start from a registry within its limit.
  have headedWithin : run.input.headed.RegistryWithinLimit := by
    unfold BeaconState.RegistryWithinLimit at within ⊢
    rw [headedEq]
    exact (Nat.le_of_eq sizeP).trans
      ((registryLifecycle_processBlock computed).size_le.trans within)
  have headedFound : run.input.headed.validators.data[v.toNat]? = some wp := by
    rw [headedEq]; exact foundP
  have headedLater : getCurrentEpoch run.input.headed < wp.withdrawableEpoch := by
    have same : getCurrentEpoch run.input.headed = getCurrentEpoch s := by
      rw [headedEq]
      simp only [getCurrentEpoch, slotP]
    rw [same]; exact laterP
  have headedBalance :
      actualBalanceAt ⟨f, run.input.headed⟩ v.toNat =
        actualBalanceAt ⟨f, run.input.parented⟩ v.toNat := by
    exact (congrArg (fun st => actualBalanceAt ⟨f, st⟩ v.toNat) headedEq).trans rfl
  -- The execution part pays the withdrawals.
  have executionFloor :
      min (actualBalanceAt ⟨f, run.input.headed⟩ v.toNat) wp.effectiveBalance.toNat ≤
        actualBalanceAt ⟨f, run.input.executed⟩ v.toNat +
          min (queuePaidOf run.input.headed v)
            (wp.effectiveBalance.toNat - preset.MIN_ACTIVATION_BALANCE.toNat) := by
    by_cases bellatrix : .bellatrix ≤ f
    · exact execution_floor headedWithin (run.input.executedOk bellatrix) headedFound headedLater
    · rw [run.input.executedBefore (Nat.lt_of_not_le bellatrix)]
      omega
  have queue : blockQueuePaid (config := config) (checks := checks) s block v =
      queuePaidOf run.input.headed v := by
    by_cases electra : .pectra ≤ f
    · simp only [blockQueuePaid, queuePaidOf, electra, ↓reduceDIte, stateOk, Except.map,
        Except.toOption, Option.getD_some]
    · simp only [blockQueuePaid, queuePaidOf, electra, ↓reduceDIte]
  have inputFound : run.input.result.validators.data[v.toNat]? = some wp := by
    rw [inputValidators]; exact foundP
  -- The operations keep the floor, and the sync aggregate takes at most the seats.
  have lastClear : ∀ w, run.operated.validators.data[v.toNat]? = some w → w.slashed = false := by
    intro w read
    exact unslashed w (by rw [syncedValidators]; exact read)
  have operationsFloor :
      min (actualBalanceAt ⟨f, run.input.result⟩ v.toNat) wp.effectiveBalance.toNat ≤
        actualBalanceAt ⟨f, run.operated⟩ v.toNat := by
    by_cases electra : .pectra ≤ f
    · exact processOperations_floor electra (startedFrame.balancesMatch matched)
        run.operatedOk inputFound cappedP lastClear
    · exact (Nat.min_le_left _ _).trans (operations_floor_of_lt_electra
        (Nat.lt_of_not_le electra) run.operatedOk (Array.getElem?_eq_some_iff.mp inputFound).1
        lastClear)
  have syncFloor : actualBalanceAt ⟨f, run.operated⟩ v.toNat ≤ actualBalanceAt ⟨f, t⟩ v.toNat +
      (if altair : .altair ≤ f ∧ f < .pq then syncSeats t altair v.toNat *
        ((syncParticipantReward t).toOption.getD 0).toNat else 0) := by
    by_cases altair : .altair ≤ f ∧ f < .pq
    · have synced : processSyncAggregate config checks run.operated altair
          (block.body.syncAggregate altair) = .ok t := processed ▸ run.syncedOk altair
      obtain ⟨_, syncedEq⟩ := processSyncAggregate_eq synced
      obtain ⟨w, lastFound, samePubkey⟩ := validators_getElem?_of_validatorKeys_prefix
        (frame_processOperations run.operatedOk).pubkeysPrefix inputFound
      obtain ⟨reward, rewardOk, floor⟩ := syncAggregate_floor synced lastFound
      have seats : syncSeats t altair v.toNat =
          ((run.operated.currentSyncCommittee altair).value.pubkeys.toList.filter fun key =>
            w.pubkey == key).length := by
        subst syncedEq
        simp only [syncSeats, lastFound, Option.any_some]
      have rewardValue : reward.toNat = ((syncParticipantReward t).toOption.getD 0).toNat := by
        have same : syncParticipantReward t = syncParticipantReward run.operated := by
          rw [syncedEq]
          rfl
        simp only [same, rewardOk, Except.toOption, Option.getD_some]
      simp only [altair, seats, ← rewardValue]
      exact floor
    -- Before Altair and from PQ no sync aggregate runs, so the block ends with the operations.
    · have same : t = run.operated := processed.trans (run.syncedBefore altair)
      subst same
      exact Nat.le_add_right _ _
  rw [queue]
  have inputBalance : actualBalanceAt ⟨f, run.input.result⟩ v.toNat =
      actualBalanceAt ⟨f, run.input.executed⟩ v.toNat := by
    simp only [actualBalanceAt, inputSame.2]
  rw [inputBalance, effP] at operationsFloor
  rw [headedBalance, effP] at executionFloor
  omega

/-! ## The queue of pending partial withdrawals inside one epoch

Payments consume entries from the front of the queue.

Each consumed entry pays at most its amount, and only after its withdrawable epoch.

A withdrawal request appends an entry that is withdrawable only after the current epoch.

So the blocks of one epoch pay a validator at most the entries of the queue at the epoch's start.

Of those, only the entries due by then count.
-/

/-- Starting the exit of a validator keeps the queue. -/
private theorem partialsSame_initiateValidatorExit {index : ValidatorIndex}
    (computed : initiateValidatorExit config state index = .ok after) :
    PartialsSame state after :=
  fun _ => pendingPartialWithdrawals_initiateValidatorExit computed

/-! ### Slots keep the queue of pending partial withdrawals

From Electra, only two steps of a block write the queue of pending partial withdrawals.

A withdrawal request appends an entry, and the withdrawals of the payload remove the paid ones.

No step of a slot or of an epoch writes it.
-/

section Partials

variable {fork : Fork} {state after : BeaconState preset fork}

/-- Keeping the queue satisfies the laws of the epoch steps. -/
private theorem partialsEpochFrameLaws : EpochFrameLaws (@PartialsSame preset fork) where
  refl := PartialsSame.refl
  trans := PartialsSame.trans
  setValidatorAt := fun set _ _ _ _ _ => .of_frame fun e => departureQueues_setValidatorAt e set
  increaseBalance := fun computed => .of_frame fun e => departureQueues_increase e computed
  decreaseBalance := fun computed => .of_frame fun e => departureQueues_decrease e computed
  initiateValidatorExit := partialsSame_initiateValidatorExit
  addValidatorToRegistry := fun computed _ =>
    .of_frame fun e => addValidator_departureQueues e computed
  eth1DataVotes _ _ := fun _ => rfl
  inactivityScores _ _ := fun _ => rfl
  slashings _ _ := fun _ => rfl
  randaoMixes _ _ := fun _ => rfl
  historicalRoots _ _ := fun _ => rfl
  historicalSummaries _ _ := fun _ => rfl
  participationRecords _ := fun _ => rfl
  pendingDeposits _ _ _ := fun _ => rfl
  pendingConsolidations _ _ := fun _ => rfl
  syncCommittees _ _ _ := fun _ => rfl
  proposerLookahead _ _ := fun _ => rfl
  ptcWindow _ _ := fun _ => rfl
  aggregationWindow _ _ := fun _ => rfl

/-- From Altair, the epoch transition keeps the queue. -/
private theorem partialsSame_processEpoch (altair : .altair ≤ fork)
    (computed : processEpoch config checks state = .ok after) : PartialsSame state after := by
  rw [processEpoch_of_altair altair] at computed
  obtain ⟨justified, rooted, justifiedOk, head, tail⟩ :=
    partialsEpochFrameLaws.processEpochAltair_rotationSplit
      (fun _ ok => by rw [processBuilderPendingPayments_eq ok]; exact fun _ => rfl) computed
  exact (PartialsSame.of_frame fun e => justification_departureQueues e justifiedOk).trans <|
    head.trans <|
    (show PartialsSame rooted (processParticipationFlagUpdates rooted altair) from
      fun _ => rfl).trans tail

/-- One slot keeps the queue: it caches roots, and at the end of an epoch runs the transition. -/
private theorem partialsSame_advanceSlot (altair : .altair ≤ fork)
    (computed : advanceSlot config checks state = .ok after) : PartialsSame state after := by
  intro electra
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  obtain ⟨_, epochedOk⟩ | ⟨_, same⟩ := processEpochIfLastSlot_cases run.epochedOk
  · rw [cachedEq] at epochedOk
    exact partialsSame_processEpoch altair epochedOk electra
  · rw [AdvanceSlotRun.result, same, cachedEq]

/-- From Altair, advancing to a later slot keeps the queue of pending partial withdrawals. -/
theorem processSlots_pendingPartialWithdrawals (altair : .altair ≤ fork) {slot : Slot}
    (computed : processSlots config checks state slot = .ok after) : PartialsSame state after :=
  relation_of_processSlots PartialsSame PartialsSame.refl PartialsSame.trans
    (partialsSame_advanceSlot altair) computed

end Partials

private theorem getPendingPartialWithdrawals_loop_ledger {fork : Fork}
    {state : BeaconState preset fork} {prior : Array Withdrawal} {epoch : Epoch} {limit : Nat} :
    -- The rest of the queue, the withdrawals so far, the next index and the entries processed.
    ∀ (queue : List PendingPartialWithdrawal) (withdrawals : Array Withdrawal)
      (next : WithdrawalIndex) (processed : Nat)
      {result : WithdrawalsPart},
    -- The loop over the queue from there gives `result`.
    getPendingPartialWithdrawals.loop state prior epoch limit queue withdrawals next processed =
      .ok result →
    -- The loop reads `count` more entries and pays `pay`.
    ∃ (count : ℕ) (pay : ℕ → ℕ), result.processedCount = processed + count ∧
      -- It reads at most the length of the queue.
      count ≤ queue.length ∧
      -- It pays nothing from the entries at or after `count`.
      (∀ k, count ≤ k → pay k = 0) ∧
      -- Each entry it reads is in the queue at its position.
      (∀ k < count, ∃ w, queue[k]? = some w ∧
        -- It pays that entry at most its amount.
        pay k ≤ w.amount.toNat ∧
        -- It pays an entry something only when it is withdrawable by `epoch`.
        (0 < pay k → w.withdrawableEpoch ≤ epoch)) ∧
      -- Each validator gets the withdrawals so far, plus what the loop pays its entries.
      ∀ v, withdrawnFrom result.withdrawals v = withdrawnFrom withdrawals v +
          ∑ k ∈ Finset.range count,
            if queue[k]?.map (·.validatorIndex) = some v then pay k else 0
  | [], _, _, _, _, computed => by
    simp only [getPendingPartialWithdrawals.loop, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨0, fun _ => 0, rfl, Nat.zero_le _, fun _ _ => rfl,
      fun _ small => absurd small (by omega), fun _ => by simp⟩
  | pending :: rest, withdrawals, next, processed, _, computed => by
    simp only [getPendingPartialWithdrawals.loop] at computed
    split at computed
    · simp only [pure, Except.pure, Except.ok.injEq] at computed
      subst computed
      exact ⟨0, fun _ => 0, rfl, Nat.zero_le _, fun _ _ => rfl,
        fun _ small => absurd small (by omega), fun _ => by simp⟩
    rename_i ready
    have due : pending.withdrawableEpoch ≤ epoch := by
      simp only [not_or, Nat.not_le] at ready
      exact UInt64.not_lt.mp ready.1
    simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨_, _, left, _, computed⟩ := computed
    split at computed
    · simp only [bind_ok_iff, liftAccessor_ok] at computed
      obtain ⟨⟨appended, following⟩, appendedOk, loopOk⟩ := computed
      simp only [appendWithdrawal, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at appendedOk
      obtain ⟨_, _, rfl, rfl⟩ := appendedOk
      obtain ⟨count, pay, counted, bounded, beyond, entries, sums⟩ :=
        getPendingPartialWithdrawals_loop_ledger rest _ _ _ loopOk
      refine ⟨count + 1, fun k => k.casesOn
        (min (left - preset.MIN_ACTIVATION_BALANCE) pending.amount).toNat pay,
        by omega, by simp only [List.length_cons]; omega, ?_, ?_, ?_⟩
      · intro k large
        cases k with
        | zero => omega
        | succ k => exact beyond k (by omega)
      · intro k small
        cases k with
        | zero => exact ⟨pending, rfl, UInt64.le_iff_toNat_le.mp Std.min_le_right, fun _ => due⟩
        | succ k => exact entries k (by omega)
      · intro v
        rw [sums v, Finset.sum_range_succ', withdrawnFrom_push]
        by_cases named : pending.validatorIndex = v
        · simp [named]
          omega
        · simp [named]
    · obtain ⟨count, pay, counted, bounded, beyond, entries, sums⟩ :=
        getPendingPartialWithdrawals_loop_ledger rest _ _ _ computed
      refine ⟨count + 1, fun k => k.casesOn 0 pay, by omega,
        by simp only [List.length_cons]; omega, ?_, ?_, ?_⟩
      · intro k large
        cases k with
        | zero => rfl
        | succ k => exact beyond k (by omega)
      · intro k small
        cases k with
        | zero => exact ⟨pending, rfl, Nat.zero_le _, fun positive => absurd positive (by simp)⟩
        | succ k => exact entries k (by omega)
      · intro v
        rw [sums v, Finset.sum_range_succ']
        simp

/-- The pass over the queue of partial withdrawals pays from its first entries. -/
private theorem getPendingPartialWithdrawals_ledger {fork : Fork}
    -- The fork of `state` is Electra or later, and `start` is a withdrawal index.
    {state : BeaconState preset fork} {electra : .pectra ≤ fork} {start : WithdrawalIndex}
    {prior partials : Array Withdrawal} {next : WithdrawalIndex} {count : ℕ}
    -- From Electra, the pass over the queue after the withdrawals `prior` pays `partials`.
    (computed : getPendingPartialWithdrawals state electra start prior =
      .ok { withdrawals := partials, withdrawalIndex := next, processedCount := count }) :
    -- The pass reads `count` entries, at most the length of the queue, and pays `pay`.
    ∃ pay : ℕ → ℕ, count ≤ (state.pendingPartialWithdrawals electra).data.toList.length ∧
      -- It pays nothing from the entries at or after `count`.
      (∀ k, count ≤ k → pay k = 0) ∧
      -- Each entry it reads is in the queue at its position.
      (∀ k < count, ∃ w, (state.pendingPartialWithdrawals electra).data.toList[k]? = some w ∧
        -- It pays that entry at most its amount.
        pay k ≤ w.amount.toNat ∧
        -- It pays an entry something only when it is withdrawable by the epoch of the state.
        (0 < pay k → w.withdrawableEpoch ≤ getCurrentEpoch state)) ∧
      -- Each validator gets what the pass pays its entries among those read.
      ∀ v, withdrawnFrom partials v = ∑ k ∈ (Finset.range count).filter (fun k =>
          (state.pendingPartialWithdrawals electra).data.toList[k]?.map (·.validatorIndex) =
            some v), pay k := by
  unfold getPendingPartialWithdrawals at computed
  simp only [bind_ok_iff, ensure_ok_iff] at computed
  obtain ⟨_, _, _, _, loopOk⟩ := computed
  obtain ⟨found, pay, counted, bounded, beyond, entries, sums⟩ :=
    getPendingPartialWithdrawals_loop_ledger _ _ _ _ loopOk
  simp only [Nat.zero_add] at counted
  subst counted
  refine ⟨pay, bounded, beyond, entries, fun v => ?_⟩
  rw [sums v, Finset.sum_filter]
  simp [withdrawnFrom]

private def QueueAppend {fork : Fork} (s t : BeaconState preset fork) : Prop :=
  ∀ electra : .pectra ≤ fork, ∃ added : List PendingPartialWithdrawal,
    (t.pendingPartialWithdrawals electra).data.toList =
      (s.pendingPartialWithdrawals electra).data.toList ++ added ∧
    ∀ w ∈ added, getCurrentEpoch s < w.withdrawableEpoch

private theorem QueueAppend.of_same {fork : Fork} {s t : BeaconState preset fork}
    (same : PartialsSame s t) : QueueAppend s t := fun electra =>
  ⟨[], by rw [same electra, List.append_nil], by simp⟩

private theorem QueueAppend.trans {fork : Fork} {s t u : BeaconState preset fork}
    (one : QueueAppend s t) (two : QueueAppend t u)
    (epoch : getCurrentEpoch s ≤ getCurrentEpoch t) :
    QueueAppend s u := by
  intro electra
  obtain ⟨a, first, lateA⟩ := one electra
  obtain ⟨b, second, lateB⟩ := two electra
  refine ⟨a ++ b, by rw [second, first, List.append_assoc], ?_⟩
  intro w member
  rcases List.mem_append.mp member with member | member
  · exact lateA w member
  · exact UInt64.lt_of_le_of_lt epoch (lateB w member)

private theorem QueueAppend.foldlM {fork : Fork} {α ε : Type}
    {step : BeaconState preset fork → α → Except ε (BeaconState preset fork)}
    (appends : ∀ s a t, step s a = .ok t → QueueAppend s t)
    (slots : ∀ s a t, step s a = .ok t → t.slot = s.slot)
    {items : List α} {s t : BeaconState preset fork}
    (ok : items.foldlM step s = .ok t) : QueueAppend s t := by
  have both := foldlM_ok_rel (fun a b => QueueAppend a b ∧ b.slot = a.slot)
    (fun _ => ⟨.of_same (PartialsSame.refl _), rfl⟩)
    (fun one two => ⟨one.1.trans two.1 (by
        simp only [getCurrentEpoch, one.2]; exact UInt64.le_refl _), two.2.trans one.2⟩)
    (fun a item b ok => ⟨appends a item b ok, slots a item b ok⟩) ok
  exact both.1

private theorem partialWithdrawal_queueAppend {fork : Fork} {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : ValidatorIndex} {v : Validator} {amount owed : Gwei}
    (ok : requestPartialWithdrawal config s electra index v amount owed = .ok t) :
    QueueAppend s t := by
  simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨balance, _, kept, _, ok⟩ := ok
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨⟨queued, epoch⟩, called, withdrawable, delayed, pending, appended, rfl⟩ := ok
    have queue : queued.pendingPartialWithdrawals electra =
        s.pendingPartialWithdrawals electra := by
      obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps called
      rfl
    have late : getCurrentEpoch s < withdrawable := by
      have placed := (computeExitEpochAndUpdateChurn_first called).1
      have sum := (Uint64.addChecked_ok_iff.mp (mapError_ok_iff.mp delayed)).2
      dsimp only at sum
      simp only [UInt64.lt_iff_toNat_lt]
      omega
    intro electra'
    refine ⟨[⟨index, min (balance - kept) amount, withdrawable⟩], ?_, ?_⟩
    · simp only [appendWithinLimit_data appended, Array.toList_push, queue]
    · intro w member
      obtain rfl := List.mem_singleton.mp member
      exact late
  · cases ok
    exact .of_same (PartialsSame.refl s)

private theorem withdrawalRequest_queueAppend {fork : Fork} {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} {request : WithdrawalRequest}
    (ok : processWithdrawalRequest config s electra request = .ok t) : QueueAppend s t := by
  rcases withdrawalRequest_cases ok with same | ⟨index, _, _, exited⟩ |
    ⟨index, v, owed, _, withdrawn⟩
  · subst t
    exact .of_same (PartialsSame.refl s)
  · exact .of_same (partialsSame_initiateValidatorExit exited)
  · exact partialWithdrawal_queueAppend withdrawn

private theorem slashValidator_partialsSame {fork : Fork} {s t : BeaconState preset fork}
    {index : ValidatorIndex} {whistleblower : Option ValidatorIndex}
    (ok : slashValidator config s index whistleblower = .ok t) : PartialsSame s t := by
  intro electra
  obtain ⟨exited, exitedOk, frame⟩ := slashValidator_departureQueues electra ok
  exact (pendingPartialWithdrawals_eq_of_queues (congrArg (·.2.2.2.2) frame)).trans
    (partialsSame_initiateValidatorExit exitedOk electra)

private theorem proposerSlashing_partialsSame {fork : Fork} {s t : BeaconState preset fork}
    {slashing : ProposerSlashing _}
    (ok : processProposerSlashing config checks s slashing = .ok t) : PartialsSame s t := by
  have slashed := slashValidator_of_processProposerSlashing ok
  exact slashValidator_partialsSame slashed

private theorem attesterSlashing_partialsSame {fork : Fork} {s t : BeaconState preset fork}
    {slashing : AttesterSlashing preset fork}
    (ok : processAttesterSlashing config checks s slashing = .ok t) : PartialsSame s t := by
  have foldedOk := foldlM_slashIfSlashable_of_processAttesterSlashing ok
  exact foldlM_slashIfSlashable_rel PartialsSame PartialsSame.refl .trans
    (fun _ _ slashed => slashValidator_partialsSame slashed) foldedOk

private theorem consolidationRequest_partialsSame {fork : Fork} {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} {request : ConsolidationRequest}
    (ok : processConsolidationRequest config s electra request = .ok t) : PartialsSame s t := by
  rcases consolidationRequest_cases ok with rfl | ⟨_, _, -, switched⟩ | ⟨_, _, _, _, -, queued⟩
  · exact PartialsSame.refl _
  · exact .of_frame fun e => switchToCompounding_departureQueues e switched
  · intro e
    obtain ⟨run, rfl⟩ := queueConsolidation_steps queued
    obtain ⟨_, written⟩ := setValidator_ok run.writtenOk
    rw [ConsolidationRun.result, written]
    rfl

private theorem executionRequests_queueAppend {fork : Fork} {s t : BeaconState preset fork}
    {body : BeaconBlockBody preset fork} {electra : .pectra ≤ fork ∧ fork < .glamsterdam}
    (ok : processExecutionRequests config s body electra = .ok t) : QueueAppend s t := by
  simp only [processExecutionRequests, bind_ok_iff, ← Array.foldlM_toList] at ok
  obtain ⟨deposited, deposits, withdrawn, withdrawals, consolidations⟩ := ok
  have first : PartialsSame s deposited := by
    exact PartialsSame.foldlM (fun _ _ _ called =>
      .of_frame fun e => depositRequest_departureQueues e called) deposits
  have second := QueueAppend.foldlM
    (fun _ _ _ called => withdrawalRequest_queueAppend called)
    (fun _ _ _ called => (frame_processWithdrawalRequest called).slot) withdrawals
  have third := PartialsSame.foldlM
    (fun _ _ _ called => consolidationRequest_partialsSame called) consolidations
  have slot := (BlockFrame.foldlM
    (fun _ _ _ called => frame_processDepositRequest called) deposits).slot
  have withdrawnSlot := (BlockFrame.foldlM
    (fun _ _ _ called => frame_processWithdrawalRequest called) withdrawals).slot
  exact ((QueueAppend.of_same first).trans second (by
    simp only [getCurrentEpoch, slot]; exact UInt64.le_refl _)).trans
    (.of_same third) (by
      simp only [getCurrentEpoch, withdrawnSlot, slot]; exact UInt64.le_refl _)

private theorem operations_queueAppend {fork : Fork} {s t : BeaconState preset fork}
    {body : BeaconBlockBody preset fork} {parentSlot : Slot}
    (ok : processOperations config checks s body parentSlot = .ok t) : QueueAppend s t := by
  let step := fun a b : BeaconState preset fork => QueueAppend a b ∧ b.slot = a.slot
  have same {a b : BeaconState preset fork} (kept : PartialsSame a b) (slot : b.slot = a.slot) :
      step a b := ⟨.of_same kept, slot⟩
  have chain {a b c : BeaconState preset fork} (one : step a b) (two : step b c) :
      step a c := ⟨one.1.trans two.1 (by
        simp only [getCurrentEpoch, one.2]; exact UInt64.le_refl _), two.2.trans one.2⟩
  obtain ⟨proposed, slashed, attested, proposers, slashings, attestations, rest⟩ :=
    processOperations_folds_of step (fun a => same (.refl a) rfl) chain
      (fun called => same (.of_frame fun e => deposit_departureQueues e called)
        (frame_processDeposit called).slot)
      (fun called => same (partialsSame_initiateValidatorExit
        (processVoluntaryExit_initiates called)) (frame_processVoluntaryExit called).slot)
      (fun called => same (.of_frame fun e => credentials_departureQueues e called)
        (frame_processBlsToExecutionChange called).slot)
      (fun called => ⟨executionRequests_queueAppend called,
        (frame_processExecutionRequests called).slot⟩) ok
  have first := PartialsSame.foldlM
    (fun _ _ _ called => proposerSlashing_partialsSame called) proposers
  have second := PartialsSame.foldlM
    (fun _ _ _ called => attesterSlashing_partialsSame called) slashings
  have third := PartialsSame.foldlM
    (fun _ _ _ called => .of_frame fun e => attestation_departureQueues e called)
    attestations
  exact (chain (same (first.trans (second.trans third))
    (((Frame.foldlM (fun _ _ _ called => frame_processAttestation called) attestations).slot).trans
      (((BlockFrame.foldlM (fun _ _ _ called => frame_processAttesterSlashing called)
        slashings).slot).trans
        (BlockFrame.foldlM (fun _ _ _ called => frame_processProposerSlashing called)
          proposers).slot))) rest).1

/-- From Gloas, the payload of the parent appends to the queue only entries not yet withdrawable.

Its withdrawal requests append them, and its other steps keep the queue. -/
private theorem parent_queueAppend {fork : Fork} {s t : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {body : BeaconBlockBody preset fork}
    (ok : processParentExecutionPayload config checks s gloas body = .ok t) :
    QueueAppend s t := by
  rcases processParentExecutionPayload_ok ok with ⟨-, -, rfl⟩ |
    ⟨-, settled, deposited, withdrawn, consolidated, builderDeposited, exited,
      validatorRegistrations, builderRegistrations, requested,
      bits, settledOk, depositsOk, withdrawalsOk, consolidationsOk, buildersOk, exitsOk, -,
      requestedOk, -, rfl⟩
  · exact .of_same (PartialsSame.refl _)
  have settledEq := settleParentPayment_eq settledOk
  have settledSame : PartialsSame s settled := fun _ => by rw [settledEq]
  have settledSlot : settled.slot = s.slot := by rw [settledEq]
  have deposits := PartialsSame.foldlM (fun _ _ _ called =>
    .of_frame fun e => depositRequest_departureQueues e called) depositsOk
  have depositedSlot := (BlockFrame.foldlM
    (fun _ _ _ called => frame_processDepositRequest called) depositsOk).slot
  have withdrawals := QueueAppend.foldlM
    (fun _ _ _ called => withdrawalRequest_queueAppend called)
    (fun _ _ _ called => (frame_processWithdrawalRequest called).slot) withdrawalsOk
  have consolidations := PartialsSame.foldlM
    (fun _ _ _ called => consolidationRequest_partialsSame called) consolidationsOk
  have builders : PartialsSame consolidated builderDeposited :=
    PartialsSame.foldlM (fun _ _ _ called => by
      obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders called
      exact PartialsSame.refl _) buildersOk
  have exits : PartialsSame builderDeposited exited :=
    PartialsSame.foldlM (fun _ _ _ called => by
      obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders called
      exact PartialsSame.refl _) exitsOk
  -- The PQ registrations change only their records.
  --
  -- From PQ a voluntary exit request starts an exit, which keeps the queue.
  have voluntary : PartialsSame exited requested :=
    PartialsSame.trans (fun _ => rfl) <| processParentVoluntaryExits_rel (state := { exited with
      validatorPqRegistrations := validatorRegistrations
      builderPqRegistrations := builderRegistrations }) PartialsSame PartialsSame.refl
      (fun one two => one.trans two) (fun called => by
        rcases voluntaryExitRequest_cases called with rfl | ⟨_, _, _, exitOk⟩
        · exact PartialsSame.refl _
        · exact partialsSame_initiateValidatorExit exitOk) requestedOk
  have withdrawnSlot := (BlockFrame.foldlM
    (fun _ _ _ called => frame_processWithdrawalRequest called) withdrawalsOk).slot
  exact ((QueueAppend.of_same (settledSame.trans deposits)).trans withdrawals (by
    simp only [getCurrentEpoch, depositedSlot, settledSlot]; exact UInt64.le_refl _)).trans
    (.of_same (consolidations.trans (builders.trans (exits.trans
      (voluntary.trans fun _ => rfl))))) (by
      simp only [getCurrentEpoch, withdrawnSlot, depositedSlot, settledSlot]
      exact UInt64.le_refl _)

/-- From Electra, the queue of a block over the state that its withdrawals start from. -/
private theorem block_partialLedger {fork : Fork} {s t : BeaconState preset fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    -- The block takes `s` to `t`.
    (ok : processBlock config checks engine s block = .ok t) :
    -- Some `headed`, `partials`, `count`, `parentNew` and `new` witness the block.
    ∃ (headed : BeaconState preset fork) (partials : Array Withdrawal) (count : ℕ)
      (parentNew new : List PendingPartialWithdrawal),
      -- The withdrawals of the block start from `headed`.
      withdrawalState (config := config) (checks := checks) s block = .ok headed ∧
      -- The state `headed` has the epoch of `s`.
      getCurrentEpoch headed = getCurrentEpoch s ∧
      -- Its queue is that of `s`, then `parentNew`.
      (headed.pendingPartialWithdrawals electra).data.toList =
        (s.pendingPartialWithdrawals electra).data.toList ++ parentNew ∧
      -- No entry of `parentNew` is withdrawable by the epoch of `s`.
      (∀ w ∈ parentNew, getCurrentEpoch s < w.withdrawableEpoch) ∧
      -- The read of the queue of `headed` pays `partials` and reads `count` entries.
      queueRead headed electra = .ok (partials, count) ∧
      -- The queue of `t` drops those entries, then has the entries `new` that operations append.
      (t.pendingPartialWithdrawals electra).data.toList =
        (headed.pendingPartialWithdrawals electra).data.toList.drop count ++ new ∧
      -- No entry of `new` is withdrawable by the epoch of `s`.
      ∀ w ∈ new, getCurrentEpoch s < w.withdrawableEpoch := by
  have bellatrix : .bellatrix ≤ fork := Nat.le_trans (by decide) electra
  obtain ⟨run, processed⟩ := processBlock_ok ok
  have slot := (frame_operationsInput (.of_run run.input)).slot
  have headedOk := run.input.headedOk
  have executedOk := run.input.executedOk bellatrix
  have revealedOk := run.input.revealedOk
  have stateOk :
      withdrawalState (config := config) (checks := checks) s block = .ok run.input.headed := by
    simp only [withdrawalState, run.input.parentedStepOk, bind, Except.bind, headedOk]
  -- The payload of the parent appends entries not yet withdrawable, and keeps the slot.
  obtain ⟨parentAppend, parentSlot⟩ :
      QueueAppend s run.input.parented ∧ run.input.parented.slot = s.slot := by
    by_cases gloas : .glamsterdam ≤ fork
    · have paidOk := run.input.parentedOk gloas
      exact ⟨parent_queueAppend paidOk, (frame_processParentExecutionPayload paidOk).slot⟩
    · rw [run.input.parentedBefore (Nat.lt_of_not_le gloas)]
      exact ⟨.of_same (PartialsSame.refl _), rfl⟩
  obtain ⟨parentNew, parentQueue, parentLate⟩ := parentAppend electra
  obtain ⟨_, _, headedEq⟩ := processBlockHeader_eq headedOk
  have headedQueue : (run.input.headed.pendingPartialWithdrawals electra).data.toList =
      (s.pendingPartialWithdrawals electra).data.toList ++ parentNew := by
    rw [headedEq]
    exact parentQueue
  have headedEpoch : getCurrentEpoch run.input.headed = getCurrentEpoch s := by
    rw [headedEq]
    simp only [getCurrentEpoch, parentSlot]
  -- The withdrawals read the queue by the fullness of the parent, and drop what they read.
  obtain ⟨partials, count, readOk, executedQueue⟩ : ∃ partials count,
      queueRead run.input.headed electra = .ok (partials, count) ∧
      (run.input.executed.pendingPartialWithdrawals electra).data.toList =
        (run.input.headed.pendingPartialWithdrawals electra).data.toList.drop count := by
    rcases blockExecution_departureQueues electra executedOk with
      ⟨full, expected, expectedOk, executedFrame⟩ | ⟨gloas, empty, executedFrame⟩
    · obtain ⟨prior, partials, start, next, partialsOk, read⟩ :=
        getExpectedWithdrawals_partials electra expectedOk
      refine ⟨partials, expected.processedPartialWithdrawalsCount.toNat, ?_, ?_⟩
      · unfold queueRead
        rcases read with ⟨early, rfl, rfl⟩ | ⟨gloas, count, builtOk⟩
        · simp only [show ¬ Fork.glamsterdam ≤ fork from Nat.not_le_of_lt early, ↓reduceDIte,
            partialsOk, bind, Except.bind, pure, Except.pure]
        · simp only [gloas, ↓reduceDIte, full gloas, ↓reduceIte, builtOk, partialsOk, bind,
            Except.bind, pure, Except.pure]
      · rw [← updatePendingPartialWithdrawals_toList run.input.headed electra]
        exact congrArg (·.2.2.2.2.toList) executedFrame
    · refine ⟨#[], 0, ?_, ?_⟩
      · simp only [queueRead, gloas, ↓reduceDIte, empty, Bool.false_eq_true, ↓reduceIte, pure,
          Except.pure]
      · rw [List.drop_zero]
        exact congrArg (·.2.2.2.2.toList) executedFrame
  -- The RANDAO reveal and the vote keep the queue.
  have votedQueue : run.input.result.pendingPartialWithdrawals electra =
      run.input.executed.pendingPartialWithdrawals electra := by
    obtain ⟨_, revealedEq⟩ := processRandao_eq revealedOk
    by_cases early : fork < .hegota
    · obtain ⟨-, -, votedEq⟩ := processEth1Data_eq (run.input.votedOk early)
      exact (congrArg (fun u => u.pendingPartialWithdrawals electra) votedEq).trans
        (by rw [revealedEq])
    · rw [StateBeforeOperationsRun.result, run.input.votedSkipped (Nat.le_of_not_lt early),
        revealedEq]
  obtain ⟨new, queue, late⟩ := operations_queueAppend run.operatedOk electra
  -- Before PQ the sync aggregate keeps the queue, and from PQ nothing runs in its place.
  have syncedQueue : t.pendingPartialWithdrawals electra =
      run.operated.pendingPartialWithdrawals electra := by
    rw [processed]
    exact run.syncedStep_of
      (fun a b => b.pendingPartialWithdrawals electra = a.pendingPartialWithdrawals electra)
      (fun _ => rfl) fun _ synced => by
        obtain ⟨_, syncedEq⟩ := processSyncAggregate_eq synced
        rw [syncedEq]
  refine ⟨run.input.headed, partials, count, parentNew, new, stateOk, headedEpoch, headedQueue,
    parentLate, readOk, ?_, ?_⟩
  · rw [syncedQueue, ← executedQueue, ← votedQueue]
    exact queue
  · simpa only [getCurrentEpoch, slot] using late

/-- The read of the queue pays from its first entries. -/
private theorem queueRead_ledger {fork : Fork} {state : BeaconState preset fork}
    -- The fork of `state` is Electra or later.
    {electra : .pectra ≤ fork} {partials : Array Withdrawal} {count : ℕ}
    -- From Electra, the read of the queue pays `partials` and reads `count` entries.
    (computed : queueRead state electra = .ok (partials, count)) :
    -- The read takes `count` entries, at most the length of the queue, and pays `pay`.
    ∃ pay : ℕ → ℕ, count ≤ (state.pendingPartialWithdrawals electra).data.toList.length ∧
      -- It pays nothing from the entries at or after `count`.
      (∀ k, count ≤ k → pay k = 0) ∧
      -- Each entry it reads is in the queue at its position.
      (∀ k < count, ∃ w, (state.pendingPartialWithdrawals electra).data.toList[k]? = some w ∧
        -- It pays that entry at most its amount.
        pay k ≤ w.amount.toNat ∧
        -- It pays an entry something only when it is withdrawable by the epoch of the state.
        (0 < pay k → w.withdrawableEpoch ≤ getCurrentEpoch state)) ∧
      -- Each validator gets what the pass pays its entries among those read.
      ∀ v, withdrawnFrom partials v = ∑ k ∈ (Finset.range count).filter (fun k =>
          (state.pendingPartialWithdrawals electra).data.toList[k]?.map (·.validatorIndex) =
            some v), pay k := by
  unfold queueRead at computed
  split at computed
  · split at computed
    · simp only [bind_ok_iff] at computed
      obtain ⟨⟨builders, index, _⟩, -, ⟨partials', next, count'⟩, read, same⟩ := computed
      simp only at same
      obtain ⟨rfl, rfl⟩ := same
      exact getPendingPartialWithdrawals_ledger read
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
      obtain ⟨rfl, rfl⟩ := computed
      exact ⟨fun _ => 0, Nat.zero_le _, fun _ _ => rfl,
        fun _ small => absurd small (Nat.not_lt_zero _), fun v => by simp [withdrawnFrom]⟩
  · simp only [bind_ok_iff] at computed
    obtain ⟨⟨partials', next, count'⟩, read, same⟩ := computed
    simp only at same
    obtain ⟨rfl, rfl⟩ := same
    exact getPendingPartialWithdrawals_ledger read

private theorem sum_filter_map_eq_sum_range {α : Type} (p : α → Bool) (f : α → ℕ) :
    ∀ l : List α, ((l.filter p).map f).sum =
      ∑ j ∈ Finset.range l.length, ((l[j]?.filter p).map f).getD 0
  | [] => by simp
  | a :: l => by
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
      ← sum_filter_map_eq_sum_range p f l]
    cases passes : p a
    · simp [passes, Option.filter_some]
    · simp [passes, Option.filter_some]
      omega


/-- What the queued partial withdrawals of one step pay a validator. -/
private def stepQueuePaid {x y : ForkedBeaconState preset} :
    Step config checks x y → ValidatorIndex → ℕ
  | .block (before := before) _ signed _ _, v =>
    blockQueuePaid (config := config) (checks := checks) before signed.message v
  | .slot _, _ => 0

/-- What the queued partial withdrawals of a run pay a validator. -/
private def runQueuePaid {x : ForkedBeaconState preset} :
    {y : ForkedBeaconState preset} → Run config checks x y → ValidatorIndex → ℕ
  | _, .nil, _ => 0
  | _, .snoc pre step, v => runQueuePaid pre v + stepQueuePaid step v

/-- Inside one epoch from Electra, the queue at the end of a run is a ledger less a prefix. -/
private theorem run_partialLedger {x y : ForkedBeaconState preset}
    -- The run `tail` goes from `x` to `y`.
    (tail : Run config checks x y)
    -- The run stays in the epoch of `x`.
    (same : getCurrentEpoch y.state = getCurrentEpoch x.state)
    -- The state `x` is at Electra or later.
    (electra : .pectra ≤ x.fork) :
    -- The rest holds whenever `y` is at Electra or later.
    ∀ electra' : .pectra ≤ y.fork,
    -- Some entries `appended`, a count `consumed` and payments `paid` per position exist.
    ∃ (appended : List PendingPartialWithdrawal) (consumed : ℕ) (paid : ℕ → ℕ),
      -- The ledger is the queue of `x`, then the appended entries.
      let ledger := (x.state.pendingPartialWithdrawals electra).data.toList ++ appended
      -- The run consumes at most the length of the ledger.
      consumed ≤ ledger.length ∧
      -- The queue of `y` is the ledger less its first `consumed` entries.
      (y.state.pendingPartialWithdrawals electra').data.toList = ledger.drop consumed ∧
      -- Each appended entry is not yet withdrawable in the epoch of `x`.
      (∀ a ∈ appended, getCurrentEpoch x.state < a.withdrawableEpoch) ∧
      -- The run pays each validator only from the consumed prefix.
      (∀ j, consumed ≤ j → paid j = 0) ∧
      -- Each consumed position holds an entry, and the run pays at most its amount.
      (∀ j < consumed, ∃ w, ledger[j]? = some w ∧ paid j ≤ w.amount.toNat ∧
        -- The run pays an entry something only if it is withdrawable at or before the epoch of `x`.
        (0 < paid j → w.withdrawableEpoch ≤ getCurrentEpoch x.state)) ∧
      -- Each validator gets what the run pays its entries among those consumed.
      ∀ v, runQueuePaid tail v = ∑ j ∈ (Finset.range consumed).filter
        (fun j => ledger[j]?.map (·.validatorIndex) = some v), paid j := by
  refine Run.induction_of_same_epoch
    (motive := fun w r => getCurrentEpoch w.state = getCurrentEpoch x.state →
      ∀ electra' : .pectra ≤ w.fork,
      ∃ (appended : List PendingPartialWithdrawal) (consumed : ℕ) (paid : ℕ → ℕ),
        let ledger := (x.state.pendingPartialWithdrawals electra).data.toList ++ appended
        consumed ≤ ledger.length ∧
        (w.state.pendingPartialWithdrawals electra').data.toList = ledger.drop consumed ∧
        (∀ a ∈ appended, getCurrentEpoch x.state < a.withdrawableEpoch) ∧
        (∀ j, consumed ≤ j → paid j = 0) ∧
        (∀ j < consumed, ∃ w, ledger[j]? = some w ∧ paid j ≤ w.amount.toNat ∧
          (0 < paid j → w.withdrawableEpoch ≤ getCurrentEpoch x.state)) ∧
        ∀ v, runQueuePaid r v = ∑ j ∈ (Finset.range consumed).filter
          (fun j => ledger[j]?.map (·.validatorIndex) = some v), paid j)
    ?_ ?_ ?_ tail same same
  · intro _ _
    refine ⟨[], 0, fun _ => 0, ?_⟩
    simp [runQueuePaid]
  · intro f s t engine signed due ok pre ih epochT electraT
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    have processed := blockRun.processedOk
    have epochS : getCurrentEpoch s = getCurrentEpoch x.state := by
      rw [← epochT]
      simp only [getCurrentEpoch, processBlock_slot processed]
    obtain ⟨appended, consumed, paid, bounded, queue, charged, beyond, entries, sums⟩ :=
      ih epochS electraT
    obtain ⟨headed, partials, count, parentNew, new, stateOk, headedEpoch, extendedQueue,
      parentLate, readOk, stepQueue, late⟩ := block_partialLedger electraT processed
    obtain ⟨pay, counted, stepBeyond, stepEntries, stepSums⟩ := queueRead_ledger readOk
    have paidBlock : ∀ v, stepQueuePaid (Step.block engine signed due ok) v =
        withdrawnFrom partials v := by
      intro v
      simp only [stepQueuePaid, blockQueuePaid, electraT, ↓reduceDIte, stateOk, queuePaidAt,
        readOk, Except.map, Except.toOption, Option.getD_some]
    rw [headedEpoch] at stepEntries
    generalize ledgerDef : (x.state.pendingPartialWithdrawals electra).data.toList ++
      appended = ledger at bounded queue entries sums
    -- The entries that the parent appends extend the ledger, after the consumed prefix.
    have queueL : (headed.pendingPartialWithdrawals electraT).data.toList =
        (ledger ++ parentNew).drop consumed := by
      rw [extendedQueue, queue, List.drop_append_of_le_length bounded]
    have boundedL : consumed ≤ (ledger ++ parentNew).length := by
      rw [List.length_append]
      omega
    have entriesL : ∀ j < consumed, ∃ w, (ledger ++ parentNew)[j]? = some w ∧
        paid j ≤ w.amount.toNat ∧
          (0 < paid j → w.withdrawableEpoch ≤ getCurrentEpoch x.state) := by
      intro j small
      obtain ⟨w, found, rest⟩ := entries j small
      exact ⟨w, (List.getElem?_append_left (by omega)).trans found, rest⟩
    have sumsL : ∀ v, runQueuePaid pre v = ∑ j ∈ Finset.range consumed,
        if (ledger ++ parentNew)[j]?.map (·.validatorIndex) = some v then paid j else 0 := by
      intro v
      rw [sums v, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j member => ?_
      rw [List.getElem?_append_left (by have := Finset.mem_range.mp member; omega)]
    have extended : (x.state.pendingPartialWithdrawals electra).data.toList ++
        (appended ++ parentNew ++ new) = ledger ++ parentNew ++ new := by
      rw [← ledgerDef]
      simp only [List.append_assoc]
    clear entries sums queue
    generalize ledgerL : ledger ++ parentNew = L at queueL boundedL entriesL sumsL extended
    have middleLength : (headed.pendingPartialWithdrawals electraT).data.toList.length =
        L.length - consumed := by rw [queueL, List.length_drop]
    have within : consumed + count ≤ L.length := by omega
    refine ⟨appended ++ parentNew ++ new, consumed + count,
      fun j => if j < consumed then paid j else pay (j - consumed), ?_⟩
    have prefixAt : ∀ j < L.length, (L ++ new)[j]? = L[j]? :=
      fun j small => List.getElem?_append_left small
    intro ledger'
    simp only [ledger', extended]
    refine ⟨by simp only [List.length_append]; omega, ?_, ?_, ?_, ?_, ?_⟩
    · rw [stepQueue, queueL, List.drop_drop, List.drop_append_of_le_length within]
    · intro a member
      rcases List.mem_append.mp member with member | member
      · rcases List.mem_append.mp member with member | member
        · exact charged a member
        · exact epochS ▸ parentLate a member
      · exact epochS ▸ late a member
    · intro j large
      have notOld : ¬ j < consumed := by omega
      simp only [notOld, ↓reduceIte]
      exact stepBeyond _ (by omega)
    · intro j small
      by_cases old : j < consumed
      · obtain ⟨w, found, bound, due⟩ := entriesL j old
        refine ⟨w, (prefixAt j (by omega)).trans found, by simpa [old] using bound, ?_⟩
        intro positive
        simp only [old, ↓reduceIte] at positive
        exact due positive
      · obtain ⟨w, found, bound, due⟩ := stepEntries (j - consumed) (by omega)
        refine ⟨w, ?_, by simpa [old] using bound, ?_⟩
        · rw [prefixAt j (by omega), ← found, queueL, List.getElem?_drop]
          congr 1
          omega
        · intro positive
          simp only [old, ↓reduceIte] at positive
          exact epochS ▸ due positive
    · intro v
      simp only [runQueuePaid, sumsL v, paidBlock v, stepSums v, Finset.sum_filter,
        Finset.sum_range_add]
      congr 1
      · refine Finset.sum_congr rfl fun j member => ?_
        have small := Finset.mem_range.mp member
        simp [small, prefixAt j (by omega)]
      · refine Finset.sum_congr rfl fun k member => ?_
        have small := Finset.mem_range.mp member
        rw [prefixAt (consumed + k) (by omega), queueL, List.getElem?_drop]
        simp
  · intro middle last cached next pre ok lastEq cachedOk epochNext ih epochLast electraLast
    subst lastEq
    have epochMiddle : getCurrentEpoch middle.state = getCurrentEpoch x.state :=
      epochNext.symm.trans epochLast
    obtain ⟨appended, consumed, paid, bounded, queue, charged, beyond, entries, sums⟩ :=
      ih epochMiddle electraLast
    obtain ⟨_, cachedEq⟩ := processSlot_ok cachedOk
    refine ⟨appended, consumed, paid, bounded, ?_, charged, beyond, entries, fun v => ?_⟩
    · rw [← queue, cachedEq]
    · simp only [runQueuePaid, stepQueuePaid, Nat.add_zero]
      exact sums v

/-- Inside one epoch from Electra, a run pays a validator from the queue at most its entries. -/
private theorem runQueuePaid_le {x y : ForkedBeaconState preset}
    -- The run `tail` goes from `x` to `y`.
    (tail : Run config checks x y)
    -- The run stays in the epoch of `x`.
    (same : getCurrentEpoch y.state = getCurrentEpoch x.state)
    -- The state `x` is at Electra or later.
    (electra : .pectra ≤ x.fork)
    -- The state `y` is at Electra or later, and `v` is a validator index.
    (electra' : .pectra ≤ y.fork) (v : ValidatorIndex) :
    -- The queue pays `v` along the run at most a sum over the first queue of the run.
    runQueuePaid tail v ≤
      -- The sum is of the entries of `v` withdrawable by the epoch of `x`.
      (((x.state.pendingPartialWithdrawals electra).data.toList.filter fun w =>
        w.validatorIndex.toNat = v.toNat ∧ w.withdrawableEpoch ≤ getCurrentEpoch x.state).map
          (·.amount.toNat)).sum := by
  obtain ⟨appended, consumed, paid, -, -, charged, -, entries, sums⟩ :=
    run_partialLedger tail same electra electra'
  generalize getCurrentEpoch x.state = epoch at *
  generalize queueDef : (x.state.pendingPartialWithdrawals electra).data.toList = queue at *
  let due (j : ℕ) := ((queue[j]?.filter fun w =>
    w.validatorIndex.toNat = v.toNat ∧ w.withdrawableEpoch ≤ epoch).map (·.amount.toNat)).getD 0
  have bound : ∀ j ∈ Finset.range consumed,
      (if (queue ++ appended)[j]?.map (·.validatorIndex) = some v then paid j else 0) ≤
        if j < queue.length then due j else 0 := by
    intro j member
    obtain ⟨w, found, cap, paidDue⟩ := entries j (Finset.mem_range.mp member)
    by_cases positive : 0 < paid j
    swap
    · have zero : paid j = 0 := by omega
      simp [zero]
    have withdrawable := paidDue positive
    by_cases old : j < queue.length
    · have read : queue[j]? = some w := by rwa [List.getElem?_append_left old] at found
      simp only [found, read, Option.map_some, Option.some.injEq, old, ↓reduceIte, due,
        Option.filter_some]
      by_cases named : w.validatorIndex = v
      · simp [named, withdrawable, cap]
      · simp [named]
    · exfalso
      rw [List.getElem?_append_right (by omega)] at found
      have late := charged w (List.mem_of_getElem? found)
      exact absurd withdrawable (UInt64.not_le.mpr late)
  rw [sums v, Finset.sum_filter, sum_filter_map_eq_sum_range]
  calc _ ≤ ∑ j ∈ Finset.range consumed, if j < queue.length then due j else 0 :=
      Finset.sum_le_sum bound
    _ ≤ ∑ j ∈ Finset.range queue.length, due j := by
      rw [← Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (by intro j member; exact Finset.mem_range.mpr (Finset.mem_filter.mp member).2)
        (by intros; exact Nat.zero_le _)

/-- From Electra, the read of the queue pays at most the partial withdrawals of one sweep. -/
private theorem queueRead_size {f : Fork} {s : BeaconState preset f} {electra : .pectra ≤ f}
    {partials : Array Withdrawal} {count : ℕ}
    (computed : queueRead s electra = .ok (partials, count)) :
    partials.size ≤ preset.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat := by
  unfold queueRead at computed
  split at computed
  · split at computed
    · simp only [bind_ok_iff] at computed
      obtain ⟨⟨builders, index, _⟩, -, ⟨partials', next, count'⟩, read, same⟩ := computed
      simp only at same
      obtain ⟨rfl, rfl⟩ := same
      exact getPendingPartialWithdrawals_size_le read
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
      obtain ⟨rfl, rfl⟩ := computed
      exact Nat.zero_le _
  · simp only [bind_ok_iff] at computed
    obtain ⟨⟨partials', next, count'⟩, read, same⟩ := computed
    simp only at same
    obtain ⟨rfl, rfl⟩ := same
    exact getPendingPartialWithdrawals_size_le read

/-- The queued partial withdrawals of one block pay at most the validators that one sweep may pay.
-/
private theorem blockQueuePaid_support {fork : Fork} (before : BeaconState preset fork)
    (block : BeaconBlock preset fork) :
    ∃ indices : Finset ValidatorIndex,
      indices.card ≤ preset.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat ∧
      ∀ v, blockQueuePaid (config := config) (checks := checks) before block v ≠ 0 →
        v ∈ indices := by
  by_cases electra : .pectra ≤ fork
  · cases stateOk : withdrawalState (config := config) (checks := checks) before block with
    | error =>
      exact ⟨∅, by simp, fun v paid => by
        simp [blockQueuePaid, electra, stateOk, Except.map, Except.toOption] at paid⟩
    | ok headed =>
      cases readOk : queueRead headed electra with
      | error =>
        exact ⟨∅, by simp, fun v paid => by
          simp [blockQueuePaid, electra, stateOk, queuePaidAt, readOk, Except.map,
            Except.toOption] at paid⟩
      | ok result =>
        obtain ⟨partials, count⟩ := result
        refine ⟨(partials.toList.map (·.validatorIndex)).toFinset, ?_, fun v paid => ?_⟩
        · refine (List.toFinset_card_le _).trans ?_
          simp only [List.length_map, Array.length_toList]
          exact queueRead_size readOk
        · simp only [blockQueuePaid, electra, dite_true, stateOk, queuePaidAt, readOk,
            Except.map, Except.toOption, Option.getD_some, withdrawnFrom] at paid
          obtain ⟨amount, inside, positive⟩ := List.exists_mem_ne_zero_of_sum_ne_zero paid
          obtain ⟨w, kept, rfl⟩ := List.mem_map.mp inside
          obtain ⟨present, named⟩ := List.mem_filter.mp kept
          exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨w, present, by simpa using named⟩)
  · exact ⟨∅, by simp, fun v paid => by simp [blockQueuePaid, electra] at paid⟩

/-- Inside one epoch, take a run with at most one block.

From the queue, it pays at most as many validators as one sweep may pay.

A run without blocks pays nothing from the queue. -/
private theorem owed_card {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (same : getCurrentEpoch y.state = getCurrentEpoch x.state)
    (single : run.blockCount ≤ 1) :
    (∃ owed : Finset ValidatorIndex,
      owed.card ≤ preset.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat ∧
      ∀ v, runQueuePaid run v ≠ 0 → v ∈ owed) ∧
    (run.blockCount = 0 → ∀ v, runQueuePaid run v = 0) := by
  refine Run.induction_of_same_epoch
    (motive := fun _ r => r.blockCount ≤ 1 →
      (∃ owed : Finset ValidatorIndex,
        owed.card ≤ preset.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat ∧
        ∀ v, runQueuePaid r v ≠ 0 → v ∈ owed) ∧
      (r.blockCount = 0 → ∀ v, runQueuePaid r v = 0))
    ?_ ?_ ?_ run same single
  · exact fun _ => ⟨⟨∅, by simp, fun v paid => by simp [runQueuePaid] at paid⟩,
      fun _ _ => rfl⟩
  · intro f s t engine signed due ok pre ih count
    have none : pre.blockCount = 0 := by simp [Run.blockCount] at count; omega
    have zero := (ih (by omega)).2 none
    obtain ⟨indices, card, covers⟩ := blockQueuePaid_support s signed.message
    refine ⟨⟨indices, card, fun v paid => covers v ?_⟩, fun blocks => by
      simp [Run.blockCount] at blocks⟩
    simpa [runQueuePaid, zero v, stepQueuePaid] using paid
  · intro _ _ _ _ pre ok _ _ _ ih count
    obtain ⟨⟨owed, card, covers⟩, zero⟩ := ih (by simpa [Run.blockCount] using count)
    refine ⟨⟨owed, card, fun v paid => covers v (by
      simpa [runQueuePaid, stepQueuePaid] using paid)⟩, fun none v => ?_⟩
    simpa [runQueuePaid, stepQueuePaid] using zero (by simpa [Run.blockCount] using none) v

/-! ## The floor of a balance over the blocks of one epoch -/

/-- Inside one epoch, a run lowers a balance below a floor by at most a sum. -/
private theorem run_floor {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    -- The registry of `y` is within its limit.
    (within : y.state.RegistryWithinLimit)
    -- The run stays in the epoch of `x`.
    (same : getCurrentEpoch y.state = getCurrentEpoch x.state)
    -- The validator index is `v`, the reference is `EB` and the sync amount is `S`.
    {v : ValidatorIndex} {EB S : ℕ}
    -- In `y`, the validator `v` is not slashed.
    (unslashed : ∀ w, y.state.validators.data[v.toNat]? = some w → w.slashed = false)
    -- Assume each block of the run keeps the floor of `v`, with the sync amount `S`.
    (step : ∀ {f : Fork} {s t : BeaconState preset f} {engine : ExecutionEngine preset f}
      {signed : SignedBeaconBlock preset f},
      -- The block `signed` takes `s` to `t`.
      applySignedBlock config checks engine s signed true = .ok t →
      -- Runs reach `s` and `t` from `x`, and the registry of `t` is within its limit.
      Run config checks x ⟨f, s⟩ → Run config checks x ⟨f, t⟩ → t.RegistryWithinLimit →
      -- The state `s` is in the epoch of `x`.
      getCurrentEpoch s = getCurrentEpoch x.state →
      -- In `t`, the validator `v` is not slashed.
      (∀ w, t.validators.data[v.toNat]? = some w → w.slashed = false) →
      -- The lesser of its balance in `s` and `EB` is at most its balance in `t`, plus `S`.
      min (actualBalanceAt ⟨f, s⟩ v.toNat) EB ≤ actualBalanceAt ⟨f, t⟩ v.toNat + S +
        -- The bound also adds the queued payments of the block, up to a cap.
        min (blockQueuePaid (config := config) (checks := checks) s signed.message v)
          -- The cap is `EB` above the activation balance.
          (EB - preset.MIN_ACTIVATION_BALANCE.toNat)) :
    -- The lesser of the balance of `v` in `x` and `EB` is at most its balance in `y` plus a sum.
    ∃ extra : ℕ, min (actualBalanceAt x v.toNat) EB ≤
        -- The sum adds `S` for each block and an amount `extra` of queued payments.
        actualBalanceAt y v.toNat + tail.blockCount * S + extra ∧
      -- The amount `extra` is at most what the queue pays `v` along the run.
      extra ≤ runQueuePaid tail v ∧
      -- With at most one block, the queued payments count only up to a cap.
      (tail.blockCount ≤ 1 →
        -- That cap is the reference `EB` above the activation balance.
        extra ≤ min (runQueuePaid tail v) (EB - preset.MIN_ACTIVATION_BALANCE.toNat)) := by
  refine Run.induction_of_same_epoch
    (motive := fun w r => w.state.RegistryWithinLimit →
      getCurrentEpoch w.state = getCurrentEpoch x.state →
      (∀ u, w.state.validators.data[v.toNat]? = some u → u.slashed = false) →
      ∃ extra : ℕ, min (actualBalanceAt x v.toNat) EB ≤
          actualBalanceAt w v.toNat + r.blockCount * S + extra ∧
        extra ≤ runQueuePaid r v ∧
        (r.blockCount ≤ 1 →
          extra ≤ min (runQueuePaid r v) (EB - preset.MIN_ACTIVATION_BALANCE.toNat)))
    ?_ ?_ ?_ tail same within same unslashed
  · intro _ _ _
    exact ⟨0, by simp [Run.blockCount], Nat.zero_le _, fun _ => Nat.zero_le _⟩
  · intro f s t engine signed due ok pre ih withinT epochT clearT
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    have processed := blockRun.processedOk
    have epochS : getCurrentEpoch s = getCurrentEpoch x.state := by
      rw [← epochT]
      simp only [getCurrentEpoch, processBlock_slot processed]
    have clearS := unslashed_before (Step.block engine signed due ok).slashedPersistence clearT
    have withinS : s.RegistryWithinLimit :=
      Nat.le_trans (registryLifecycle_processBlock processed).size_le withinT
    obtain ⟨extra, floor, paid, single⟩ := ih withinS epochS clearS
    have blockFloor := step ok pre (pre.snoc (.block engine signed due ok)) withinT epochS clearT
    refine ⟨extra + min (blockQueuePaid (config := config) (checks := checks) s signed.message v)
      (EB - preset.MIN_ACTIVATION_BALANCE.toNat), ?_, ?_, ?_⟩
    · simp only [Run.blockCount, Nat.add_mul, Nat.one_mul]
      omega
    · simp only [runQueuePaid, stepQueuePaid]
      have := Nat.min_le_left
        (blockQueuePaid (config := config) (checks := checks) s signed.message v)
        (EB - preset.MIN_ACTIVATION_BALANCE.toNat)
      omega
    · intro count
      simp only [Run.blockCount] at count
      have none : pre.blockCount = 0 := by omega
      have zero := (owed_card pre epochS (by omega)).2 none v
      have extraZero : extra = 0 := by
        have := single (by omega)
        rw [zero] at this
        omega
      simp only [runQueuePaid, stepQueuePaid, zero, Nat.zero_add, extraZero]
      exact Nat.le_refl _
  · intro middle last cached next pre ok lastEq cachedOk epochNext ih withinLast epochLast
      clearLast
    have clearMiddle := unslashed_before (Step.slot ok).slashedPersistence clearLast
    have withinMiddle : middle.state.RegistryWithinLimit :=
      Nat.le_trans (Run.nil.snoc (.slot ok)).validators_size_le withinLast
    subst lastEq
    obtain ⟨extra, floor, paid, single⟩ :=
      ih withinMiddle (epochNext.symm.trans epochLast) clearMiddle
    obtain ⟨_, cachedEq⟩ := processSlot_ok cachedOk
    refine ⟨extra, ?_, ?_, ?_⟩
    · simpa [Run.blockCount, actualBalanceAt, cachedEq] using floor
    · simpa [runQueuePaid, stepQueuePaid] using paid
    · intro count
      simpa [runQueuePaid, stepQueuePaid] using single (by simpa [Run.blockCount] using count)

/-! ## What every reachable state keeps -/

/-- Every state of a run from genesis keeps the invariant of the transition. -/
private theorem reach_invariant {g x : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) (run : Run config checks g x) :
    Invariant x.state :=
  run.invariant genesis.invariant

/-- Justification and finalization keep the registry, the balances, the slot and the scores. -/
private theorem justification_same {f : Fork} {s t : BeaconState preset f}
    (ok : processJustificationAndFinalization config s = .ok t) :
    t.validators = s.validators ∧ t.balances = s.balances ∧ t.slot = s.slot ∧
      t.inactivityScores = s.inactivityScores := by
  obtain rfl | ⟨_, _, _, weighed⟩ := processJustificationAndFinalization_ok ok
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · have rest := weighJustificationAndFinalization_frame weighed
    exact ⟨by rw [← rest], by rw [← rest], by rw [← rest], by rw [← rest]⟩

/-- Inside one epoch, a run keeps each inactivity score of its first state. -/
private theorem scores_of_same_epoch {x y : ForkedBeaconState preset}
    (tail : Run config checks x y)
    (same : getCurrentEpoch y.state = getCurrentEpoch x.state) {i : ℕ}
    (inside : i < x.state.validators.data.size) (ax : .altair ≤ x.fork) (ay : .altair ≤ y.fork) :
    (y.state.inactivityScores ay).data[i]? = (x.state.inactivityScores ax).data[i]? :=
  Run.induction_of_same_epoch
    (motive := fun w _ => ∀ aw : .altair ≤ w.fork,
      (w.state.inactivityScores aw).data[i]? = (x.state.inactivityScores ax).data[i]?)
    (fun _ => rfl)
    (fun _ _ _ ok pre ih aw => by
      have grows := Nat.lt_of_lt_of_le inside pre.validators_size_le
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      rw [scoreKept_processBlock blockRun.processedOk grows aw]
      exact ih aw)
    (fun _ _ lastEq cachedOk _ ih aw => by
      subst lastEq
      obtain ⟨_, cachedEq⟩ := processSlot_ok cachedOk
      subst cachedEq
      exact ih aw)
    tail same ay

/-- Inside one epoch, a run keeps the finalized checkpoint of its first state. -/
private theorem finalized_of_same_epoch {x y : ForkedBeaconState preset}
    (tail : Run config checks x y)
    (same : getCurrentEpoch y.state = getCurrentEpoch x.state) :
    y.state.finalizedCheckpoint = x.state.finalizedCheckpoint :=
  Run.induction_of_same_epoch
    (motive := fun w _ => w.state.finalizedCheckpoint = x.state.finalizedCheckpoint)
    rfl
    (fun _ _ _ ok _ ih => by
      obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
      exact (frame_processBlock run.processedOk).finalized.trans ih)
    (fun _ _ lastEq cachedOk _ ih => by
      subst lastEq
      obtain ⟨_, cachedEq⟩ := processSlot_ok cachedOk
      subst cachedEq
      exact ih)
    tail same

/-- Before Electra, a run inside one epoch pays nothing from a queue of partial withdrawals. -/
private theorem runQueuePaid_of_lt_electra {x y : ForkedBeaconState preset}
    (tail : Run config checks x y)
    (same : getCurrentEpoch y.state = getCurrentEpoch x.state) (early : ¬ .pectra ≤ y.fork)
    (v : ValidatorIndex) : runQueuePaid tail v = 0 :=
  Run.induction_of_same_epoch
    (motive := fun w r => ¬ .pectra ≤ w.fork → runQueuePaid r v = 0)
    (fun _ => rfl)
    (fun _ _ _ _ _ ih early => by
      simp only [runQueuePaid, stepQueuePaid, blockQueuePaid, early, ↓reduceDIte, Nat.add_zero]
      exact ih early)
    (fun _ _ lastEq _ _ ih early => by
      subst lastEq
      simp only [runQueuePaid, stepQueuePaid, Nat.add_zero]
      exact ih early)
    tail same early

/-- Before Altair, the rewards pass lowers a balance by at most three base rewards and a charge. -/
private theorem rewards_fall_of_lt_altair {f : Fork} {s after : BeaconState preset f}
    -- The fork is before Altair.
    (before : f < .altair)
    -- The registry of `s` is within its limit.
    (within : s.RegistryWithinLimit)
    -- The rewards pass takes `s` to `after`.
    (computed : processRewardsAndPenalties config s = .ok after)
    -- A position `j` of the registry.
    (j : ℕ) (inside : j < s.validators.data.size)
    -- The bound `base` is at least each base reward that reads successfully at `j`.
    {base : ℕ} (based : ∀ total reward, getTotalActiveBalance s = .ok total →
      getBaseReward s total j.toUInt64 = .ok reward → reward.toNat ≤ base) :
    -- The balance at `j` falls by at most three times `base` and a charge.
    ∃ charge : ℕ, ((s.balances.data[j]?).map (·.toNat)).getD 0 ≤
        ((after.balances.data[j]?).map (·.toNat)).getD 0 + 3 * base + charge ∧
      -- The charge is zero, or the finality delay of `s` reads as `delay`.
      (charge = 0 ∨ ∃ delay, getFinalityDelay s = .ok delay ∧
        -- The delay is above the least delay of an inactivity leak.
        preset.MIN_EPOCHS_TO_INACTIVITY_PENALTY < delay ∧
        -- The charge is at most four times `base` plus a share of the effective balance.
        charge ≤ 4 * base + s.validators.data[j].effectiveBalance.toNat * delay.toNat /
          -- That share is the effective balance times the delay over the penalty quotient.
          (parameters preset f).INACTIVITY_PENALTY_QUOTIENT.toNat) := by
  by_cases genesis : getCurrentEpoch s = GENESIS_EPOCH
  · rw [processRewardsAndPenalties_genesis config genesis] at computed
    cases computed
    exact ⟨0, by omega, .inl rfl⟩
  obtain ⟨rewards, penalties, deltasOk, each⟩ :=
    processRewardsAndPenalties_balances_of_lt_altair before genesis computed
  obtain ⟨balance, found, -, afterRead⟩ := (each j).1 inside
  obtain ⟨⟨sourceRewards, sourcePenalties⟩, ⟨targetRewards, targetPenalties⟩,
    ⟨headRewards, headPenalties⟩, inclusion, ⟨inactivityRewards, inactivityPenalties⟩, sourceOk,
    targetOk, headOk, inclusionOk, inactivityOk, sums⟩ := getAttestationDeltas_getD before deltasOk
  have penaltySum := (sums j inside).2
  dsimp only at penaltySum
  -- Each kind of vote charges at most one base reward.
  have component : ∀ {attestations : Array (PendingAttestation preset)}
      {rewards penalties : Array Gwei},
      getAttestationComponentDeltas config s attestations = .ok { rewards, penalties } →
      (penalties.getD j 0).toNat ≤ base := by
    intro attestations rewards penalties ok
    obtain ⟨total, attesters, attesting, totalOk, -, -, facts⟩ :=
      getAttestationComponentDeltas_getD within.indexable ok
    obtain ⟨eligible, -, no, yes⟩ := facts j inside
    cases eligible with
    | false => simp [(no rfl).2]
    | true =>
      obtain ⟨reward, rewardOk, present, absent⟩ := yes rfl
      by_cases member : j.toUInt64 ∈ attesters
      · obtain ⟨-, -, -, zero⟩ := present member
        simp [zero]
      · rw [(absent member).2]
        exact based total reward totalOk rewardOk
  have sourceLe : (sourcePenalties.getD j 0).toNat ≤ base := by
    simp only [getSourceDeltas, bind_ok_iff] at sourceOk
    obtain ⟨_, _, ok⟩ := sourceOk
    exact component ok
  have targetLe : (targetPenalties.getD j 0).toNat ≤ base := by
    simp only [getTargetDeltas, bind_ok_iff] at targetOk
    obtain ⟨_, _, ok⟩ := targetOk
    exact component ok
  have headLe : (headPenalties.getD j 0).toNat ≤ base := by
    simp only [getHeadDeltas, bind_ok_iff] at headOk
    obtain ⟨_, _, ok⟩ := headOk
    exact component ok
  -- The balance after the pass is the old balance plus the reward, less the penalty.
  have afterValue : ((after.balances.data[j]?).map (·.toNat)).getD 0 =
      (balance + rewards.getD j 0).toNat - (penalties.getD j 0).toNat := by
    simp [afterRead, toNat_saturatingSub]
  have raised : balance.toNat ≤ (balance + rewards.getD j 0).toNat := by
    have fits := ((each j).1 inside)
    obtain ⟨balance', found', fits', -⟩ := fits
    rw [found, Option.some.injEq] at found'
    subst balance'
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt fits']
    omega
  have before' : ((s.balances.data[j]?).map (·.toNat)).getD 0 = balance.toNat := by
    simp [found]
  refine ⟨(inactivityPenalties.getD j 0).toNat, ?_, ?_⟩
  · rw [before', afterValue]
    omega
  -- The inactivity penalty is zero outside a leak.
  obtain ⟨-, leak, leakOk, calm, leaking⟩ :=
    getInactivityPenaltyDeltas_getD_of_lt_altair before within.indexable inactivityOk
  cases leak with
  | false => exact .inl (by rw [calm rfl j]; rfl)
  | true =>
    obtain ⟨attestations, attesters, total, delay, -, -, totalOk, delayOk, entries⟩ := leaking rfl
    obtain ⟨eligible, -, no, yes⟩ := entries j inside
    cases eligible with
    | false => exact .inl (by rw [no rfl]; rfl)
    | true =>
      obtain ⟨reward, rewardOk, value⟩ := yes rfl
      have rewardLe := based total reward totalOk rewardOk
      have long : preset.MIN_EPOCHS_TO_INACTIVITY_PENALTY < delay := by
        simp only [isInInactivityLeak, delayOk, bind, Except.bind, pure, Except.pure,
          Except.ok.injEq, decide_eq_true_eq] at leakOk
        exact leakOk
      refine .inr ⟨delay, delayOk, long, ?_⟩
      have four : BASE_REWARDS_PER_EPOCH.toNat = 4 := rfl
      rw [value, four]
      have fewer : 4 * reward.toNat - reward.toNat / preset.PROPOSER_REWARD_QUOTIENT.toNat ≤
          4 * base := (Nat.sub_le _ _).trans (Nat.mul_le_mul_left 4 rewardLe)
      by_cases member : j.toUInt64 ∈ attesters
      · simp only [member, ↓reduceIte, Nat.add_zero]
        exact fewer.trans (Nat.le_add_right _ _)
      · simp only [member, ↓reduceIte]
        exact Nat.add_le_add_right fewer _

/-- The arithmetic that closes the fall of a credited voter. -/
private theorem fall_credit_arith {EB after gRewarded gTrue gSub gLow c credit q down inc nS : ℕ}
    (fallZ : EB ≤ after + gRewarded) (gapTrue : gRewarded ≤ gTrue) (one : gTrue ≤ gSub)
    (two : gSub ≤ gLow + c + inc + down - 1) (hc : min credit (down + q + nS) = c) :
    EB - after ≤ gLow + (inc + 2 * down + nS + min credit q) := by
  omega

/-! ## The fall of a voter -/

/-- The fall of the effective balance of a voter that is never slashed, over the end of an epoch. -/
theorem effectiveFall_le
    -- The runs below pass through the states `g`, `R`, `T`, `P` and `y`.
    {g R T P y : ForkedBeaconState preset}
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- A run reaches `R` from `g`, and the epoch starts at `R`, right after its epoch transition.
    (history : Run config checks g R)
    -- A boundary run leads from `R` to `T`, the block state of the target.
    (boundary : Run config checks R T)
    -- One branch leads from `T` to the call's state `P`.
    (tailP : Run config checks T P)
    -- Another branch leads from `T` to `y`.
    (tailS : Run config checks T y)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The increment is positive and at most the upward band.
    (bands : preset.IncrementWithinUpwardBand)
    -- The withdrawability delay is at least one epoch.
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The hysteresis holds at `R`.
    (hysteresis : Hysteresis R.state)
    -- The registry at `y` is within its limit.
    (within : y.state.RegistryWithinLimit)
    -- The state `T` is in the epoch of `R`.
    (boundaryEpoch : getCurrentEpoch T.state = getCurrentEpoch R.state)
    -- The state `P` is in the epoch of `R`, so the call is inside the epoch.
    (callEpoch : getCurrentEpoch P.state = getCurrentEpoch R.state)
    -- The state `y` is in the epoch after that of `R`.
    (next : (getCurrentEpoch y.state).toNat = (getCurrentEpoch R.state).toNat + 1)
    -- The boundary run has at most one block.
    (single : boundary.blockCount ≤ 1)
    -- The block count of the boundary run plus `m` is at most `n`.
    {m n : ℕ} (counted : boundary.blockCount + m ≤ n)
    -- The function `credit` gives each validator a credit.
    (credit : ValidatorIndex → ℕ)
    -- The epoch is before PQ, whose upgrade lowers the exit epochs of unregistered validators.
    (early : P.fork < .pq) :
    -- Every read is at `P`, except the queue of partial withdrawals, which is read at `T`.
    let state := P.state
    -- The epoch is the current epoch of `P`.
    let epoch := getCurrentEpoch state
    -- The increment is `EFFECTIVE_BALANCE_INCREMENT`.
    let inc := preset.EFFECTIVE_BALANCE_INCREMENT.toNat
    -- An epoch has `SLOTS_PER_EPOCH` slots.
    let slots := preset.SLOTS_PER_EPOCH.toNat
    -- The fork parameters are those of the fork of `P`.
    let p := parameters preset P.fork
    -- A position of the registry may hold a validator.
    let validator (i : ℕ) := state.validators.data[i]?
    -- The effective balance at a position is that of its validator, or zero past the registry.
    let effective (i : ℕ) := balanceAt state i
    -- The balance at a position is its entry of the balances, or zero past them.
    let actual (i : ℕ) := ((state.balances.data[i]?).map (·.toNat)).getD 0
    -- A position is current when its validator is active in the epoch.
    let current (i : ℕ) := isActiveAt state epoch i
    -- The total active balance is read at `P`, or is zero if its read fails.
    let totalGwei := (getTotalActiveBalance state).toOption.getD 0
    -- The base reward at a position is read at `P`, or is zero if its read fails.
    let base (i : ℕ) := ((getBaseReward state totalGwei (UInt64.ofNat i)).toOption.getD 0).toNat
    -- From Altair, the seat reward is the sync participant reward, or zero if its read fails.
    let seatReward := if .altair ≤ P.fork then ((syncParticipantReward state).toOption.getD 0).toNat
      -- Before Altair, the seat reward is zero.
      else 0
    -- From Altair and before PQ, the seats at a position count its key in the sync committee.
    let seats (i : ℕ) := if altair : .altair ≤ P.fork ∧ P.fork < .pq then
        ((state.currentSyncCommittee altair).value.pubkeys.toList.filter fun key =>
          (validator i).any (·.pubkey == key)).length
      -- Otherwise a position has no seats.
      else 0
    -- The sync amount at a position is its seats times the participant reward.
    let sync (i : ℕ) := seats i * seatReward
    -- From Altair, the score at a position is its inactivity score, or zero; before, it is zero.
    let score (i : ℕ) := if altair : .altair ≤ P.fork then
        (((state.inactivityScores altair).data[i]?).map (·.toNat)).getD 0 else 0
    -- The finality delay is read at `P`, or is zero if its read fails.
    let delay := ((getFinalityDelay state).toOption.getD 0).toNat
    -- The inactivity penalty at a position follows its score from Altair, or a leak before.
    let inactivity (i : ℕ) := if .altair ≤ P.fork then
        effective i * (score i + config.INACTIVITY_SCORE_BIAS.toNat) /
          (config.INACTIVITY_SCORE_BIAS.toNat * p.INACTIVITY_PENALTY_QUOTIENT.toNat)
      else if preset.MIN_EPOCHS_TO_INACTIVITY_PENALTY.toNat < delay then
        4 * base i + effective i * delay / p.INACTIVITY_PENALTY_QUOTIENT.toNat
      else 0
    -- A position's penalty adds base rewards, the inactivity penalty and a sync amount per slot.
    let penalty (i : ℕ) :=
      (if .altair ≤ P.fork then base i else 3 * base i) + inactivity i + slots * sync i
    -- The sync penalties at a position are `n` sync amounts.
    let syncP (i : ℕ) := n * sync i
    -- From Electra, a position's partials sum its amounts queued at `T` due at or before the epoch.
    let partials (i : ℕ) := if electra : .pectra ≤ T.fork then
        (((T.state.pendingPartialWithdrawals electra).data.toList.filter fun w =>
          w.validatorIndex.toNat = i ∧ w.withdrawableEpoch ≤ epoch).map (·.amount.toNat)).sum
      else 0
    -- The update of an effective balance lowers it only when it crosses the downward band.
    -- That update reads the balance after the rewards pass.
    let fall (i : ℕ) :=
      let low := min (actual i - syncP i) (effective i) - (partials i + penalty i)
      if effective i ≤ low + preset.downwardBand then 0 else effective i - (low - low % inc)
    -- From Electra, the cap is what one sweep can pay below the largest effective balance.
    let maskCap := if .pectra ≤ P.fork then
        -- It counts `MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP` partial withdrawals of the sweep.
        preset.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat *
          -- Each counts `MAX_EFFECTIVE_BALANCE_ELECTRA` less `MIN_ACTIVATION_BALANCE`.
          (preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat - preset.MIN_ACTIVATION_BALANCE.toNat)
      else 0
    -- Assume each balance at `P` is at most that at `T`, plus `m` sync amounts and its credit.
    (∀ v : ValidatorIndex,
      actualBalanceAt P v.toNat ≤ actualBalanceAt T v.toNat + m * sync v.toNat + credit v) →
    -- A queued amount is what the boundary block's queued payments took from a voter.
    ∃ (below : ValidatorIndex → ℕ) (owed : Finset ValidatorIndex),
      -- Those amounts add up to at most what one sweep can pay below the largest effective balance.
      (∀ v, v ∉ owed → below v = 0) ∧ ∑ v ∈ owed, below v ≤ maskCap ∧
      -- The rest holds for each voter `v` that is active in the epoch.
      ∀ v : ValidatorIndex, current v.toNat = true →
        -- It is not slashed at `y`, or has no record there.
        ((y.state.validators.data[v.toNat]?).map (·.slashed)).getD false = false →
        -- Its effective balance falls by at most the computed fall plus a term.
        effective v.toNat - effectiveAt y v.toNat ≤ fall v.toNat +
          -- A voter whose balance on the branch of `P` rose by at most its sync rewards adds 0.
          (if credit v = 0 then 0
           -- A voter credited more adds one increment, two downward bands and its sync penalties.
           else inc + 2 * preset.downwardBand + syncP v.toNat + min (credit v) (below v)) := by
  intro state epoch inc slots p validator effective actual current totalGwei
    base seatReward seats sync score delay inactivity penalty syncP partials fall
    maskCap creditBound
  have delayPos : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := withdrawDelay
  -- The branch of `y` leaves the epoch at one slot.
  have nextT : (getCurrentEpoch y.state).toNat = (getCurrentEpoch T.state).toNat + 1 := by
    rw [boundaryEpoch]; exact next
  obtain ⟨z, z', toZ, edge, fromZ', zEpoch, z'Epoch⟩ := Run.split_next tailS nextT
  -- The forks inside the epoch.
  have RT : T.fork = R.fork := Run.fork_eq_of_same_epoch boundary boundaryEpoch
  have PT : P.fork = T.fork :=
    Run.fork_eq_of_same_epoch tailP (callEpoch.trans boundaryEpoch.symm)
  have ZT : z.fork = T.fork := Run.fork_eq_of_same_epoch toZ zEpoch
  -- The registries on the branch of `y` are within the limit.
  have withinT : T.state.RegistryWithinLimit := Nat.le_trans tailS.validators_size_le within
  have withinZ : z.state.RegistryWithinLimit :=
    Nat.le_trans (Run.nil.snoc (.slot edge)).validators_size_le
      (Nat.le_trans fromZ'.validators_size_le within)
  -- What every state of the epoch reads like the state `R`.
  have readsAt : ∀ {w : ForkedBeaconState preset} (run : Run config checks R w),
      getCurrentEpoch w.state = getCurrentEpoch R.state →
      (w.fork = R.fork ∧ validatorKeys R.state <+: validatorKeys w.state ∧
        ∀ (altair : .altair ≤ w.fork ∧ w.fork < .pq) (altair' : .altair ≤ R.fork ∧ R.fork < .pq),
          (w.state.currentSyncCommittee altair).value.pubkeys.toList =
            (R.state.currentSyncCommittee altair').value.pubkeys.toList) ∧
      EffectiveKept R.state w.state ∧
      R.state.validators.data.size ≤ w.state.validators.data.size ∧
      ∀ i, isActiveAt w.state (getCurrentEpoch R.state) i =
        isActiveAt R.state (getCurrentEpoch R.state) i :=
    fun run same => ⟨⟨Run.fork_eq_of_same_epoch run same,
        (validatorKeys_prefix_and_distinct_of_chainSteps run.chainSteps
          (run.within_of_same_epoch same)).1,
        fun altair altair' => Run.currentSyncCommittee_eq_of_same_epoch run same altair.1
          altair'.1 altair.2⟩,
      run.effectiveKept_of_same_epoch same, run.validators_size_le,
      fun i => activeKept_of_chainSteps run.chainSteps (run.within_of_same_epoch same) _
        (getCurrentEpoch_le_activityFixedEpoch _) i⟩
  obtain ⟨⟨-, keysP, committeeP⟩, keptP, growsP, activeP⟩ :=
    readsAt (boundary.append tailP) callEpoch
  -- Every state of the epoch reads the total of `R`, errors included.
  have totalAt : ∀ {w : ForkedBeaconState preset} (run : Run config checks R w),
      getCurrentEpoch w.state = getCurrentEpoch R.state →
      getTotalActiveBalance w.state = getTotalActiveBalance R.state :=
    fun run same => DirectSafety.total_active_congr
      ((activeKept_of_chainSteps run.chainSteps (run.within_of_same_epoch same)).mono
        (getCurrentEpoch_le_activityFixedEpoch _)) same
      (run.effectiveKept_of_same_epoch same)
  have totalP : getTotalActiveBalance state = getTotalActiveBalance R.state :=
    totalAt (boundary.append tailP) callEpoch
  -- The validators that the boundary block pays from the queue.
  obtain ⟨⟨owed, owedCard, covers⟩, -⟩ := owed_card boundary boundaryEpoch single
  -- Each queued amount is capped at its effective balance above the activation balance.
  refine ⟨fun v => min (runQueuePaid boundary v)
    (effective v.toNat - preset.MIN_ACTIVATION_BALANCE.toNat), owed, ?_, ?_, ?_⟩
  · intro v absent
    have zero : runQueuePaid boundary v = 0 := by
      by_contra paid
      exact absent (covers v paid)
    simp [zero]
  · by_cases electra : .pectra ≤ P.fork
    swap
    · -- Before Electra there is no queue, so the boundary block pays nothing from it.
      have zero : ∀ v, runQueuePaid boundary v = 0 :=
        runQueuePaid_of_lt_electra boundary boundaryEpoch (by rw [← PT]; exact electra)
      simp [zero]
    have each : ∀ v ∈ owed, min (runQueuePaid boundary v)
        (effective v.toNat - preset.MIN_ACTIVATION_BALANCE.toNat) ≤
        preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat - preset.MIN_ACTIVATION_BALANCE.toNat := by
      intro v _
      refine (Nat.min_le_right _ _).trans (Nat.sub_le_sub_right ?_ _)
      cases read : P.state.validators.data[v.toNat]? with
      | none => simp [effective, balanceAt, state, read]
      | some val =>
        have capped := ((history.append boundary).append tailP).effectiveBalance_capped genesis
          caps val (Array.mem_of_getElem? read)
        have top : maxEffectiveBalanceAtFork preset P.fork val ≤
            preset.MAX_EFFECTIVE_BALANCE_ELECTRA := by
          simp only [maxEffectiveBalanceAtFork, electra, ↓reduceIte, getMaxEffectiveBalance]
          split
          · exact UInt64.le_refl _
          · exact caps.compounding
        have := UInt64.le_iff_toNat_le.mp (UInt64.le_trans capped top)
        simpa [effective, balanceAt, state, read] using this
    calc _ ≤ ∑ v ∈ owed, (preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat -
          preset.MIN_ACTIVATION_BALANCE.toNat) := Finset.sum_le_sum each
      _ = owed.card * (preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat -
          preset.MIN_ACTIVATION_BALANCE.toNat) := by simp
      _ ≤ maskCap := by
        simp only [maskCap, electra, ↓reduceIte]
        exact Nat.mul_le_mul_right _ owedCard
  · intro v activeV clearY
    -- The validator is not slashed at `y`, so at no state before it.
    have clearAtY : ∀ w, y.state.validators.data[v.toNat]? = some w → w.slashed = false := by
      intro w read
      simpa [read] using clearY
    have clearZ' := unslashed_before fromZ'.slashedPersistence clearAtY
    have clearZ := unslashed_before (Step.slot edge).slashedPersistence clearZ'
    have clearT := unslashed_before tailS.slashedPersistence clearAtY
    -- The validator at `R`, active in the epoch.
    have activeR : isActiveAt R.state (getCurrentEpoch R.state) v.toNat = true := by
      rw [← activeP v.toNat, ← callEpoch]
      exact activeV
    obtain ⟨valR, foundR, isActiveR⟩ := isActiveAt_eq_true_iff.mp activeR
    have insideR := (Array.getElem?_eq_some_iff.mp foundR).1
    have effEq : effective v.toNat = valR.effectiveBalance.toNat := by
      show effectiveAt P v.toNat = _
      rw [keptP v.toNat insideR]
      simp [effectiveAt, foundR]
    generalize hEB : valR.effectiveBalance.toNat = EB at effEq
    -- The downward band at `R`.
    have invR := reach_invariant genesis history
    obtain ⟨balR, readR⟩ : ∃ b, R.state.balances.data[v.toNat]? = some b :=
      ⟨_, Array.getElem?_eq_getElem (by rw [invR.balancesMatch]; exact insideR)⟩
    have hysR := hysteresis.down v.toNat valR balR foundR readR
    have actualR : actualBalanceAt R v.toNat = balR.toNat := by
      simp [actualBalanceAt, readR]
    rw [hEB] at hysR
    -- The sync amount of the validator, read at any state of the epoch.
    have syncAt : ∀ {w : ForkedBeaconState preset} (toW : Run config checks R w)
        (wEpoch : getCurrentEpoch w.state = getCurrentEpoch R.state)
        (altairW : .altair ≤ w.fork ∧ w.fork < .pq),
        syncSeats w.state altairW v.toNat *
          ((syncParticipantReward w.state).toOption.getD 0).toNat = sync v.toNat := by
      intro w toW wEpoch altairW
      obtain ⟨⟨fEq, keysW, committeeW⟩, keptW, growsW, activeW⟩ := readsAt toW wEpoch
      have altairR : .altair ≤ R.fork ∧ R.fork < .pq := fEq ▸ altairW
      have altairP : .altair ≤ P.fork ∧ P.fork < .pq := by rw [PT, RT]; exact altairR
      have seatsSame : syncSeats w.state altairW v.toNat = seats v.toNat := by
        simp only [seats, altairP, syncSeats]
        refine seats_eq altairW altairP ?_ ?_
        · rw [committeeW altairW altairR, committeeP altairP altairR]
        · obtain ⟨u, readW, keyW⟩ := validators_getElem?_of_validatorKeys_prefix keysW foundR
          obtain ⟨u', readP, keyP⟩ := validators_getElem?_of_validatorKeys_prefix keysP foundR
          simp only [state, readW, readP, Option.map_some, keyW, keyP]
      have rewardSame : ((syncParticipantReward w.state).toOption.getD 0).toNat = seatReward := by
        have same : syncParticipantReward w.state = syncParticipantReward state := by
          unfold syncParticipantReward
          rw [totalAt toW wEpoch, totalP]
        simp only [seatReward, altairP, ↓reduceIte, same]
      rw [seatsSame, rewardSame]
    -- Each block of the epoch keeps the floor of the balance.
    have stepFloor : ∀ {X : ForkedBeaconState preset} (histX : Run config checks g X)
        (fromR : Run config checks R X), getCurrentEpoch X.state = getCurrentEpoch R.state →
        ∀ {f : Fork} {s t : BeaconState preset f} {engine : ExecutionEngine preset f}
          {signed : SignedBeaconBlock preset f},
          applySignedBlock config checks engine s signed true = .ok t →
          Run config checks X ⟨f, s⟩ → Run config checks X ⟨f, t⟩ → t.RegistryWithinLimit →
          getCurrentEpoch s = getCurrentEpoch X.state →
          (∀ w, t.validators.data[v.toNat]? = some w → w.slashed = false) →
          min (actualBalanceAt ⟨f, s⟩ v.toNat) EB ≤ actualBalanceAt ⟨f, t⟩ v.toNat +
            sync v.toNat + min (blockQueuePaid (config := config) (checks := checks) s
              signed.message v)
              (EB - preset.MIN_ACTIVATION_BALANCE.toNat) := by
      intro X histX fromR XEpoch f s t engine signed ok pre post withinT sEpoch clearAfter
      have toS := fromR.append pre
      have sEpochR : getCurrentEpoch s = getCurrentEpoch R.state := sEpoch.trans XEpoch
      have fEq : f = R.fork := Run.fork_eq_of_same_epoch toS sEpochR
      obtain ⟨-, keptS, -, activeS⟩ := readsAt toS sEpochR
      have activeAtS : isActiveAt s (getCurrentEpoch R.state) v.toNat = true := by
        rw [show isActiveAt s (getCurrentEpoch R.state) v.toNat =
          isActiveAt R.state (getCurrentEpoch R.state) v.toNat from activeS v.toNat]
        exact activeR
      obtain ⟨valS, foundS, isActiveS⟩ := isActiveAt_eq_true_iff.mp activeAtS
      have effS : valS.effectiveBalance.toNat = EB := by
        have := keptS v.toNat insideR
        simp only [effectiveAt, foundS, foundR, Option.map_some, Option.getD_some] at this
        rw [this, hEB]
      have invS := reach_invariant genesis (histX.append pre)
      have later : getCurrentEpoch s < valS.withdrawableEpoch := by
        have ordered := invS.exitsOrdered valS (Array.mem_of_getElem? foundS)
        simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at isActiveS
        rw [sEpochR]
        exact UInt64.lt_of_lt_of_le isActiveS.2 ordered
      have capS := (histX.append pre).effectiveBalance_capped genesis caps valS
          (Array.mem_of_getElem? foundS)
      have tEpoch : getCurrentEpoch t = getCurrentEpoch R.state := by
        rw [← sEpochR]
        obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
        simp only [getCurrentEpoch, processBlock_slot blockRun.processedOk]
      -- The validator stays active at the end of the block, so it exits after the epoch.
      have exiting : ∀ w, t.validators.data[v.toNat]? = some w →
          getCurrentEpoch s < w.exitEpoch := by
        intro w read
        obtain ⟨-, -, -, activeT⟩ := readsAt (fromR.append post) tEpoch
        obtain ⟨w', read', isActiveT⟩ := isActiveAt_eq_true_iff.mp
          ((activeT v.toNat).trans activeR)
        rw [read, Option.some.injEq] at read'
        subst w'
        simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at isActiveT
        rw [sEpochR]
        exact isActiveT.2
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      have floor := block_floor (fun _ => caps.compounding) withinT invS.balancesMatch
        invS.exitsOrdered blockRun.processedOk foundS later capS exiting clearAfter
      rw [effS] at floor
      -- From Altair the sync amount is the one read at `P`, and before it there is none.
      split at floor
      · rename_i altairF
        rw [syncAt (fromR.append post) tEpoch altairF] at floor
        exact floor
      · dsimp only at floor ⊢
        omega
    -- The boundary run, with at most one block.
    obtain ⟨extraRT, floorRT, -, belowRT⟩ := run_floor boundary withinT boundaryEpoch clearT
      (stepFloor history .nil rfl)
    have belowBound := belowRT single
    -- The blocks of the branch of `y` inside the epoch.
    have histT := history.append boundary
    obtain ⟨extraTZ, floorTZ, paidTZ, -⟩ := run_floor toZ withinZ zEpoch clearZ
      (stepFloor histT boundary boundaryEpoch)
    -- Those blocks pay at most the partial withdrawals queued at `T` and due by the epoch.
    have queueTZ : runQueuePaid toZ v ≤ partials v.toNat := by
      by_cases electraT : .pectra ≤ T.fork
      swap
      · rw [runQueuePaid_of_lt_electra toZ zEpoch (by rw [ZT]; exact electraT) v]
        exact Nat.zero_le _
      have bound := runQueuePaid_le toZ zEpoch electraT (ZT ▸ electraT) v
      simp only [partials, electraT, dite_true, epoch, state, callEpoch, ← boundaryEpoch]
      exact bound
    -- The blocks of the epoch fit its slots.
    have blocksTZ : toZ.blockCount ≤ slots := by
      have slotsPos : 0 < slots := by
        by_contra zero
        have zero : slots = 0 := by omega
        have epochY := getCurrentEpoch_toNat y.state
        have epochR := getCurrentEpoch_toNat R.state
        simp only [slots] at zero
        rw [zero, Nat.div_zero] at epochY epochR
        omega
      simpa only [zEpoch, Nat.add_sub_cancel_left, Nat.one_mul] using
        toZ.blockCount_le_epochs slotsPos
    -- The validator at the last state of the epoch on the branch of `y`.
    have zEpochR : getCurrentEpoch z.state = getCurrentEpoch R.state := zEpoch.trans boundaryEpoch
    obtain ⟨-, keptZ, growsZ, activeZs⟩ := readsAt (boundary.append toZ) zEpochR
    have activeZ : isActiveAt z.state (getCurrentEpoch z.state) v.toNat = true := by
      rw [zEpochR, activeZs v.toNat]
      exact activeR
    obtain ⟨valZ, foundZ, -⟩ := isActiveAt_eq_true_iff.mp activeZ
    have insideZ := (Array.getElem?_eq_some_iff.mp foundZ).1
    have effZ : valZ.effectiveBalance.toNat = EB := by
      have := keptZ v.toNat insideR
      simp only [effectiveAt, foundZ, foundR, Option.map_some, Option.getD_some] at this
      rw [this, hEB]
    have histZ := histT.append toZ
    have invZ := reach_invariant genesis histZ
    have capZ := histZ.effectiveBalance_capped genesis caps valZ
      (Array.mem_of_getElem? foundZ)
    have nextZ : (getCurrentEpoch z'.state).toNat = (getCurrentEpoch z.state).toNat + 1 := by
      rw [z'Epoch, zEpochR]; exact next
    have holdsZ : PendingConsolidationInvariant config z.state :=
      fun electra => Run.pendingConsolidation_invariant histZ genesis electra delayPos
        (fun pq => absurd pq (Nat.not_le_of_lt (by rw [ZT, ← PT]; exact early)))
    obtain ⟨cached, justified, scored, rewarded, cachedOk, justifiedOk, scoredOk, rewardedOk,
      fallZ⟩ := crossing_fall edge withinZ nextZ bands holdsZ invZ.balancesMatch delayPos
        foundZ activeZ (clearZ valZ foundZ) capZ
    rw [effZ] at fallZ
    -- The effective balance stays through the next epoch.
    have insideZ' : v.toNat < z'.state.validators.data.size :=
      Nat.lt_of_lt_of_le insideZ (Run.nil.snoc (.slot edge)).validators_size_le
    have yEff : effectiveAt y v.toNat = effectiveAt z' v.toNat :=
      fromZ'.effectiveKept_of_same_epoch z'Epoch.symm v.toNat insideZ'
    -- The state that the rewards read is the last state of the epoch, after justification.
    obtain ⟨_, cachedEq⟩ := processSlot_ok cachedOk
    have justifiedSame := justification_same justifiedOk
    have Jvalidators : justified.validators = z.state.validators := by
      rw [justifiedSame.1, cachedEq]
    have Jbalances : justified.balances = z.state.balances := by
      rw [justifiedSame.2.1, cachedEq]
    have Jslot : justified.slot = z.state.slot := by
      rw [justifiedSame.2.2.1, cachedEq]
    have JEpoch : getCurrentEpoch justified = getCurrentEpoch R.state := by
      rw [← zEpochR]
      simp only [getCurrentEpoch, Jslot]
    have insideJ : v.toNat < justified.validators.data.size := by rw [Jvalidators]; exact insideZ
    have effJ : ((justified.validators.data[v.toNat]?).map (·.effectiveBalance.toNat)).getD 0 =
        EB := by
      rw [Jvalidators, foundZ]
      exact effZ
    have balJ : ((justified.balances.data[v.toNat]?).map (·.toNat)).getD 0 =
        actualBalanceAt z v.toNat := by
      simp only [actualBalanceAt, Jbalances]
    have effV : effective v.toNat = EB := effEq
    -- The rewards take at most the penalty of the voter, without the sync penalties.
    have penaltyBound : actualBalanceAt z v.toNat ≤ actualBalanceAt ⟨z.fork, rewarded⟩ v.toNat +
        ((if .altair ≤ P.fork then base v.toNat else 3 * base v.toNat) + inactivity v.toNat) := by
      -- A base reward read at the epoch end is the one read at `P`.
      have totalJ : getTotalActiveBalance justified = getTotalActiveBalance state := by
        have same : getTotalActiveBalance justified = getTotalActiveBalance z.state := by
          unfold getTotalActiveBalance getActiveValidatorIndicesChecked getTotalBalance
          rw [show getCurrentEpoch justified = getCurrentEpoch z.state by rw [JEpoch, zEpochR]]
          simp only [Jvalidators]
        rw [same, totalAt (boundary.append toZ) zEpochR, totalP]
      have baseRead : ∀ t reward, getTotalActiveBalance justified = .ok t →
          getBaseReward justified t v.toNat.toUInt64 = .ok reward →
            reward.toNat ≤ base v.toNat := by
        intro t reward tOk read
        have small : v.toNat.toUInt64 = v := by
          rw [Nat.toUInt64_eq, UInt64.ofNat_toNat]
        rw [small] at read
        have insideP := Nat.lt_of_lt_of_le insideR growsP
        have mapEq : (justified.validators.data[v.toNat]?).map (·.effectiveBalance) =
            (state.validators.data[v.toNat]?).map (·.effectiveBalance) := by
          have one : ((state.validators.data[v.toNat]?).map (·.effectiveBalance.toNat)).getD 0 =
              EB := effEq
          rw [Jvalidators, foundZ, Array.getElem?_eq_getElem insideP]
          rw [Array.getElem?_eq_getElem insideP] at one
          simp only [Option.map_some, Option.getD_some] at one ⊢
          exact congrArg some (UInt64.toNat_inj.mp (effZ.trans one.symm))
        have altairEq : Fork.altair ≤ z.fork ↔ Fork.altair ≤ P.fork := by rw [ZT, PT]
        rw [← getBaseReward_congr (a := state) insideP mapEq.symm altairEq.symm] at read
        rw [totalJ] at tOk
        simp only [base, totalGwei, tOk, read, Except.toOption, Option.getD_some, le_refl,
          UInt64.ofNat_toNat]
      have withinJ : justified.RegistryWithinLimit := by
        unfold BeaconState.RegistryWithinLimit
        rw [Jvalidators]
        exact withinZ
      have quotient : (parameters preset z.fork).INACTIVITY_PENALTY_QUOTIENT.toNat =
          p.INACTIVITY_PENALTY_QUOTIENT.toNat := by
        simp only [p]
        rw [ZT, PT]
      by_cases altairP : .altair ≤ P.fork
      · -- From Altair, the penalty reads the inactivity score, kept through the epoch.
        have altairZ : .altair ≤ z.fork := by rw [ZT, ← PT]; exact altairP
        have altairT : .altair ≤ T.fork := by rw [← ZT]; exact altairZ
        have scoredEq : processInactivityUpdates config justified altairZ = .ok scored := by
          simpa only [EpochStage.Edge, altairZ, ↓reduceDIte] using scoredOk
        have bound := (processRewardsAndPenalties_balance_le_of_inactivityUpdates altairZ
          withinJ scoredEq rewardedOk v.toNat insideJ
          (base := base v.toNat) baseRead).2
        dsimp only at bound
        rw [effJ, balJ] at bound
        have scoreJ :
            (((justified.inactivityScores altairZ).data[v.toNat]?).map (·.toNat)).getD 0 =
              score v.toNat := by
          have insideT := Nat.lt_of_lt_of_le insideR boundary.validators_size_le
          have zScore := scores_of_same_epoch toZ zEpoch insideT altairT altairZ
          have pScore := scores_of_same_epoch tailP (callEpoch.trans boundaryEpoch.symm)
            insideT altairT altairP
          simp only [score, altairP, dite_true, state]
          rw [justifiedSame.2.2.2, pScore, ← zScore, cachedEq]
        rw [scoreJ] at bound
        simp only [inactivity, altairP, ↓reduceIte, effV, p]
        rw [quotient] at bound
        simp only [actualBalanceAt, p, Nat.add_assoc] at bound ⊢
        exact bound
      · -- Before Altair, no score is updated, and the rewards read the justified state.
        have altairZ : ¬ .altair ≤ z.fork := by rw [ZT, ← PT]; exact altairP
        have scoredEq : justified = scored := by
          simpa only [EpochStage.Edge, altairZ, ↓reduceDIte] using scoredOk
        subst scoredEq
        obtain ⟨charge, bound, chargeCases⟩ := rewards_fall_of_lt_altair
          (Nat.lt_of_not_le altairZ) withinJ rewardedOk v.toNat insideJ baseRead
        rw [balJ] at bound
        have pick : (if .altair ≤ P.fork then base v.toNat else 3 * base v.toNat) =
            3 * base v.toNat := by simp only [altairP, ↓reduceIte]
        rw [pick]
        rcases chargeCases with zero | ⟨delayJ, delayOk, long, chargeLe⟩
        · subst zero
          simp only [actualBalanceAt] at bound ⊢
          omega
        -- The finalized epoch at the end of the epoch is at least the one read at `P`.
        have finalizedP : state.finalizedCheckpoint = T.state.finalizedCheckpoint :=
          finalized_of_same_epoch tailP (callEpoch.trans boundaryEpoch.symm)
        have finalizedZ : z.state.finalizedCheckpoint = T.state.finalizedCheckpoint :=
          finalized_of_same_epoch toZ zEpoch
        have orderedZ := invZ.ordered
        unfold CheckpointsOrdered at orderedZ
        have finalizedJ : state.finalizedCheckpoint.epoch.toNat ≤
            justified.finalizedCheckpoint.epoch.toNat := by
          rw [finalizedP, ← finalizedZ]
          have cachedSame : cached.finalizedCheckpoint = z.state.finalizedCheckpoint ∧
              cached.previousJustifiedCheckpoint = z.state.previousJustifiedCheckpoint ∧
              cached.currentJustifiedCheckpoint = z.state.currentJustifiedCheckpoint := by
            rw [cachedEq]
            exact ⟨rfl, rfl, rfl⟩
          have one := UInt64.le_iff_toNat_le.mp orderedZ.1
          have two := UInt64.le_iff_toNat_le.mp orderedZ.2
          rcases processJustificationAndFinalization_ok justifiedOk with same | ⟨_, _, _, weighed⟩
          · rw [same, cachedSame.1]
          · obtain ⟨-, -, moved, -⟩ := weighJustificationAndFinalization_checkpoints weighed
            rcases moved with moved | moved | moved <;>
              simp only [moved, cachedSame.1, cachedSame.2.1, cachedSame.2.2] <;> omega
        -- The previous epoch is the same, so the delay read at `P` is at least that one.
        have previousSame :
            (getPreviousEpoch justified).toNat = (getPreviousEpoch state).toNat := by
          rw [getPreviousEpoch_toNat, getPreviousEpoch_toNat, JEpoch, ← callEpoch]
        obtain ⟨settled, delayValue⟩ := getFinalityDelay_ok_iff.mp delayOk
        have delayP : getFinalityDelay state =
            .ok (getPreviousEpoch state - state.finalizedCheckpoint.epoch) := by
          refine getFinalityDelay_ok_iff.mpr ⟨by omega, ?_⟩
          exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
        have delayLe : delayJ.toNat ≤ delay := by
          simp only [delay, delayP, Except.toOption, Option.getD_some,
            UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (show
              state.finalizedCheckpoint.epoch.toNat ≤ (getPreviousEpoch state).toNat by omega))]
          omega
        have longP : preset.MIN_EPOCHS_TO_INACTIVITY_PENALTY.toNat < delay :=
          Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp long) delayLe
        have effectiveJ : justified.validators.data[v.toNat].effectiveBalance.toNat = EB := by
          have read := effJ
          rw [Array.getElem?_eq_getElem insideJ] at read
          simpa using read
        rw [effectiveJ, quotient] at chargeLe
        have scaled : EB * delayJ.toNat / p.INACTIVITY_PENALTY_QUOTIENT.toNat ≤
            EB * delay / p.INACTIVITY_PENALTY_QUOTIENT.toNat :=
          Nat.div_le_div_right (Nat.mul_le_mul_left _ delayLe)
        simp only [inactivity, altairP, ↓reduceIte, longP, effV]
        simp only [actualBalanceAt] at bound ⊢
        omega
    -- Put the bounds together.
    have fallEq : fall v.toNat = fallGap preset.EFFECTIVE_BALANCE_INCREMENT.toNat
        preset.downwardBand (effective v.toNat)
        (min (actual v.toNat - syncP v.toNat) (effective v.toNat) -
          -- The others are the queued partial withdrawals that are due, and the pass penalties.
          (partials v.toNat + penalty v.toNat)) := rfl
    have penaltyEq : penalty v.toNat =
        ((if .altair ≤ P.fork then base v.toNat else 3 * base v.toNat) + inactivity v.toNat) +
          slots * sync v.toNat := rfl
    have syncPEq : syncP v.toNat = n * sync v.toNat := rfl
    have actualEq : actual v.toNat = actualBalanceAt P v.toNat := rfl
    have creditV := creditBound v
    rw [fallEq, syncPEq, actualEq, penaltyEq, yEff]
    rw [effV]
    have tzProduct := Nat.mul_le_mul_right (sync v.toNat) blocksTZ
    have rtProduct : boundary.blockCount * sync v.toNat + m * sync v.toNat ≤ n * sync v.toNat := by
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right _ counted
    have increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat := bands.1
    -- From Altair the base penalty is at most one base reward, and before it at most three.
    generalize (if .altair ≤ P.fork then base v.toNat else 3 * base v.toNat) = pv at penaltyBound ⊢
    -- The balance after the rewards is at least the balance that the fall reads, lowered.
    generalize hLow : min (actualBalanceAt T v.toNat) EB - (partials v.toNat +
      ((pv + inactivity v.toNat) + slots * sync v.toNat)) = lowTrue
    have rewardedLow : lowTrue ≤ actualBalanceAt ⟨z.fork, rewarded⟩ v.toNat := by omega
    have gapTrue :=
      fallGap_anti preset.EFFECTIVE_BALANCE_INCREMENT.toNat preset.downwardBand EB rewardedLow
    generalize hlow : min (actualBalanceAt P v.toNat - n * sync v.toNat) EB -
      (partials v.toNat + ((pv + inactivity v.toNat) + slots * sync v.toNat)) = low
    by_cases zero : credit v = 0
    · -- Without other credits, the balance read at `T` covers the one that the fall reads.
      simp only [zero, ↓reduceIte, add_zero]
      have covered : low ≤ lowTrue := by omega
      have := fallGap_anti preset.EFFECTIVE_BALANCE_INCREMENT.toNat preset.downwardBand EB covered
      omega
    · -- With them, the downward band at `R` bounds what they can hide.
      simp only [zero, ↓reduceIte]
      generalize hc : min (credit v) (preset.downwardBand +
        min (runQueuePaid boundary v) (EB - preset.MIN_ACTIVATION_BALANCE.toNat) +
          n * sync v.toNat) = c
      have covered : low - c ≤ lowTrue := by omega
      have one :=
        fallGap_anti preset.EFFECTIVE_BALANCE_INCREMENT.toNat preset.downwardBand EB covered
      have two := fallGap_sub increment preset.downwardBand EB low c
      exact fall_credit_arith fallZ gapTrue one two (by rw [effV]; exact hc)

end EthLib.Consensus
