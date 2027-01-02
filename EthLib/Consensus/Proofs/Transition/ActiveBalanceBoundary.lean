module

public import EthLib.Consensus.Proofs.Transition.EffectiveKept
import EthLib.Base.Proofs.Nat
import EthLib.Consensus.Proofs.Time
import EthLib.Consensus.Proofs.Transition.BalanceNotRaised
import EthLib.Consensus.Proofs.Transition.EpochPending
import EthLib.Consensus.Proofs.Transition.Totality.EffectiveBalances

/-!
# The active balance at an epoch boundary

An epoch transition reads the current active balance when it processes slashings.

For the next epoch, the old registry gives the active positions when the seed lookahead is positive.

The new balances and the old validator records then determine their effective balances.
-/

open EthLib.Base
open EthLib.Consensus

namespace EthLib.Consensus

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

/-! ## What the two reads take from the epoch transition -/

/-- Processing slashings needs the current active balance, even when nobody owes a penalty. -/
private theorem old_total (ok : processEpoch config checks state = .ok after) :
    ∃ total, getTotalActiveBalance state = .ok total := by
  obtain ⟨before, next, head, step, _⟩ := processEpoch_cut .slashings ok
  have same : getTotalActiveBalance before = getTotalActiveBalance state := by
    refine head.transport (fun a b => getTotalActiveBalance b = getTotalActiveBalance a)
      (fun _ => rfl) (fun x y => y.trans x) ?_
    intro k member a b computed
    have edge := EpochStage.action_cases.mp computed
    have epoch : getCurrentEpoch b = getCurrentEpoch a := by
      rw [getCurrentEpoch, getCurrentEpoch, edge.slot_eq]
    cases k
    case registry =>
      have active := (stepKeeps_processRegistryUpdates edge).2.2
      exact DirectSafety.total_active_congr (active.mono (getCurrentEpoch_le_activityFixedEpoch a))
        epoch (effectiveKept_registry edge)
    case pendingDeposits | effectiveBalances =>
      simp [EpochStage.stagesBefore, EpochStage.epochStages, EpochStage.prefixStages,
        EpochStage.middleStages, EpochStage.tailStages] at member
    all_goals
      have validators := edge.validators_eq ⟨nofun, nofun, nofun⟩
      unfold getTotalActiveBalance getActiveValidatorIndicesChecked getTotalBalance
      rw [epoch, validators]
  have slash : processSlashings before = .ok next := EpochStage.action_cases.mp step
  unfold processSlashings at slash
  rw [← same]
  cases t : getTotalActiveBalance before with
  | error err => simp [t, bind, Except.bind, liftAccessor, Except.mapError] at slash
  | ok total => exact ⟨total, rfl⟩

/-- The pass updates each old validator from its original credentials and effective balance.

The input balance to this pass can be read from the end of the epoch transition. -/
private theorem scalar_update (ok : processEpoch config checks state = .ok after)
    {i : Nat} {v : Validator} (found : state.validators.data[i]? = some v) :
    ∃ balance w,
      after.balances.data[i]? = some balance ∧ after.validators.data[i]? = some w ∧
      updatedEffectiveBalance preset (maxEffectiveBalanceAtFork preset fork v) balance
        v.effectiveBalance = .ok w.effectiveBalance := by
  obtain ⟨before, next, head, step, tail⟩ := processEpoch_cut .effectiveBalances ok
  have kept : ValidatorsKept state before := by
    refine head.transport ValidatorsKept ValidatorsKept.refl (fun x y => x.trans y) ?_
    intro k member a b computed
    have edge := EpochStage.action_cases.mp computed
    cases k
    case registry => exact (processRegistryUpdates_kept edge).1
    case pendingDeposits =>
      simp only [EpochStage.Edge] at edge
      split at edge
      · exact fun j old read => ⟨old, processPendingDeposits_getElem? edge j old read,
          rfl, rfl, rfl, rfl⟩
      · exact edge ▸ ValidatorsKept.refl _
    case effectiveBalances =>
      simp [EpochStage.stagesBefore, EpochStage.epochStages, EpochStage.prefixStages,
        EpochStage.middleStages, EpochStage.tailStages] at member
    all_goals exact ValidatorsKept.of_eq (edge.validators_eq ⟨nofun, nofun, nofun⟩)
  have late := balanceDrift_late tail
  have update : processEffectiveBalanceUpdates before = .ok next := EpochStage.action_cases.mp step
  obtain ⟨u, read, _, old, keys, _⟩ := kept i v found
  obtain ⟨balance, owned⟩ := processEffectiveBalanceUpdates_owned update read
  obtain ⟨effective, changed, computed⟩ :=
    processEffectiveBalanceUpdates_effectiveBalance_eq update read owned
  rw [maxEffectiveBalanceAtFork_of_credentials keys, old] at computed
  rw [late.1, late.2, processEffectiveBalanceUpdates_balances update]
  exact ⟨balance, _, owned, changed, computed⟩

/-- Crossing the last slot uses the epoch pass before changing the slot. -/
theorem advanceSlot_effectiveBalance_of_boundary
    -- The slot step succeeds.
    (ok : advanceSlot config checks state = .ok after)
    -- It crosses an epoch boundary.
    (cross : (getCurrentEpoch after).toNat = (getCurrentEpoch state).toNat + 1) :
    -- The old active total can be read.
    (∃ total, getTotalActiveBalance state = .ok total) ∧
      -- Take any validator in the old registry.
      ∀ (i : Nat) (v : Validator), state.validators.data[i]? = some v →
        -- Its balance and validator record are present after the step.
        ∃ balance w,
          after.balances.data[i]? = some balance ∧ after.validators.data[i]? = some w ∧
          -- The old credentials give the cap for the update.
          updatedEffectiveBalance preset (maxEffectiveBalanceAtFork preset fork v) balance
            v.effectiveBalance = .ok w.effectiveBalance := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  obtain ⟨w, cached⟩ := processSlot_ok run.cachedOk
  obtain ⟨_, epoch⟩ | ⟨inside, _⟩ := processEpochIfLastSlot_cases run.epochedOk
  · rw [cached] at epoch
    obtain ⟨total, read⟩ := old_total epoch
    have same : getTotalActiveBalance (w.apply state) = getTotalActiveBalance state :=
      DirectSafety.total_active_congr (ActiveKept.of_validators rfl _) rfl (effectiveKept_data rfl)
    rw [same] at read
    refine ⟨⟨total, read⟩, ?_⟩
    intro i v found
    exact scalar_update (state := w.apply state) (i := i) (v := v) epoch found
  · rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat] at cross
    have same := nextSlot_epoch_of_inside run.next_toNat inside
    change run.next.toNat / preset.SLOTS_PER_EPOCH.toNat = _ at cross
    omega

/-! ## Reconstructing the read, including failure -/

/-- The raw stake at a position counts an effective balance only while the position is active. -/
private def counted (state : BeaconState preset fork) (i : Nat) : Nat :=
  if isActiveAt state (getCurrentEpoch state) i then effectiveAt ⟨fork, state⟩ i else 0

/-- Active positions determine the marks, even when some inactive positions do not fit. -/
private theorem marked_active {indices : List ValidatorIndex}
    (ok : getActiveValidatorIndicesChecked state (getCurrentEpoch state) = .ok indices) :
    sumMarked state.validators.data (markIndices state.validators.data.size indices) =
      ((List.range state.validators.data.size).map (counted state)).sum := by
  rw [sumMarked_eq_sum]
  congr 1
  refine List.map_congr_left fun j member => ?_
  have inside := List.mem_range.mp member
  have marked : indices.any (·.toNat == j) = isActiveAt state (getCurrentEpoch state) j := by
    rw [Bool.eq_iff_iff, List.any_eq_true, isActiveAt_eq_true_iff]
    constructor
    · rintro ⟨i, mem, eq⟩
      have active := (mem_iff_of_getActiveValidatorIndicesChecked_ok ok).mp mem
      rwa [beq_iff_eq.mp eq] at active
    · rintro ⟨v, found, active⟩
      have fits := lt_of_getActiveValidatorIndicesChecked_ok ok found active
      have back : j.toUInt64.toNat = j := UInt64.toNat_ofNat_of_lt' fits
      exact ⟨j.toUInt64, (mem_iff_of_getActiveValidatorIndicesChecked_ok ok).mpr
        ⟨v, by rw [back]; exact found, active⟩, beq_iff_eq.mpr back⟩
  simp only [getElem?_markIndices, inside, ↓reduceIte, Option.getD_some, marked, counted,
    effectiveAt]

/-- New registry entries cannot contribute while the old state fixes the active set. -/
private theorem sum_old_positions {epoch : Epoch}
    -- The registry can grow.
    (grows : state.validators.data.size ≤ after.validators.data.size)
    -- Each position keeps its activity at the chosen epoch.
    (active : ∀ i, isActiveAt after (getCurrentEpoch after) i = isActiveAt state epoch i)
    -- Assign each old validator a weight at its position.
    (weight : Validator × Nat → Nat)
    -- This weight agrees with the new contribution.
    (value : ∀ (i : Nat) (v : Validator), state.validators.data[i]? = some v →
      counted after i = weight (v, i)) :
    -- Summing over just the old registry gives the same total.
    ((List.range after.validators.data.size).map (counted after)).sum =
      (state.validators.data.toList.zipIdx.map weight).sum := by
  have range : List.range after.validators.data.size =
      List.range state.validators.data.size ++
        (List.range (after.validators.data.size - state.validators.data.size)).map
          (fun i => state.validators.data.size + i) := by
    rw [← List.range_add, Nat.add_sub_of_le grows]
  rw [range, List.map_append, List.sum_append]
  have none : (((List.range (after.validators.data.size - state.validators.data.size)).map
      (fun i => state.validators.data.size + i)).map (counted after)).sum = 0 := by
    apply List.sum_eq_zero
    intro n mem
    obtain ⟨i, member, rfl⟩ := List.mem_map.mp mem
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp member
    rw [counted, active]
    simp [isActiveAt]
  have positions : List.range state.validators.data.size =
      state.validators.data.toList.zipIdx.map Prod.snd := by
    rw [List.zipIdx_map_snd, Array.length_toList, List.range_eq_range']
  rw [none, Nat.add_zero, positions, List.map_map]
  congr 1
  refine List.map_congr_left fun row mem => ?_
  have found := List.mem_zipIdx_iff_getElem?.mp mem
  rw [Array.getElem?_toList] at found
  exact value _ _ found

/-- The result when the active positions fit and their raw total is known. -/
private def report (preset : Preset) (raw : Nat) : Except AccessorError Gwei :=
  if 2 ^ 64 ≤ raw then .error (.balanceOverflow raw)
  else .ok (max preset.EFFECTIVE_BALANCE_INCREMENT raw.toUInt64)

private theorem report_eq {raw : Nat}
    (checked : getActiveValidatorIndicesChecked state (getCurrentEpoch state) =
      .ok (getActiveValidatorIndices state (getCurrentEpoch state)))
    (sum : ((List.range state.validators.data.size).map (counted state)).sum = raw) :
    getTotalActiveBalance state = report preset raw := by
  have fits := getActiveValidatorIndicesChecked_eq_ok_iff.mp checked
  have total := (marked_active checked).trans sum
  unfold report
  split
  · exact getTotalActiveBalance_eq_error_iff.mpr (.inr ⟨fits, by omega, by rw [total]⟩)
  · exact getTotalActiveBalance_eq_ok_iff.mpr ⟨fits, by omega, by rw [total]⟩

/-- A successful result uses the exact total when that total reaches one increment. -/
private theorem report_ok_iff {raw : Nat} {total : Gwei} :
    report preset raw = .ok total ↔ raw < 2 ^ 64 ∧
      total.toNat = max preset.EFFECTIVE_BALANCE_INCREMENT.toNat raw := by
  unfold report
  split
  · have large : ¬ raw < 2 ^ 64 := by omega
    exact ⟨nofun, fun h => False.elim (large h.1)⟩
  · have fits : raw < 2 ^ 64 := by omega
    simp only [Except.ok.injEq, ← UInt64.toNat_inj, UInt64.max_def,
      UInt64.le_iff_toNat_le, apply_ite UInt64.toNat, Nat.toUInt64_eq,
      UInt64.toNat_ofNat_of_lt' fits]
    split <;> omega

/-- A validator active in the next epoch either enters then or already passed the index check. -/
private theorem entrants_fit {old : Gwei}
    -- The old total was available.
    (previous : getTotalActiveBalance state = .ok old)
    -- The epoch has advanced by one.
    (cross : (getCurrentEpoch after).toNat = (getCurrentEpoch state).toNat + 1)
    -- Activity for that epoch was already fixed.
    (kept : ActiveKept (getCurrentEpoch after) state after) :
    -- Keep only those who activate in the new epoch and are still active.
    let epoch := getCurrentEpoch after
    let entering := state.validators.data.toList.zipIdx.filter fun r =>
      r.1.activationEpoch == epoch && epoch < r.1.exitEpoch
    -- The index read succeeds exactly when all of these positions fit.
    getActiveValidatorIndicesChecked after epoch = .ok (getActiveValidatorIndices after epoch) ↔
      entering.all (fun r => r.2 < 2 ^ 64) = true := by
  intro epoch entering
  rw [kept.getActiveValidatorIndicesChecked_eq (UInt64.le_refl _),
    kept.getActiveValidatorIndices_eq (UInt64.le_refl _),
    getActiveValidatorIndicesChecked_eq_ok_iff, List.all_eq_true]
  have current := (getTotalActiveBalance_eq_ok_iff.mp previous).1
  have advance : epoch.toNat = (getCurrentEpoch state).toNat + 1 := cross
  constructor
  · intro small r member
    obtain ⟨row, both⟩ := List.mem_filter.mp member
    have found := List.mem_zipIdx_iff_getElem?.mp row
    rw [Array.getElem?_toList] at found
    obtain ⟨inside, value⟩ := Array.getElem?_eq_some_iff.mp found
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at both
    refine decide_eq_true (small r.2 inside ?_)
    rw [value, isActiveValidator, both.1]
    rw [Bool.and_eq_true]
    exact ⟨decide_eq_true (UInt64.le_refl epoch), decide_eq_true both.2⟩
  · intro fits i inside active
    let v := state.validators.data[i]
    have yes : isActiveValidator v epoch = true := active
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at yes
    by_cases start : v.activationEpoch = epoch
    · have row : (v, i) ∈ state.validators.data.toList.zipIdx := by
        apply List.mem_zipIdx_iff_getElem?.mpr
        exact Array.getElem?_toList.trans (Array.getElem?_eq_getElem inside)
      exact of_decide_eq_true (fits (v, i) (List.mem_filter.mpr ⟨row, by simp [start, yes.2]⟩))
    · refine current i inside ?_
      have apart : v.activationEpoch.toNat ≠ epoch.toNat := mt UInt64.toNat_inj.mp start
      change isActiveValidator v _ = true
      simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le,
        UInt64.lt_iff_toNat_lt] at yes ⊢
      omega

/-! ## Updating the total -/

/-- A balance strictly outside the hysteresis band triggers a recalculation. -/
private def outside (preset : Preset) (balance effective : Gwei) : Bool :=
  balance.toNat + preset.downwardBand < effective.toNat ||
    effective.toNat + preset.upwardBand < balance.toNat

/-- Outside the band, round down to an increment, then apply the cap for the old credentials. -/
private def reprice (preset : Preset) (fork : Fork) (v : Validator) (balance : Gwei) : Nat :=
  if outside preset balance v.effectiveBalance then
    min (balance.toNat - balance.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
      (maxEffectiveBalanceAtFork preset fork v).toNat
  else v.effectiveBalance.toNat

private theorem reprice_eq {v : Validator} {b result : Gwei}
    (ok : updatedEffectiveBalance preset (maxEffectiveBalanceAtFork preset fork v) b
      v.effectiveBalance = .ok result) : result.toNat = reprice preset fork v b := by
  rw [reprice]
  rcases updatedEffectiveBalance_split ok with ⟨rfl, hi, lo⟩ | ⟨rfl, left⟩
  · have same : outside preset b v.effectiveBalance = false := by
      simp only [outside, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      omega
    rw [same]
    rfl
  · have changed : outside preset b v.effectiveBalance = true := by
      simpa only [outside, Bool.or_eq_true, decide_eq_true_eq] using left
    simp only [changed, ↓reduceIte, UInt64.min_def, UInt64.le_iff_toNat_le,
      apply_ite UInt64.toNat, toNat_rounded]
    split <;> omega

/-- Compute the previous total from the old records. -/
private theorem previous_sum (state : BeaconState preset fork) :
    ((List.range state.validators.data.size).map (counted state)).sum =
      (state.validators.data.toList.zipIdx.map fun r =>
        if isActiveValidator r.1 (getCurrentEpoch state) then r.1.effectiveBalance.toNat
        else 0).sum := by
  refine sum_old_positions (epoch := getCurrentEpoch state) (Nat.le_refl _)
    (fun _ => rfl) _ ?_
  intro i v found
  simp only [counted, isActiveAt, effectiveAt, found, Option.map_some, Option.getD_some]

/-- The old registry and the new balances suffice for the next total. -/
private theorem next_sum
    -- The step succeeds.
    (ok : advanceSlot config checks state = .ok after)
    -- It moves into the next epoch.
    (cross : (getCurrentEpoch after).toNat = (getCurrentEpoch state).toNat + 1)
    -- The old registry gives the new active set.
    (kept : ActiveKept (getCurrentEpoch after) state after) :
    -- The new total counts just these validators.
    ((List.range after.validators.data.size).map (counted after)).sum =
      (state.validators.data.toList.zipIdx.map fun r =>
        -- Use the new balance and the old record for each one.
        if isActiveValidator r.1 (getCurrentEpoch after) then
          reprice preset fork r.1 (after.balances.data[r.2]?.getD 0)
        else 0).sum := by
  refine sum_old_positions (advanceSlot_registryGrows ok)
    (kept _ (UInt64.le_refl _)) _ ?_
  intro i v found
  obtain ⟨b, w, owned, read, price⟩ :=
    (advanceSlot_effectiveBalance_of_boundary ok cross).2 i v found
  rw [counted, kept _ (UInt64.le_refl _)]
  simp only [isActiveAt, effectiveAt, found, read, owned, Option.map_some, Option.getD_some,
    reprice_eq price]

/-- Only a change of activity or a balance outside the band can affect a contribution. -/
private theorem unchanged {v : Validator} {balance : Gwei} {old epoch : Epoch}
    (same : ((isActiveValidator v old != isActiveValidator v epoch) ||
      (isActiveValidator v epoch && outside preset balance v.effectiveBalance)) = false) :
    (if isActiveValidator v epoch then reprice preset fork v balance else 0) =
      (if isActiveValidator v old then v.effectiveBalance.toNat else 0) := by
  cases before : isActiveValidator v old <;> cases now : isActiveValidator v epoch <;>
    simp [before, now] at same ⊢
  simp [reprice, same]

/-- Removing the old contributions before adding the gains cannot underflow. -/
private theorem changes_sum (rows : List (Validator × Nat)) (old next : Validator × Nat → Nat)
    (changed : Validator × Nat → Bool) (same : ∀ r, changed r = false → next r = old r) :
    let affected := rows.filter changed
    let loss := (affected.map fun r => old r - next r).sum
    let gain := (affected.map fun r => next r - old r).sum
    loss ≤ (rows.map old).sum ∧
      (rows.map next).sum + loss = (rows.map old).sum + gain := by
  induction rows with
  | nil => simp
  | cons r rows ih =>
    dsimp only at ih ⊢
    cases test : changed r with
    | false =>
      simp only [List.filter_cons, test, Bool.false_eq_true, ↓reduceIte, List.map_cons,
        List.sum_cons, same r test]
      omega
    | true =>
      simp only [List.filter_cons, test, ↓reduceIte, List.map_cons, List.sum_cons]
      omega

/-- A read at the floor can stay the same even when the gains and losses do not cancel. -/
private theorem same_report {total : Gwei} {raw next gain loss : Nat}
    (ok : report preset raw = .ok total)
    (change : next + loss = raw + gain) :
    report preset next = .ok total ↔
      gain = loss ∨ (total = preset.EFFECTIVE_BALANCE_INCREMENT ∧
        raw + gain ≤ preset.EFFECTIVE_BALANCE_INCREMENT.toNat + loss) := by
  rw [report_ok_iff] at ok ⊢
  rw [← UInt64.toNat_inj]
  have fits := preset.EFFECTIVE_BALANCE_INCREMENT.toNat_lt
  omega

/-- Update the active total across an epoch boundary using the old registry and the new balances.

The old total is always available. The new one can fail on an entering index or on the sum.
-/
theorem getTotalActiveBalance_advanceSlot_of_boundary
    -- One slot advances successfully, before any fork upgrade.
    (ok : advanceSlot config checks state = .ok after)
    -- The next slot begins the next epoch.
    (cross : (getCurrentEpoch after).toNat = (getCurrentEpoch state).toNat + 1)
    -- The active set of the next epoch is already fixed.
    (lookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat) :
    -- All positions and validator records below come from the state before the step.
    let rows := state.validators.data.toList.zipIdx
    let epoch := getCurrentEpoch after
    let active := fun r : Validator × Nat => isActiveValidator r.1 (getCurrentEpoch state)
    let upcoming := fun r : Validator × Nat => isActiveValidator r.1 epoch
    -- Each old position has a balance after the step.
    let balance := fun r : Validator × Nat => (after.balances.data[r.2]?.getD 0).toNat
    let effective := fun r : Validator × Nat => r.1.effectiveBalance.toNat
    -- Crossing a band strictly triggers rounding and the cap for the original credentials.
    let outside := fun r => balance r + preset.downwardBand < effective r ||
      effective r + preset.upwardBand < balance r
    let increment := preset.EFFECTIVE_BALANCE_INCREMENT
    let updated := fun r => if outside r then
      min (balance r - balance r % increment.toNat)
        (maxEffectiveBalanceAtFork preset fork r.1).toNat else effective r
    -- A change of activity or an active balance outside the band can change the total.
    let changes := rows.filter fun r => (active r != upcoming r) || (upcoming r && outside r)
    let prior := fun r => if active r then effective r else 0
    let next := fun r => if upcoming r then updated r else 0
    -- Subtract losses and add gains in Gwei before applying the floor.
    let raw := (rows.map prior).sum
    let loss := (changes.map fun r => prior r - next r).sum
    let gain := (changes.map fun r => next r - prior r).sum
    let revised := raw - loss + gain
    -- Only entrants can fail the position check.
    let entrants := rows.filter fun r => r.1.activationEpoch == epoch && epoch < r.1.exitEpoch
    let fits := entrants.all fun r => r.2 < 2 ^ 64
    -- Success of the slot step implies success of the old read.
    ∃ total, getTotalActiveBalance state = .ok total ∧
      total.toNat = max increment.toNat raw ∧ loss ≤ raw ∧
      -- On failure the index check comes first. A sum overflow reports the exact new sum.
      getTotalActiveBalance after =
        (if fits then
          if 2 ^ 64 ≤ revised then .error (.balanceOverflow revised)
          else .ok (max increment revised.toUInt64)
        else .error (.arith .overflow)) ∧
      -- Reuse the old answer exactly when the changes cancel or both answers use the floor.
      (getTotalActiveBalance after = .ok total ↔
        fits = true ∧ (gain = loss ∨
          (total = increment ∧ raw + gain ≤ increment.toNat + loss))) := by
  intro rows epoch active upcoming balance effective outside increment updated
    changes prior next raw loss gain revised entrants fits
  obtain ⟨total, previous⟩ := (advanceSlot_effectiveBalance_of_boundary ok cross).1
  have checked := getActiveValidatorIndicesChecked_eq_ok_iff.mpr
    (getTotalActiveBalance_eq_ok_iff.mp previous).1
  have oldReport : report preset raw = .ok total :=
    (report_eq checked (previous_sum state)).symm.trans previous
  have kept := (activeKept_advanceSlot ok).mono (le_activityFixedEpoch lookahead cross.le)
  let pick := fun r => (active r != upcoming r) || (upcoming r && outside r)
  have stable : ∀ r, pick r = false → next r = prior r :=
    fun r same => unchanged (v := r.1) (balance := after.balances.data[r.2]?.getD 0)
      (old := getCurrentEpoch state) (epoch := epoch) (fork := fork) (preset := preset) same
  have amounts : loss ≤ raw ∧ (rows.map next).sum + loss = raw + gain :=
    changes_sum rows prior next pick stable
  have value : (rows.map next).sum = revised := by unfold revised; omega
  have change : revised + loss = raw + gain := value ▸ amounts.2
  refine ⟨total, previous, (report_ok_iff.mp oldReport).2, amounts.1, ?_⟩
  have small := entrants_fit previous cross kept
  by_cases h : fits = true
  · have read : getTotalActiveBalance after = report preset revised :=
      report_eq (small.mpr h) ((next_sum ok cross kept).trans value)
    rw [read, same_report oldReport change, h]
    simp only [↓reduceIte, true_and]
    exact ⟨rfl, Iff.rfl⟩
  · have fail := getActiveValidatorIndicesChecked_eq_error
      (mt getActiveValidatorIndicesChecked_eq_ok_iff.mpr (mt small.mp h))
    have read : getTotalActiveBalance after = .error (.arith .overflow) := by
      rw [getTotalActiveBalance, fail]
      rfl
    simp only [read, h, ↓reduceIte, reduceCtorEq, false_and, and_true]

end EthLib.Consensus
