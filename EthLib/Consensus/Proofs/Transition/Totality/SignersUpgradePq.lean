module

public import EthLib.Consensus.Proofs.Transition.Totality.ChainRun
public import EthLib.Consensus.Proofs.Transition.Totality.Signers
public import EthLib.Consensus.Proofs.Transition.Trace
public import EthLib.Consensus.Proofs.Transition.UpgradePq
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.FfgStake
import EthLib.Consensus.Proofs.Transition.SlashedPersistence

/-!
# Proofs: the exits and the signers from the upgrade to PQ

The upgrade to PQ makes each validator without a PQ registration inactive from its epoch on.

In that epoch, no validator exits at the boundary only if each one active before is registered.

Past that epoch, a boundary exit is a registered pre-upgrade exit or was set before the lookahead.

Signers of the previous epoch without a registration can break the bound on the signers.
-/

@[expose] public section

namespace EthLib.Consensus

open EthLib.Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks} {fork : Fork}

/-- Before the epoch of the upgrade, activity along the run is activity before the upgrade.

In that epoch, only the validators that hold a PQ registration stay active. -/
private theorem isActiveAt_of_upgradeToPq {pre : BeaconState preset .hegota}
    {after : BeaconState preset .pq} {last : ForkedBeaconState preset}
    -- A run starts at the state after the upgrade.
    (run : Run config checks ⟨.pq, after⟩ last)
    -- The upgrade succeeds.
    (computed : upgradeToPq config pre = .ok after)
    -- The epoch is at or before the epoch of the upgrade.
    {epoch : Epoch} (within : epoch ≤ getCurrentEpoch pre) (position : Nat) :
    -- Activity before the upgrade, cut in its epoch to the registered validators.
    isActiveAt last.state epoch position = (isActiveAt pre epoch position &&
      (decide (epoch < getCurrentEpoch pre) ||
        (getValidatorPqRegistrations pre).any (·.validatorIndex == position.toUInt64))) := by
  have same : getCurrentEpoch after = getCurrentEpoch pre := by
    unfold getCurrentEpoch
    rw [(upgradeFrame_upgradeToPq computed).slot]
  have kept := activeKept_of_chainSteps run.chainSteps (.inr (Nat.le_refl _)) epoch
    (UInt64.le_trans within (same ▸ getCurrentEpoch_le_activityFixedEpoch after)) position
  rw [kept, ← upgradeToPq_isActiveAt computed]

/-- No exit at the boundary means each unslashed validator active before stays active. -/
private theorem noExitAtBoundary_iff_isActiveAt {state : BeaconState preset fork} :
    NoExitAtBoundary state ↔ ∀ (i : Nat) (v : Validator), state.validators.data[i]? = some v →
      v.slashed = false → isActiveAt state (getPreviousEpoch state) i = true →
        isActiveAt state (getCurrentEpoch state) i = true := by
  constructor
  · intro noExit i v found clean active
    simp only [isActiveAt, found] at active ⊢
    exact noExit.isActiveValidator_currentEpoch (Array.mem_of_getElem? found) clean active
  · intro stay v member clean active exits
    obtain ⟨i, inside, rfl⟩ := Array.getElem_of_mem member
    have found := Array.getElem?_eq_getElem inside
    generalize state.validators.data[i] = v at *
    have now := stay i v found clean (isActiveAt_eq_true_iff.mpr ⟨v, found, active⟩)
    simp only [isActiveAt, found, Option.map_some, Option.getD_some, isActiveValidator,
      Bool.and_eq_true, decide_eq_true_eq, exits] at now
    exact UInt64.lt_irrefl _ now.2

/-- In the epoch of the upgrade after genesis, consider each unslashed validator active before.

No validator exits at the boundary exactly when each such one stays active and is registered. -/
theorem noExitAtBoundary_iff_of_upgradeToPq {pre : BeaconState preset .hegota}
    {after : BeaconState preset .pq} {last : ForkedBeaconState preset}
    -- A run starts at the state after the upgrade.
    (run : Run config checks ⟨.pq, after⟩ last)
    -- The upgrade succeeds.
    (computed : upgradeToPq config pre = .ok after)
    -- The run stays in the epoch of the upgrade.
    (same : getCurrentEpoch last.state = getCurrentEpoch pre)
    -- The epoch of the upgrade is past genesis.
    (late : 0 < (getCurrentEpoch pre).toNat) :
    -- No validator exits at the boundary exactly when
    NoExitAtBoundary last.state ↔
      ∀ (position : Nat) (validator : Validator),
        -- each unslashed validator of the last state that was active in the epoch before
        last.state.validators.data[position]? = some validator → validator.slashed = false →
        isActiveAt pre (getPreviousEpoch pre) position = true →
          -- is active in the epoch of the upgrade by the state before the upgrade,
          isActiveAt pre (getCurrentEpoch pre) position = true ∧
            -- and a PQ registration names it.
            ∃ registration ∈ getValidatorPqRegistrations pre,
              registration.validatorIndex = position.toUInt64 := by
  have previous : getPreviousEpoch last.state = getPreviousEpoch pre := by
    rw [← UInt64.toNat_inj, getPreviousEpoch_toNat, getPreviousEpoch_toNat, same]
  have before : getPreviousEpoch pre < getCurrentEpoch pre := by
    rw [UInt64.lt_iff_toNat_lt, getPreviousEpoch_toNat]
    omega
  rw [noExitAtBoundary_iff_isActiveAt, previous, same]
  refine forall_congr' fun position => forall_congr' fun validator =>
    imp_congr_right fun _ => imp_congr_right fun _ => ?_
  rw [isActiveAt_of_upgradeToPq run computed (UInt64.le_of_lt before),
    isActiveAt_of_upgradeToPq run computed (UInt64.le_refl _), decide_eq_true before,
    decide_eq_false (UInt64.lt_irrefl _), Bool.true_or, Bool.and_true, Bool.false_or,
    Bool.and_eq_true, Array.any_eq_true']
  simp only [beq_iff_eq]

/-- In the epoch of the upgrade, the bound on the signers can fail once the roots are cached.

It fails when the unregistered signers outweigh the active validators that did not sign. -/
theorem not_signersWithinActive_of_upgradeToPq {pre : BeaconState preset .hegota}
    {after : BeaconState preset .pq} {last : ForkedBeaconState preset}
    -- A run starts at the state after the upgrade.
    (run : Run config checks ⟨.pq, after⟩ last)
    -- The upgrade succeeds.
    (computed : upgradeToPq config pre = .ok after)
    -- The run stays in the epoch of the upgrade.
    (same : getCurrentEpoch last.state = getCurrentEpoch pre)
    -- A participation flag.
    (flag : Fin PARTICIPATION_FLAG_WEIGHTS.length)
    {signers : List ValidatorIndex} {total signed left absent : Gwei}
    {cached : BeaconState preset last.fork}
    -- The unslashed validators that set the flag in the previous epoch.
    (signersOk : getUnslashedParticipatingIndices last.state
      (Nat.le_trans (show Fork.altair ≤ .pq by decide) (fork_le_of_chainSteps run.chainSteps))
      flag.val.toUInt64 (getPreviousEpoch last.state) = .ok signers)
    -- The active balance of the last state.
    (totalOk : getTotalActiveBalance last.state = .ok total)
    -- The balance of the signers.
    (signedOk : getTotalBalance last.state signers = .ok signed)
    -- The balance of the signers that no PQ registration names.
    (leftOk : getTotalBalance last.state (signers.filter fun index =>
      !(getValidatorPqRegistrations pre).any (·.validatorIndex == index)) = .ok left)
    -- The balance of the active validators that did not sign.
    (absentOk : getTotalBalance last.state
      ((getActiveValidatorIndices last.state (getCurrentEpoch last.state)).filter fun index =>
        !signers.contains index) = .ok absent)
    -- The unregistered signers outweigh the active validators that did not sign.
    (more : absent < left)
    -- The roots of the slot are cached.
    (cachedOk : processSlot last.state = .ok cached) :
    -- The bound on the signers fails at the cached state.
    ¬ SignersWithinActive config cached := by
  intro within
  obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
  have bounded := (within total totalOk).2 _ flag signers signed signersOk signedOk
  obtain ⟨-, -, totalEq⟩ := getTotalBalance_ok_iff_stake.mp (getTotalActiveBalance_ok totalOk)
  obtain ⟨-, -, signedEq⟩ := getTotalBalance_ok_iff_stake.mp signedOk
  obtain ⟨-, -, leftEq⟩ := getTotalBalance_ok_iff_stake.mp leftOk
  obtain ⟨-, -, absentEq⟩ := getTotalBalance_ok_iff_stake.mp absentOk
  generalize activeEq : getActiveValidatorIndices last.state (getCurrentEpoch last.state) = active
    at *
  have split := Models.stake_add_stake_sdiff
    (w := fun index : ValidatorIndex => balanceAt last.state index.toNat)
    signers.toFinset active.toFinset
  -- The active validators that did not sign are the active ones outside the signers.
  have missing : (active.filter fun index => !signers.contains index).toFinset =
      active.toFinset \ signers.toFinset := by
    ext index
    simp only [List.mem_toFinset, List.mem_filter, Finset.mem_sdiff, Bool.not_eq_true',
      List.contains_eq_mem, decide_eq_false_iff_not]
  -- An unregistered signer is not active in the epoch of the upgrade.
  have gone : (signers.filter fun index =>
      !(getValidatorPqRegistrations pre).any (·.validatorIndex == index)).toFinset ⊆
      signers.toFinset \ active.toFinset := by
    intro index member
    rw [List.mem_toFinset, List.mem_filter, Bool.not_eq_true'] at member
    rw [Finset.mem_sdiff, List.mem_toFinset, List.mem_toFinset]
    refine ⟨member.1, fun isActive => ?_⟩
    rw [← activeEq, mem_getActiveValidatorIndices_iff_isActiveAt] at isActive
    obtain ⟨position, now, rfl⟩ := isActive
    rw [isActiveAt_of_upgradeToPq run computed (by rw [same]; exact UInt64.le_refl _), member.2,
      Bool.or_false, same, Bool.and_eq_true, decide_eq_true_eq] at now
    exact UInt64.lt_irrefl _ now.2
  rw [missing] at absentEq
  have lower := Models.stake_mono
    (w := fun index : ValidatorIndex => balanceAt last.state index.toNat) gone
  have part := Models.stake_mono
    (w := fun index : ValidatorIndex => balanceAt last.state index.toNat)
    (Finset.sdiff_subset (s := signers.toFinset) (t := active.toFinset))
  rw [UInt64.le_iff_toNat_le] at bounded
  rw [UInt64.lt_iff_toNat_lt] at more
  omega


/-- An epoch at most the lookahead after the current one is within the activity-fixed epoch. -/
private theorem le_activityFixedEpoch_of_near (state : BeaconState preset fork) {epoch : Epoch}
    -- The epoch is within the lookahead of the current epoch.
    (near : epoch.toNat ≤ (getCurrentEpoch state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat) :
    -- The epoch is at or before the activity-fixed epoch of the state.
    epoch ≤ activityFixedEpoch state := by
  rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat]
  have := UInt64.toNat_lt epoch
  omega

/-- Along a run from PQ, activity up to the lookahead ahead stays as at the start. -/
private theorem isActiveAt_of_run_from_pq {x y : ForkedBeaconState preset}
    -- A run starting at or after PQ.
    (run : Run config checks x y) (pq : .pq ≤ x.fork) {epoch : Epoch}
    -- The epoch is within the lookahead of the starting epoch.
    (near : epoch.toNat ≤ (getCurrentEpoch x.state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat)
    (position : Nat) :
    -- Activity at that epoch is unchanged along the run.
    isActiveAt y.state epoch position = isActiveAt x.state epoch position :=
  activeKept_of_chainSteps run.chainSteps (.inr pq) epoch
    (le_activityFixedEpoch_of_near x.state near) position

/-- The upgrade to PQ keeps the current epoch. -/
private theorem getCurrentEpoch_upgradeToPq {pre : BeaconState preset .hegota}
    {after : BeaconState preset .pq}
    -- The upgrade succeeds.
    (computed : upgradeToPq config pre = .ok after) :
    -- The current epoch is unchanged.
    getCurrentEpoch after = getCurrentEpoch pre := by
  unfold getCurrentEpoch
  rw [(upgradeFrame_upgradeToPq computed).slot]

/-- The upgrade to PQ keeps the slashed flag of each validator. -/
private theorem slashed_of_pqMigrated {pre : BeaconState preset .hegota} {index : ValidatorIndex}
    {v m : Validator}
    -- The validator migrated across the PQ upgrade.
    (holds : PqMigrated config pre index v m) :
    -- Its slashed flag is unchanged.
    m.slashed = v.slashed := by
  unfold PqMigrated at holds
  cases data : (validatorPqData pre)[index]? with
  | some pqData =>
    rw [data] at holds
    dsimp only at holds
    subst holds
    rfl
  | none =>
    rw [data] at holds
    dsimp only at holds
    obtain ⟨-, rfl⟩ := holds
    rfl

/-- Being named by a PQ registration, as a boolean and as a proposition. -/
private theorem any_pqRegistration_eq_true_iff {pre : BeaconState preset .hegota}
    {position : Nat} :
    -- The boolean check holds exactly when a registration names the position.
    (getValidatorPqRegistrations pre).any (·.validatorIndex == position.toUInt64) = true ↔
      ∃ registration ∈ getValidatorPqRegistrations pre,
        registration.validatorIndex = position.toUInt64 := by
  rw [Array.any_eq_true']
  simp only [beq_iff_eq]

/-- Past the epoch of the upgrade, a validator exits at the last boundary in one of two ways.

Either it had that exit before the upgrade and a PQ registration names it.

Or a step of the run set that exit more than the lookahead before the last epoch. -/
theorem exitEpoch_origin_of_upgradeToPq {pre : BeaconState preset .hegota}
    {after : BeaconState preset .pq} {last : ForkedBeaconState preset}
    -- A run starts at the state after the upgrade.
    (run : Run config checks ⟨.pq, after⟩ last)
    -- The upgrade succeeds.
    (computed : upgradeToPq config pre = .ok after)
    -- The run ends strictly after the epoch of the upgrade.
    (past : getCurrentEpoch pre < getCurrentEpoch last.state)
    (position : Nat) (validator : Validator)
    -- The validator is at `position` in the last state.
    (found : last.state.validators.data[position]? = some validator)
    -- It was active in the epoch before the last one.
    (active : isActiveValidator validator (getPreviousEpoch last.state) = true)
    -- Its exit epoch is the last epoch.
    (exits : validator.exitEpoch = getCurrentEpoch last.state) :
    -- Case 1: it already had that exit before the upgrade and holds a PQ registration.
    ((∃ old, pre.validators.data[position]? = some old ∧
        old.exitEpoch = validator.exitEpoch) ∧
      ∃ registration ∈ getValidatorPqRegistrations pre,
        registration.validatorIndex = position.toUInt64) ∨
    -- Case 2: a step of the run set that exit more than the lookahead before the last epoch.
    ∃ (u w : ForkedBeaconState preset) (step : Step config checks u w), run.Contains step ∧
      (getCurrentEpoch u.state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat <
        (getCurrentEpoch last.state).toNat ∧
      (∀ old, u.state.validators.data[position]? = some old →
        old.exitEpoch ≠ validator.exitEpoch) ∧
      ∃ set, w.state.validators.data[position]? = some set ∧
        set.exitEpoch = validator.exitEpoch := by
  have pastNat := UInt64.lt_iff_toNat_lt.mp past
  have previous := getPreviousEpoch_toNat last.state
  by_cases start : ∃ m, after.validators.data[position]? = some m ∧
      m.exitEpoch = validator.exitEpoch
  · -- The exit was there right after the upgrade, so the validator was there before it.
    left
    obtain ⟨m, mFound, mExit⟩ := start
    have inside : position < pre.validators.data.size := by
      rw [← upgradeToPq_validators_size computed]
      exact (Array.getElem?_eq_some_iff.mp mFound).1
    have oldFound := Array.getElem?_eq_getElem inside
    generalize pre.validators.data[position] = old at oldFound
    obtain ⟨migrated, read, holds⟩ := upgradeToPq_validator computed oldFound
    obtain rfl : migrated = m := Option.some.inj (read.symm.trans mFound)
    by_cases named : ∃ registration ∈ getValidatorPqRegistrations pre,
        registration.validatorIndex = position.toUInt64
    · -- A registered validator keeps its epochs.
      refine ⟨⟨old, oldFound, ?_⟩, named⟩
      rw [← mExit]
      unfold PqMigrated at holds
      cases data : (validatorPqData pre)[position.toUInt64]? with
      | some pqData =>
        rw [data] at holds
        dsimp only at holds
        subst holds
        rfl
      | none =>
        obtain ⟨registration, member, same⟩ := named
        exact absurd same (validatorPqData_getElem?_eq_none.mp data registration member)
    · -- An unregistered one exits by the epoch of the upgrade, before the last epoch.
      obtain ⟨moved, movedRead, movedExit, -⟩ := upgradeToPq_exit_of_unregistered computed
        oldFound fun registration member same => named ⟨registration, member, same⟩
      obtain rfl : moved = migrated := Option.some.inj (movedRead.symm.trans read)
      have low : (min old.exitEpoch (getCurrentEpoch pre)).toNat ≤ (getCurrentEpoch pre).toNat := by
        simp only [min]
        split
        · exact UInt64.le_iff_toNat_le.mp ‹_›
        · exact Nat.le_refl _
      rw [← movedExit, mExit, exits] at low
      omega
  · -- Otherwise some step of the run set it.
    right
    obtain ⟨u, w, head, step, post, split, missing, held⟩ := run.split_at_flip
      (fun z => ∃ m, z.state.validators.data[position]? = some m ∧
        m.exitEpoch = validator.exitEpoch) start ⟨validator, found, rfl⟩
    refine ⟨u, w, step, ?_, ?_, fun old read same => missing ⟨old, read, same⟩, held⟩
    · rw [split]
      exact (Run.contains_append _ _ _).mpr (.inl (.last _ _))
    · -- A step that late leaves activity up to the last epoch as it was at its start.
      apply Nat.lt_of_not_le
      intro near
      have pq : .pq ≤ u.fork := fork_le_of_chainSteps head.chainSteps
      have tail := (Run.nil.snoc step).append post
      have before := isActiveAt_of_run_from_pq tail pq (epoch := getPreviousEpoch last.state)
        (by omega) position
      have now := isActiveAt_of_run_from_pq tail pq (epoch := getCurrentEpoch last.state) near
        position
      have wasActive : isActiveAt last.state (getPreviousEpoch last.state) position = true := by
        simp only [isActiveAt, found, Option.map_some, Option.getD_some, active]
      have gone : isActiveAt last.state (getCurrentEpoch last.state) position = false := by
        simp only [isActiveAt, found, Option.map_some, Option.getD_some, isActiveValidator,
          exits, UInt64.lt_irrefl, decide_false, Bool.and_false]
      rw [before] at wasActive
      rw [now] at gone
      obtain ⟨v, vFound, vActive⟩ := isActiveAt_eq_true_iff.mp wasActive
      simp only [isActiveAt, vFound, Option.map_some, Option.getD_some, isActiveValidator,
        Bool.and_eq_false_iff, decide_eq_false_iff_not] at gone
      simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at vActive
      apply missing ⟨v, vFound, ?_⟩
      rw [exits]
      apply UInt64.toNat_inj.mp
      rw [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] at vActive
      rcases gone with gone | gone
      · rw [UInt64.le_iff_toNat_le] at gone
        omega
      · rw [UInt64.lt_iff_toNat_lt] at gone
        omega

/-- Within the lookahead past the upgrade, the registered pre-upgrade validators decide exits. -/
theorem noExitAtBoundary_iff_of_upgradeToPq_within {pre : BeaconState preset .hegota}
    {after : BeaconState preset .pq} {last : ForkedBeaconState preset}
    -- A run starts at the state after the upgrade.
    (run : Run config checks ⟨.pq, after⟩ last)
    -- The upgrade succeeds.
    (computed : upgradeToPq config pre = .ok after)
    -- The run ends strictly after the epoch of the upgrade.
    (past : getCurrentEpoch pre < getCurrentEpoch last.state)
    -- The last epoch is within the lookahead of the upgrade epoch.
    (near : (getCurrentEpoch last.state).toNat ≤
      (getCurrentEpoch pre).toNat + preset.MAX_SEED_LOOKAHEAD.toNat) :
    -- No validator exits at the boundary exactly when
    NoExitAtBoundary last.state ↔
      ∀ (position : Nat) (validator : Validator),
        -- each unslashed validator of the last state that holds a PQ registration
        last.state.validators.data[position]? = some validator → validator.slashed = false →
        (∃ registration ∈ getValidatorPqRegistrations pre,
          registration.validatorIndex = position.toUInt64) →
        -- and was active in the previous epoch by the pre-upgrade registry
        isActiveAt pre (getPreviousEpoch last.state) position = true →
          -- is active in the current epoch by the pre-upgrade registry.
          isActiveAt pre (getCurrentEpoch last.state) position = true := by
  have pastNat := UInt64.lt_iff_toNat_lt.mp past
  have previous := getPreviousEpoch_toNat last.state
  have epoch := getCurrentEpoch_upgradeToPq computed
  -- Each of the two epochs is in the window and at or after the epoch of the upgrade.
  have read (e : Epoch) (low : getCurrentEpoch pre ≤ e)
      (high : e.toNat ≤ (getCurrentEpoch last.state).toNat) (position : Nat) :
      isActiveAt last.state e position = (isActiveAt pre e position &&
        (getValidatorPqRegistrations pre).any (·.validatorIndex == position.toUInt64)) := by
    have kept := isActiveAt_of_run_from_pq run (Nat.le_refl _) (epoch := e)
      (by dsimp only; rw [epoch]; omega) position
    rw [kept, upgradeToPq_isActiveAt computed, decide_eq_false (UInt64.not_lt.mpr low),
      Bool.false_or]
  have lowPrev : getCurrentEpoch pre ≤ getPreviousEpoch last.state := by
    rw [UInt64.le_iff_toNat_le]
    omega
  rw [noExitAtBoundary_iff_isActiveAt]
  refine forall_congr' fun position => forall_congr' fun validator =>
    imp_congr_right fun _ => imp_congr_right fun _ => ?_
  rw [read _ lowPrev (by omega), read _ (UInt64.le_of_lt past) (Nat.le_refl _),
    ← any_pqRegistration_eq_true_iff]
  cases (getValidatorPqRegistrations pre).any (·.validatorIndex == position.toUInt64) <;> simp

/-- From the upgrade, no state of a prefix has an exit at its boundary under three conditions. -/
private theorem noExitAtBoundary_along_upgradeToPq {pre : BeaconState preset .hegota}
    {after : BeaconState preset .pq} {last x : ForkedBeaconState preset}
    -- The full run and a prefix ending at `x`.
    (run : Run config checks ⟨.pq, after⟩ last) (head : Run config checks ⟨.pq, after⟩ x)
    -- Every step of the prefix is a step of the full run.
    (inside : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      head.Contains step → run.Contains step)
    -- The prefix ends no later than the full run.
    (high : (getCurrentEpoch x.state).toNat ≤ (getCurrentEpoch last.state).toNat)
    -- The upgrade succeeds past genesis.
    (computed : upgradeToPq config pre = .ok after) (late : 0 < (getCurrentEpoch pre).toNat)
    -- In the upgrade epoch, each unslashed validator active before stays active and registers.
    (registered : ∀ (position : Nat) (old : Validator),
      pre.validators.data[position]? = some old → old.slashed = false →
      isActiveAt pre (getPreviousEpoch pre) position = true →
        isActiveAt pre (getCurrentEpoch pre) position = true ∧
          ∃ registration ∈ getValidatorPqRegistrations pre,
            registration.validatorIndex = position.toUInt64)
    -- No registered validator exits after the upgrade epoch and by the last epoch.
    (unscheduled : ∀ (position : Nat) (old : Validator),
      pre.validators.data[position]? = some old →
      (∃ registration ∈ getValidatorPqRegistrations pre,
        registration.validatorIndex = position.toUInt64) →
      getCurrentEpoch pre < old.exitEpoch → getCurrentEpoch last.state < old.exitEpoch)
    -- No step more than the lookahead before the last epoch sets an exit by the last epoch.
    (unset : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      run.Contains step →
      (getCurrentEpoch u.state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat <
        (getCurrentEpoch last.state).toNat →
      ∀ (position : Nat) (set : Validator), w.state.validators.data[position]? = some set →
      (∀ old, u.state.validators.data[position]? = some old → old.exitEpoch ≠ set.exitEpoch) →
        getCurrentEpoch last.state < set.exitEpoch) :
    -- No validator exits at the boundary of `x`.
    NoExitAtBoundary x.state := by
  have low := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps head.chainSteps)
  dsimp only at low
  rw [getCurrentEpoch_upgradeToPq computed] at low
  by_cases same : getCurrentEpoch x.state = getCurrentEpoch pre
  · -- In the epoch of the upgrade, the registrations decide.
    apply (noExitAtBoundary_iff_of_upgradeToPq head computed same late).mpr
    intro position validator found clean wasActive
    obtain ⟨old, oldFound, -⟩ := isActiveAt_eq_true_iff.mp wasActive
    apply registered position old oldFound _ wasActive
    -- The validator is unslashed before the upgrade, since a slashed flag stays.
    cases flag : old.slashed
    · rfl
    · obtain ⟨migrated, read, holds⟩ := upgradeToPq_validator computed oldFound
      obtain ⟨w, wFound, marked⟩ := head.slashedPersistence position migrated read
        ((slashed_of_pqMigrated holds).trans flag)
      rw [found, Option.some.injEq] at wFound
      subst wFound
      rw [clean] at marked
      cases marked
  · -- Past it, the origin of a boundary exit is excluded by the hypotheses.
    have past : getCurrentEpoch pre < getCurrentEpoch x.state := by
      rw [UInt64.lt_iff_toNat_lt]
      have ne : (getCurrentEpoch x.state).toNat ≠ (getCurrentEpoch pre).toNat :=
        fun equal => same (UInt64.toNat_inj.mp equal)
      omega
    intro validator mem clean active exits
    obtain ⟨position, here, rfl⟩ := Array.getElem_of_mem mem
    have found := Array.getElem?_eq_getElem here
    rcases exitEpoch_origin_of_upgradeToPq head computed past position _ found active exits with
      ⟨⟨old, oldFound, oldExit⟩, named⟩ | ⟨u, w, step, contained, early, kept, set, setFound,
        setExit⟩
    · have later := unscheduled position old oldFound named
        (by rw [oldExit, exits]; exact past)
      rw [oldExit, exits, UInt64.lt_iff_toNat_lt] at later
      omega
    · have later := unset step (inside step contained) (by omega) position set setFound
        (fun old read equal => kept old read (equal.trans setExit))
      rw [setExit, exits, UInt64.lt_iff_toNat_lt] at later
      omega

/-- From the upgrade, the last state of a run has no exit at its boundary under three conditions.

In the upgrade epoch, each unslashed validator active before stays active and registers.

No registered validator exits after that epoch and by the last epoch, and no early step sets one. -/
theorem noExitAtBoundary_of_upgradeToPq {pre : BeaconState preset .hegota}
    {after : BeaconState preset .pq} {last : ForkedBeaconState preset}
    -- A run starts at the state after the upgrade.
    (run : Run config checks ⟨.pq, after⟩ last)
    -- The upgrade succeeds past genesis.
    (computed : upgradeToPq config pre = .ok after) (late : 0 < (getCurrentEpoch pre).toNat)
    -- In the upgrade epoch, each unslashed validator active before stays active and registers.
    (registered : ∀ (position : Nat) (old : Validator),
      pre.validators.data[position]? = some old → old.slashed = false →
      isActiveAt pre (getPreviousEpoch pre) position = true →
        isActiveAt pre (getCurrentEpoch pre) position = true ∧
          ∃ registration ∈ getValidatorPqRegistrations pre,
            registration.validatorIndex = position.toUInt64)
    -- No registered validator exits after the upgrade epoch and by the last epoch.
    (unscheduled : ∀ (position : Nat) (old : Validator),
      pre.validators.data[position]? = some old →
      (∃ registration ∈ getValidatorPqRegistrations pre,
        registration.validatorIndex = position.toUInt64) →
      getCurrentEpoch pre < old.exitEpoch → getCurrentEpoch last.state < old.exitEpoch)
    -- No step more than the lookahead before the last epoch sets an exit by the last epoch.
    (unset : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      run.Contains step →
      (getCurrentEpoch u.state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat <
        (getCurrentEpoch last.state).toNat →
      ∀ (position : Nat) (set : Validator), w.state.validators.data[position]? = some set →
      (∀ old, u.state.validators.data[position]? = some old → old.exitEpoch ≠ set.exitEpoch) →
        getCurrentEpoch last.state < set.exitEpoch) :
    -- No validator exits at the boundary of the last state.
    NoExitAtBoundary last.state :=
  noExitAtBoundary_along_upgradeToPq run run (fun _ contained => contained) (Nat.le_refl _)
    computed late registered unscheduled unset

/-- From the upgrade, the signers fit the active balance at each epoch end of a run.

In the upgrade epoch, each unslashed validator active before stays active and registers.

No registered validator exits after that epoch and by the last epoch, and no early step sets one. -/
theorem signersAtEnds_of_upgradeToPq {pre : BeaconState preset .hegota}
    {after : BeaconState preset .pq} {last : ForkedBeaconState preset}
    -- A run starts at the state after the upgrade.
    (run : Run config checks ⟨.pq, after⟩ last)
    -- The upgrade succeeds past genesis.
    (computed : upgradeToPq config pre = .ok after) (late : 0 < (getCurrentEpoch pre).toNat)
    -- In the upgrade epoch, each unslashed validator active before stays active and registers.
    (registered : ∀ (position : Nat) (old : Validator),
      pre.validators.data[position]? = some old → old.slashed = false →
      isActiveAt pre (getPreviousEpoch pre) position = true →
        isActiveAt pre (getCurrentEpoch pre) position = true ∧
          ∃ registration ∈ getValidatorPqRegistrations pre,
            registration.validatorIndex = position.toUInt64)
    -- No registered validator exits after the upgrade epoch and by the last epoch.
    (unscheduled : ∀ (position : Nat) (old : Validator),
      pre.validators.data[position]? = some old →
      (∃ registration ∈ getValidatorPqRegistrations pre,
        registration.validatorIndex = position.toUInt64) →
      getCurrentEpoch pre < old.exitEpoch → getCurrentEpoch last.state < old.exitEpoch)
    -- No step more than the lookahead before the last epoch sets an exit by the last epoch.
    (unset : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      run.Contains step →
      (getCurrentEpoch u.state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat <
        (getCurrentEpoch last.state).toNat →
      ∀ (position : Nat) (set : Validator), w.state.validators.data[position]? = some set →
      (∀ old, u.state.validators.data[position]? = some old → old.exitEpoch ≠ set.exitEpoch) →
        getCurrentEpoch last.state < set.exitEpoch) :
    -- The signers fit the active balance at each epoch end of the run.
    run.SignersAtEnds := by
  have noExit : ∀ {before next : ForkedBeaconState preset}
      (ok : advanceSlotAcross config checks before = .ok next), run.Contains (.slot ok) →
      (before.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
        NoExitAtBoundary before.state := by
    intro before next ok member _
    obtain ⟨head, post, split⟩ := run.contains_split (.slot ok) member
    refine noExitAtBoundary_along_upgradeToPq run head (fun step contained => ?_) ?_ computed
      late registered unscheduled unset
    · rw [split]
      exact (Run.contains_append _ _ _).mpr (.inl (.earlier contained _))
    · exact UInt64.le_iff_toNat_le.mp
        (currentEpoch_le_of_chainSteps ((Run.nil.snoc (.slot ok)).append post).chainSteps)
  intro u w step member
  exact run.signersAtEnds_of_noExitAtBoundary
    (fun before => absurd before (by dsimp only; decide))
    (.of_altair (by dsimp only; decide) _) noExit step member

end EthLib.Consensus
