module

public import EthLib.Consensus.Proofs.Transition.RewardDeltas
public import EthLib.Consensus.Transition.EpochParticipation
import EthLib.Consensus.Proofs.Transition.Totality.SyncCommittee

/-!
# Proofs: the Altair epoch steps of flags, scores and sync committees

The rotation of the flags moves the current flags to the previous epoch.

It then gives each validator an empty set of flags for the current epoch.

The sync committee update moves the next committee to the current one, only at a period's end.

There it stores as the next committee a draw from the state with that new current committee.

The inactivity scores change nothing in the first epoch, and keep one score per entry.

After the first epoch, each eligible validator gets its next score, and the other scores stay.

- An unslashed validator with the previous target flag loses one point, stopping at zero.
- The other eligible validators gain the score bias.
- Outside a leak each of those scores then loses the recovery rate, stopping at zero.

None of these steps changes the size of the registry or of the balances.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {state after : BeaconState preset fork}

/-- After the rotation, the previous flags are the current flags from before. -/
theorem processParticipationFlagUpdates_previous (altair : .altair ≤ fork) :
    (processParticipationFlagUpdates state altair).previousEpochParticipation altair =
      state.currentEpochParticipation altair :=
  rfl

/-- After the rotation, each validator has an empty set of flags for the current epoch. -/
theorem processParticipationFlagUpdates_current (altair : .altair ≤ fork) :
    ((processParticipationFlagUpdates state altair).currentEpochParticipation altair).data =
      Array.replicate state.validators.data.size 0 :=
  rfl

/-- The rotation keeps the sizes of the registry and the balances. -/
theorem sameSizes_processParticipationFlagUpdates (altair : .altair ≤ fork) :
    SameSizes state (processParticipationFlagUpdates state altair) :=
  SameSizes.refl state

/-- Outside the last epoch of a period, the sync committee update changes nothing. -/
theorem processSyncCommitteeUpdates_inside {altair : .altair ≤ fork ∧ fork < .pq} {next : Epoch}
    (nextOk : addChecked (getCurrentEpoch state) 1 = .ok next)
    (inside : next % preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD ≠ 0) :
    processSyncCommitteeUpdates state altair = .ok state := by
  simp [processSyncCommitteeUpdates, liftAccessor, liftArith, nextOk, inside, bind, Except.bind,
    Except.mapError, pure, Except.pure]

/-- After a successful sync committee update at a period's end, the next committee is current. -/
theorem processSyncCommitteeUpdates_current {altair : .altair ≤ fork ∧ fork < .pq} {next : Epoch}
    (nextOk : addChecked (getCurrentEpoch state) 1 = .ok next)
    (boundary : next % preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD = 0)
    (computed : processSyncCommitteeUpdates state altair = .ok after) :
    after.currentSyncCommittee altair = state.nextSyncCommittee altair := by
  simp only [processSyncCommitteeUpdates, liftAccessor, liftArith, nextOk, boundary, bind,
    Except.bind, Except.mapError, ↓reduceIte] at computed
  split at computed
  · cases computed
  · cases computed
    rfl

/-- After a successful sync committee update at a period's end, the next committee is a new draw.

The draw reads the state whose current committee is already the old next committee. -/
theorem processSyncCommitteeUpdates_next {altair : .altair ≤ fork ∧ fork < .pq}
    (boundary : (getCurrentEpoch state + 1) % preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD = 0)
    (computed : processSyncCommitteeUpdates state altair = .ok after) :
    getNextSyncCommittee
        { state with currentSyncCommittee := fun _ => state.nextSyncCommittee altair } =
      .ok (after.nextSyncCommittee altair).value := by
  unfold processSyncCommitteeUpdates at computed
  simp only [bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨epoch, epochOk, computed⟩ := computed
  -- The next epoch that the update computes is the wrapping sum, since the update succeeds.
  rw [liftArith, mapError_ok_iff, addChecked_ok_iff] at epochOk
  have sum : epoch = getCurrentEpoch state + 1 :=
    UInt64.toNat_inj.mp (epochOk.2.trans (toNat_add_of_lt epochOk.1).symm)
  subst sum
  simp only [boundary, ↓reduceIte, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
    Except.ok.injEq] at computed
  obtain ⟨drawn, drawnOk, same⟩ := computed
  subst same
  exact drawnOk

/-- A successful sync committee update computes the next epoch without wrapping. -/
theorem processSyncCommitteeUpdates_epoch {altair : .altair ≤ fork ∧ fork < .pq}
    (computed : processSyncCommitteeUpdates state altair = .ok after) :
    addChecked (getCurrentEpoch state) 1 = .ok (getCurrentEpoch state + 1) := by
  unfold processSyncCommitteeUpdates at computed
  simp only [bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨epoch, epochOk, _⟩ := computed
  rw [liftArith, mapError_ok_iff] at epochOk
  have sum := addChecked_ok_iff.mp epochOk
  have same : epoch = getCurrentEpoch state + 1 :=
    UInt64.toNat_inj.mp (sum.2.trans (toNat_add_of_lt sum.1).symm)
  subst same
  exact epochOk

/-- The sync committee update fails exactly when the next epoch overflows or a needed draw fails. -/
theorem processSyncCommitteeUpdates_eq_error_iff
    -- The fork is Altair or later, and before PQ.
    {altair : .altair ≤ fork ∧ fork < .pq}
    -- The error is any error of a transition.
    {error : TransitionError} :
    -- The update fails with `error` exactly in one of two cases.
    processSyncCommitteeUpdates state altair = .error error ↔
      -- In the first case, the error is the overflow of a 64-bit sum.
      (error = .accessor (.arith .overflow) ∧
        -- The current epoch is the largest 64-bit value, so the next epoch overflows.
        (getCurrentEpoch state).toNat + 1 = 2 ^ 64) ∨
      -- In the second case, the next epoch fits in 64 bits.
      ((getCurrentEpoch state).toNat + 1 < 2 ^ 64 ∧
        -- The next epoch starts a period of sync committees.
        ((getCurrentEpoch state).toNat + 1) %
          preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat = 0 ∧
        -- The draw of the next committee from the state before the update fails with `error`.
        liftAccessor (getNextSyncCommittee state) = .error error) := by
  by_cases fits : (getCurrentEpoch state).toNat + 1 < 2 ^ 64
  · have noOverflow : (getCurrentEpoch state).toNat + 1 ≠ 2 ^ 64 := by omega
    -- The next epoch starts a period by its 64-bit value exactly when it does by its number.
    have boundaryIff : (getCurrentEpoch state + 1) % preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD = 0 ↔
        ((getCurrentEpoch state).toNat + 1) %
          preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat = 0 := by
      rw [← UInt64.toNat_inj, UInt64.toNat_mod, toNat_add_of_lt (by simpa using fits)]
      simp
    -- The draw reads neither committee, so the new current committee does not change it.
    have sameDraw := getNextSyncCommittee_eq_of_eq (state := state)
      (other := { state with currentSyncCommittee := fun _ => state.nextSyncCommittee altair })
      rfl rfl rfl Iff.rfl
    unfold processSyncCommitteeUpdates
    simp only [liftAccessor_liftArith_addChecked_one_ok fits, ok_bind, noOverflow, and_false,
      false_or, fits, true_and, ← boundaryIff]
    split
    · next boundary =>
      -- At the start of a period, the update fails exactly when the draw fails.
      simp only [boundary, true_and, sameDraw, bind_eq_error_iff, pure, Except.pure, reduceCtorEq,
        and_false, exists_false, or_false]
    · next inside =>
      -- Inside a period, the update keeps the state and does not fail.
      simp [inside, pure, Except.pure]
  · have overflow : (getCurrentEpoch state).toNat + 1 = 2 ^ 64 := by
      have := (getCurrentEpoch state).toNat_lt
      omega
    unfold processSyncCommitteeUpdates
    rw [liftAccessor_liftArith_addChecked_one_error overflow]
    simp [bind, Except.bind, overflow, eq_comm]

/-- Outside the last epoch of a period, a successful sync committee update changes nothing. -/
theorem processSyncCommitteeUpdates_eq_of_inside {altair : .altair ≤ fork ∧ fork < .pq}
    (inside : (getCurrentEpoch state + 1) % preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD ≠ 0)
    (computed : processSyncCommitteeUpdates state altair = .ok after) : after = state :=
  Except.ok.inj (computed.symm.trans
    (processSyncCommitteeUpdates_inside (processSyncCommitteeUpdates_epoch computed) inside))

/-- In the last epoch of a period, the update makes the next committee current. -/
theorem processSyncCommitteeUpdates_boundary
    -- The fork is Altair or later.
    {altair : .altair ≤ fork ∧ fork < .pq} {next : Epoch}
    {drawn : SyncCommittee preset}
    -- The epoch after that of `state` is `next`, with no overflow.
    (nextOk : addChecked (getCurrentEpoch state) 1 = .ok next)
    -- The epoch `next` starts a sync committee period.
    (boundary : next % preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD = 0)
    -- The draw of the next sync committee from `state` is `drawn`.
    (drawOk : getNextSyncCommittee state = .ok drawn) :
    -- The update succeeds and changes only the two committees.
    processSyncCommitteeUpdates state altair =
      .ok { state with
        -- The next committee of `state` becomes the current committee.
        currentSyncCommittee := fun _ => state.nextSyncCommittee altair
        -- The committee `drawn` becomes the next committee.
        nextSyncCommittee := fun _ => Serialization.Ssz.Rooted.of drawn } := by
  -- The draw reads neither committee, so the new current committee does not change it.
  have sameDraw := getNextSyncCommittee_eq_of_eq (state := state)
    (other := { state with currentSyncCommittee := fun _ => state.nextSyncCommittee altair })
    rfl rfl rfl Iff.rfl
  simp only [processSyncCommitteeUpdates, liftAccessor, liftArith, nextOk, boundary, bind,
    Except.bind, Except.mapError, ↓reduceIte, sameDraw, drawOk, pure, Except.pure]

/-- In the last epoch of a period, a successful update stores the draw from the state before it. -/
theorem processSyncCommitteeUpdates_draw {altair : .altair ≤ fork ∧ fork < .pq}
    (boundary : (getCurrentEpoch state + 1) % preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD = 0)
    (computed : processSyncCommitteeUpdates state altair = .ok after) :
    getNextSyncCommittee state = .ok (after.nextSyncCommittee altair).value :=
  -- The draw reads neither committee, so the new current committee does not change it.
  (getNextSyncCommittee_eq_of_eq (state := state)
    (other := { state with currentSyncCommittee := fun _ => state.nextSyncCommittee altair })
    rfl rfl rfl Iff.rfl).symm.trans (processSyncCommitteeUpdates_next boundary computed)

/-- In the last epoch of a period, a second sync committee update makes the new draw current.

It draws the same committee again, so both committees are then that draw.

The slot loop runs epoch processing once per epoch, so it applies this update at most once there. -/
theorem processSyncCommitteeUpdates_twice {altair : .altair ≤ fork ∧ fork < .pq}
    (boundary : (getCurrentEpoch state + 1) % preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD = 0)
    (computed : processSyncCommitteeUpdates state altair = .ok after) :
    processSyncCommitteeUpdates after altair =
      .ok { after with currentSyncCommittee := fun _ => after.nextSyncCommittee altair } := by
  have nextOk := processSyncCommitteeUpdates_epoch computed
  have drawOk := processSyncCommitteeUpdates_draw boundary computed
  generalize (after.nextSyncCommittee altair).value = drawn at drawOk
  -- The first update has the closed form of the last epoch of a period.
  obtain rfl := Except.ok.inj
    (computed.symm.trans (processSyncCommitteeUpdates_boundary nextOk boundary drawOk))
  -- The state after it has the slot, validators and mixes of the state before, so the same draw.
  exact processSyncCommitteeUpdates_boundary nextOk boundary
    ((getNextSyncCommittee_eq_of_eq rfl rfl rfl Iff.rfl).trans drawOk)

/-- The sync committee update keeps the sizes of the registry and the balances. -/
theorem sameSizes_processSyncCommitteeUpdates {altair : .altair ≤ fork ∧ fork < .pq}
    (computed : processSyncCommitteeUpdates state altair = .ok after) : SameSizes state after := by
  unfold processSyncCommitteeUpdates at computed
  simp only [bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨_, _, computed⟩ := computed
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, _, same⟩ := computed
    subst same
    exact SameSizes.refl _
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact SameSizes.refl _

/-- One score update keeps the number of scores. -/
theorem updateInactivityScore_size {config : Config} {hit : Except TransitionError (Array Bool)}
    {leaking : Except TransitionError Bool} {scores scores' : InactivityScores preset fork}
    {index : ValidatorIndex}
    (computed : updateInactivityScore config hit leaking scores index = .ok scores') :
    scores'.data.size = scores.data.size := by
  simp only [updateInactivityScore, bind_ok_iff] at computed
  obtain ⟨_, _, computed⟩ := computed
  split at computed
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, _, same⟩ := computed
    subst same
    simp
  · simp [throw, throwThe, MonadExceptOf.throw] at computed

/-- In the first epoch, the inactivity scores change nothing. -/
theorem processInactivityUpdates_genesis {config : Config} (altair : .altair ≤ fork)
    (genesis : getCurrentEpoch state = GENESIS_EPOCH) :
    processInactivityUpdates config state altair = .ok state := by
  simp [processInactivityUpdates, genesis, pure, Except.pure]

/-- The inactivity scores update keeps the number of scores.

It also keeps the sizes of the registry and the balances. -/
theorem processInactivityUpdates_sizes {config : Config} {altair : .altair ≤ fork}
    (computed : processInactivityUpdates config state altair = .ok after) :
    SameSizes state after ∧
      (after.inactivityScores altair).data.size = (state.inactivityScores altair).data.size := by
  unfold processInactivityUpdates at computed
  split at computed
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨SameSizes.refl _, rfl⟩
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, _, scores, folded, same⟩ := computed
    subst same
    refine ⟨SameSizes.refl _, ?_⟩
    exact foldlM_ok_rel (fun a b : InactivityScores preset fork => b.data.size = a.data.size)
      (fun _ => rfl) (fun one two => two.trans one)
      (fun _ _ _ ok => updateInactivityScore_size ok) folded

/-! ## The value of each inactivity score

The value of each score needs a registry within its limit.
-/

/-- Take a score update that succeeds, with a leak test that has a result.

A hit loses one point, and a miss gains the score bias.

Outside a leak the score then loses the recovery rate.

Each subtraction stops at zero. -/
theorem nextInactivityScore_toNat {config : Config} {hit leak : Bool} {score score' : UInt64}
    (computed : nextInactivityScore config hit (.ok leak) score = .ok score') :
    score'.toNat = (if hit then score.toNat - 1
        else score.toNat + config.INACTIVITY_SCORE_BIAS.toNat) -
      if leak then 0 else config.INACTIVITY_SCORE_RECOVERY_RATE.toNat := by
  unfold nextInactivityScore at computed
  cases hit
  · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok_iff] at computed
    obtain ⟨changed, first, _, same, computed⟩ := computed
    cases same
    simp only [liftAccessor_ok, liftArith, mapError_ok_iff, addChecked_ok_iff] at first
    simp only [pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    cases leak
    · simp only [Bool.false_eq_true, ↓reduceIte, toNat_saturatingSub, first.2]
    · simp only [↓reduceIte, Bool.false_eq_true, Nat.sub_zero, first.2]
  · simp only [↓reduceIte, bind_ok_iff] at computed
    obtain ⟨changed, first, _, same, computed⟩ := computed
    cases same
    simp only [pure, Except.pure, Except.ok.injEq] at first computed
    subst first computed
    cases leak
    · simp only [Bool.false_eq_true, ↓reduceIte, toNat_saturatingSub, UInt64.toNat_one]
    · simp only [↓reduceIte, Nat.sub_zero, toNat_saturatingSub, UInt64.toNat_one]

/-- A score update that succeeds has a result for the leak test. -/
theorem nextInactivityScore_leak {config : Config} {hit : Bool}
    {leaking : Except TransitionError Bool} {score score' : UInt64}
    (computed : nextInactivityScore config hit leaking score = .ok score') :
    ∃ leak, leaking = .ok leak := by
  cases leaking with
  | ok leak => exact ⟨leak, rfl⟩
  | error failure =>
    unfold nextInactivityScore at computed
    split at computed
    all_goals
      simp only [bind_ok_iff] at computed
      obtain ⟨_, _, _, absurd, _⟩ := computed
      cases absurd

/-- One score update sets the score of its validator from its mark and the leak test. -/
private theorem updateInactivityScore_getElem? {config : Config}
    -- The marks `hit` of target hits, and the leak test `leaking`.
    {hit : Except TransitionError (Array Bool)} {leaking : Except TransitionError Bool}
    -- The scores `scores` before and `scores'` after, and a validator index `index`.
    {scores scores' : InactivityScores preset fork} {index : ValidatorIndex}
    -- The update of the score at `index` takes `scores` to `scores'`.
    (computed : updateInactivityScore config hit leaking scores index = .ok scores') :
    -- The marks read as `marks`.
    (∃ marks score score', hit = .ok marks ∧
      -- The old score at `index` is `score`.
      scores.data[index.toNat]? = some score ∧
      -- The next score from the mark at `index`, the leak test and `score` is `score'`.
      nextInactivityScore config (marks.getD index.toNat false) leaking score = .ok score' ∧
      -- The new score at `index` is `score'`.
      scores'.data[index.toNat]? = some score') ∧
    -- The scores at the other positions stay.
    ∀ j, j ≠ index.toNat → scores'.data[j]? = scores.data[j]? := by
  simp only [updateInactivityScore, bind_ok_iff] at computed
  obtain ⟨marks, marked, computed⟩ := computed
  split at computed
  · rename_i inside
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨score', next, rfl⟩ := computed
    refine ⟨⟨marks, scores.data[index.toNat], score', marked, by simp [inside], next, by simp⟩,
      fun j other => ?_⟩
    simp [Ne.symm other]
  · simp [throw, throwThe, MonadExceptOf.throw] at computed

/-- A validator is marked exactly when it is active, unslashed and set the flag in an epoch. -/
private theorem getD_markIndices_iff {flagIndex : UInt64} {epoch : Epoch}
    {altair : .altair ≤ fork} {participating : List ValidatorIndex}
    (computed : getUnslashedParticipatingIndices state altair flagIndex epoch = .ok participating)
    (index : ValidatorIndex) :
    (markIndices state.validators.data.size participating).getD index.toNat false = true ↔
      index ∈ participating := by
  rw [Array.getD_eq_getD_getElem?, getElem?_markIndices]
  constructor
  · intro marked
    split at marked
    · simp only [Option.getD_some, List.any_eq_true, beq_iff_eq] at marked
      obtain ⟨other, member, same⟩ := marked
      rwa [← UInt64.toNat_inj.mp same]
    · simp at marked
  · intro member
    obtain ⟨-, ⟨validator, found, -⟩, -⟩ :=
      mem_getUnslashedParticipatingIndices computed index member
    have inside : index.toNat < state.validators.data.size := by
      unfold getValidator at found
      split at found
      · rename_i read
        exact (Array.getElem?_eq_some_iff.mp read).1
      · cases found
    simp only [inside, ↓reduceIte, Option.getD_some, List.any_eq_true, beq_iff_eq]
    exact ⟨index, member, rfl⟩

/-- From Altair and after the first epoch, an update of the inactivity scores sets each score. -/
theorem processInactivityUpdates_scores {config : Config}
    -- The fork is Altair or later.
    {altair : .altair ≤ fork}
    -- The current epoch of `state` is not the genesis epoch.
    (later : getCurrentEpoch state ≠ GENESIS_EPOCH)
    -- The update of the inactivity scores takes `state` to `after`.
    (computed : processInactivityUpdates config state altair = .ok after) :
    -- The eligible validators of `state` are `eligible`.
    ∃ eligible, getEligibleValidatorIndices state = .ok eligible ∧
      -- The scores of the validators that are not eligible stay.
      (∀ i, (∀ index ∈ eligible, index.toNat ≠ i) →
        (after.inactivityScores altair).data[i]? = (state.inactivityScores altair).data[i]?) ∧
      -- Each eligible validator gets its next score from the values below.
      ∀ index ∈ eligible, ∃ hitters leak score score',
        -- The `hitters` are the active and unslashed validators with the target flag set.
        getUnslashedParticipatingIndices state altair TIMELY_TARGET_FLAG_INDEX
            -- That flag and that activity are read for the previous epoch.
            (getPreviousEpoch state) = .ok hitters ∧
          -- The flag `leak` says whether the chain is in an inactivity leak.
          isInInactivityLeak state = .ok leak ∧
          -- The score of the validator in `state` is `score`.
          (state.inactivityScores altair).data[index.toNat]? = some score ∧
          -- The score of the validator in `after` is `score'`.
          (after.inactivityScores altair).data[index.toNat]? = some score' ∧
          -- A validator of `hitters` loses one point, stopping at zero.
          score'.toNat = (if index ∈ hitters then score.toNat - 1
              -- Any other eligible validator gains the score bias.
              else score.toNat + config.INACTIVITY_SCORE_BIAS.toNat) -
            -- Outside a leak the score then loses the recovery rate, stopping at zero.
            if leak then 0 else config.INACTIVITY_SCORE_RECOVERY_RATE.toNat := by
  unfold processInactivityUpdates at computed
  simp only [later, ↓reduceIte, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨eligible, listed, scores, folded, rfl⟩ := computed
  -- The eligible indices name each validator once, so the fold sets each eligible score once.
  have distinct := (getEligibleValidatorIndices_ok listed).1
  have entry (j : Nat) := foldlM_entry (entry := fun scores : InactivityScores preset fork =>
    scores.data[j]?) (j := j)
    (fun _ _ _ step other => (updateInactivityScore_getElem? step).2 j (Ne.symm other))
    distinct folded
  refine ⟨eligible, listed, fun j absent => (entry j).1 absent, fun index member => ?_⟩
  obtain ⟨last, stepped, start, step, result⟩ := (entry index.toNat).2 index member rfl
  obtain ⟨marks, score, score', marked, found, next, set⟩ :=
    (updateInactivityScore_getElem? step).1
  rw [start] at found
  rw [set] at result
  -- The marks are the unslashed validators that set the target flag in the previous epoch.
  have mapped := liftAccessor_ok.mp marked
  obtain ⟨hitters, hit⟩ : ∃ hitters, getUnslashedParticipatingIndices state altair
      TIMELY_TARGET_FLAG_INDEX (getPreviousEpoch state) = .ok hitters := by
    cases participation : getUnslashedParticipatingIndices state altair TIMELY_TARGET_FLAG_INDEX
        (getPreviousEpoch state) with
    | error failure =>
      rw [participation] at mapped
      cases mapped
    | ok hitters => exact ⟨hitters, rfl⟩
  rw [hit] at mapped
  have same : markIndices state.validators.data.size hitters = marks := by
    simpa [Except.map] using mapped
  subst same
  obtain ⟨leak, leaking⟩ := nextInactivityScore_leak next
  rw [leaking] at next
  refine ⟨hitters, leak, score, score', hit, leaking, found, result, ?_⟩
  rw [nextInactivityScore_toNat next]
  by_cases member' : index ∈ hitters
  · simp only [(getD_markIndices_iff hit index).mpr member', member', ↓reduceIte]
  · have unmarked :
        (markIndices state.validators.data.size hitters).getD index.toNat false = false := by
      cases marking : (markIndices state.validators.data.size hitters).getD index.toNat false
      · rfl
      · exact absurd ((getD_markIndices_iff hit index).mp marking) member'
    simp only [unmarked, member', Bool.false_eq_true, ↓reduceIte]

end EthLib.Consensus
