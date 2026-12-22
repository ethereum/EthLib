module

public import EthLib.Consensus.Proofs.PayloadTimeliness
public import EthLib.Consensus.Proofs.Transition.Chain
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.SyncCommitteeProvenance
import EthLib.Consensus.Proofs.Transition.UpgradePq

/-!
# Proofs: chain steps keep the payload timeliness committee of a slot

From Gloas the state keeps a window of payload timeliness committees.

It holds the previous epoch, the current epoch and the lookahead of seeds.

At an epoch boundary a step drops the first epoch of committees and draws one new last epoch.

Take a common state from Gloas, and a slot whose epoch is at most the last of its lookahead.

Two states that chain steps reach from it give that slot the committee of the common state.

Across the upgrade to PQ, the committee at the last state is a prefix of the first one.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}

/-- A slot step keeps the committee of each slot that both windows cover. -/
theorem getPtc_ok_of_advanceSlot {state after : BeaconState preset fork}
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork} {slot : Slot}
    {committee : PayloadTimelinessCommittee preset fork}
    -- The slot step takes `state` to `after`.
    (ok : advanceSlot config checks state = .ok after)
    -- The epoch of the slot is at most the last epoch of the lookahead before the step.
    (lookahead : (computeEpochAtSlot preset slot).toNat ≤
      (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- That last epoch fits in 64 bits.
    (fits : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    -- The number of slots in `MIN_SEED_LOOKAHEAD + 2` epochs fits in 64 bits.
    (windowFits :
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The state after the step gives `committee` for the slot.
    (computed : getPtc config after gloas slot = .ok committee) :
    -- The state before the step gives the same committee.
    getPtc config state gloas slot = .ok committee := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have epochedOk := run.epochedOk
  rw [cachedEq] at epochedOk
  rcases processEpochIfLastSlot_cases epochedOk with ⟨boundary, epochOk⟩ | ⟨inside, same⟩
  · -- At an epoch boundary the window drops its first epoch, after stages that keep it.
    obtain ⟨m, moved, mSlot, mWindow, move, -, movedWindow⟩ :=
      processEpoch_ptcWindow_cut gloas epochOk
    have mEpoch : getCurrentEpoch m = getCurrentEpoch state := by
      simp only [getCurrentEpoch, mSlot]
    have next : (getCurrentEpoch run.result).toNat = (getCurrentEpoch m).toNat + 1 := by
      simp only [getCurrentEpoch_toNat, mSlot]
      exact nextSlot_epoch_of_boundary run.next_toNat boundary
    rw [mEpoch] at next
    have moved := getPtc_ok_of_processPtcWindow (state := m) (other := run.result) move
      (congrFun movedWindow gloas) (by rw [mEpoch]; exact next) (by rw [mEpoch]; exact lookahead)
      (by rw [mEpoch]; exact fits) windowFits computed
    exact getPtc_ok_of_window mEpoch (congrFun mWindow gloas) moved
  · -- Inside an epoch the slot step keeps the epoch and the window.
    have epoch : getCurrentEpoch run.result = getCurrentEpoch state := by
      apply UInt64.toNat_inj.mp
      simp only [getCurrentEpoch_toNat]
      exact nextSlot_epoch_of_inside run.next_toNat inside
    rw [AdvanceSlotRun.result, same] at computed
    exact getPtc_ok_of_window (other := { run.epoched with slot := run.next })
      (by rw [← epoch]) (by rw [same]) (by rw [same]; exact computed)

/-- Two states with one current epoch and windows of the same members give a slot one committee.

The two states may be at different forks. -/
theorem getPtc_toList_of_window {post : Base.Fork} {state : BeaconState preset fork}
    {other : BeaconState preset post} {gloas : .glamsterdam ≤ fork}
    {gloas' : .glamsterdam ≤ post} {slot : Slot}
    {committee : PayloadTimelinessCommittee preset post}
    (same : getCurrentEpoch other = getCurrentEpoch state)
    (window : (other.ptcWindow gloas').elements.toList.map Vector.toList =
      (state.ptcWindow gloas).elements.toList.map Vector.toList)
    (computed : getPtc config other gloas' slot = .ok committee) :
    Vector.toList <$> getPtc config state gloas slot = .ok committee.toList := by
  obtain ⟨position, positionOk, inside, found⟩ := getPtc_ok computed
  -- The two windows hold the same members at the position of the slot.
  have members := congrArg (·[position.toNat]?) window
  simp only [List.getElem?_map, Vector.getElem?_toList, Vector.getElem?_eq_getElem inside,
    found, Option.map_some, Option.some.injEq] at members
  simp only [getPtc, ptcWindowPosition_ok_of_epoch same positionOk, bind, Except.bind,
    Vector.getElem?_eq_getElem inside, pure, Except.pure, Functor.map, Except.map, members]

/-- From Gloas, an upgrade that is not to PQ keeps the members of the window of committees. -/
theorem upgradeNext_ptcWindow {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) (gloas : .glamsterdam ≤ pre.fork)
    (before : post.val.fork < .pq) :
    (post.val.state.ptcWindow (Nat.le_trans gloas (Nat.le_of_lt post.property))).elements.toList.map
        Vector.toList = (pre.state.ptcWindow gloas).elements.toList.map Vector.toList := by
  obtain ⟨fork, state⟩ := pre
  cases fork
  case glamsterdam =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    rfl
  case hegota =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, _, rfl⟩ := computed
    exact absurd before (Nat.lt_irrefl _)
  -- Every earlier fork is before Gloas, and PQ and the blob forks have no next fork.
  all_goals first
    | exact absurd gloas (by dsimp only; decide)
    | (simp only [upgradeNext] at computed; cases computed)

/-- A step of a chain from Gloas keeps the committee of each slot that both windows cover. -/
theorem ChainStep.getPtc_ok {x y : ForkedBeaconState preset}
    -- A step of a chain leads from `x` to `y`.
    (step : ChainStep config checks x y)
    (within : PqUncrossed x.fork y.fork)
    -- The fork of `x` is Gloas or later.
    {gloas : .glamsterdam ≤ x.fork}
    -- The fork of `y` is Gloas or later.
    {gloas' : .glamsterdam ≤ y.fork} {slot : Slot}
    {committee : PayloadTimelinessCommittee preset y.fork}
    -- The epoch of the slot is at most the last epoch of the lookahead before the step.
    (lookahead : (computeEpochAtSlot preset slot).toNat ≤
      (getCurrentEpoch x.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- That last epoch fits in 64 bits.
    (fits : (getCurrentEpoch x.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    -- The number of slots in `MIN_SEED_LOOKAHEAD + 2` epochs fits in 64 bits.
    (windowFits :
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The state `y` gives `committee` for the slot.
    (computed : getPtc config y.state gloas' slot = .ok committee) :
    -- The state `x` gives the same committee.
    Vector.toList <$> getPtc config x.state gloas slot = .ok committee.toList := by
  cases step with
  | slot ok =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
    -- Each upgrade after the slot step keeps the epoch and the members of the window.
    have back := processUpgrades_induction_within (config := config) (checks := checks)
      (forked := ⟨x.fork, advanced⟩)
      (property := fun u => ∃ late : .glamsterdam ≤ u.fork,
        ∀ c : PayloadTimelinessCommittee preset u.fork,
          getPtc config u.state late slot = .ok c →
          Vector.toList <$> getPtc config advanced gloas slot = .ok c.toList)
      (by
        intro pre post ⟨late, held⟩ stepOk before
        refine ⟨Nat.le_trans late (Nat.le_of_lt post.property), fun c read => ?_⟩
        obtain ⟨c', read', same⟩ := map_ok_iff.mp (getPtc_toList_of_window
          (by simp only [getCurrentEpoch, (upgradeFrame_upgradeNext stepOk).slot])
          (upgradeNext_ptcWindow stepOk late before) read)
        rw [held c' read', same])
      ⟨gloas, fun _ read => by rw [read]; rfl⟩ upgraded within
    obtain ⟨_, held⟩ := back
    obtain ⟨c, read, same⟩ := map_ok_iff.mp (held _ computed)
    rw [getPtc_ok_of_advanceSlot advancedOk lookahead fits windowFits read, ← same]
    rfl
  | block engine signed validated ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    have processed := blockRun.processedOk
    rw [getPtc_ok_of_window
      (by simp only [getCurrentEpoch, (frame_processBlock processed).slot])
      (congrFun (processBlock_ptcWindow processed) gloas) computed]
    rfl

/-- Along chain steps from Gloas, a committee of the last window is one of the first window. -/
theorem getPtc_ok_of_chainSteps {first last : ForkedBeaconState preset}
    -- Chain steps lead from `first` to `last`.
    (steps : Relation.ReflTransGen (ChainStep config checks) first last)
    (within : PqUncrossed first.fork last.fork)
    -- The fork of `first` is Gloas or later.
    (gloas : .glamsterdam ≤ first.fork)
    -- The fork of `last` is Gloas or later.
    {gloas' : .glamsterdam ≤ last.fork} {slot : Slot}
    {committee : PayloadTimelinessCommittee preset last.fork}
    -- The epoch of the slot is at most the last epoch of the lookahead of `first`.
    (lookahead : (computeEpochAtSlot preset slot).toNat ≤
      (getCurrentEpoch first.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The last epoch of the lookahead of `last` fits in 64 bits.
    (fits : (getCurrentEpoch last.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    -- The number of slots in `MIN_SEED_LOOKAHEAD + 2` epochs fits in 64 bits.
    (windowFits :
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The state `last` gives `committee` for the slot.
    (computed : getPtc config last.state gloas' slot = .ok committee) :
    -- The state `first` gives the same committee.
    Vector.toList <$> getPtc config first.state gloas slot = .ok committee.toList := by
  induction steps using Relation.ReflTransGen.head_induction_on with
  | refl => rw [computed]; rfl
  | head step more held =>
    -- The current epoch and the fork never go back along a chain.
    have later := UInt64.le_iff_toNat_le.mp step.currentEpoch_le
    have rest := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps more)
    obtain ⟨c, read, same⟩ := map_ok_iff.mp
      (held (within.suffix step.fork_le) (Nat.le_trans gloas step.fork_le) (by omega))
    rw [← same]
    exact step.getPtc_ok (within.prefix (fork_le_of_chainSteps more)) lookahead (by omega)
      windowFits read

/-- Two states that chain steps reach from one state give a slot the same committee. -/
theorem getPtc_eq_of_chainSteps {base duty last : ForkedBeaconState preset}
    -- Chain steps lead from `base` to `duty`.
    (toDuty : Relation.ReflTransGen (ChainStep config checks) base duty)
    -- Chain steps lead from `base` to `last`.
    (toLast : Relation.ReflTransGen (ChainStep config checks) base last)
    (dutyWithin : PqUncrossed base.fork duty.fork) (lastWithin : PqUncrossed base.fork last.fork)
    -- The fork of the common state `base` is Gloas or later.
    (gloas : .glamsterdam ≤ base.fork)
    -- The fork of `duty` is Gloas or later.
    {dutyGloas : .glamsterdam ≤ duty.fork}
    -- The fork of `last` is Gloas or later.
    {lastGloas : .glamsterdam ≤ last.fork} {slot : Slot}
    {assigned : PayloadTimelinessCommittee preset duty.fork}
    {seated : PayloadTimelinessCommittee preset last.fork}
    -- The epoch of the slot is at most the last epoch of the lookahead of `base`.
    (lookahead : (computeEpochAtSlot preset slot).toNat ≤
      (getCurrentEpoch base.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The last epoch of the lookahead of `duty` fits in 64 bits.
    (dutyFits : (getCurrentEpoch duty.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    -- The last epoch of the lookahead of `last` fits in 64 bits.
    (lastFits : (getCurrentEpoch last.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    -- The number of slots in `MIN_SEED_LOOKAHEAD + 2` epochs fits in 64 bits.
    (windowFits :
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The state `duty` gives `assigned` for the slot.
    (dutyOk : getPtc config duty.state dutyGloas slot = .ok assigned)
    -- The state `last` gives `seated` for the slot.
    (lastOk : getPtc config last.state lastGloas slot = .ok seated) :
    -- The two committees are equal.
    seated.toList = assigned.toList :=
  Except.ok.inj
    ((getPtc_ok_of_chainSteps toLast lastWithin gloas lookahead lastFits windowFits
      lastOk).symm.trans
      (getPtc_ok_of_chainSteps toDuty dutyWithin gloas lookahead dutyFits windowFits dutyOk))


/-- Cutting a committee keeps its first members. -/
private theorem toList_cutPtc {post : Fork}
    (fits : (ptcSize preset post).toNat ≤ (ptcSize preset fork).toNat)
    (committee : PayloadTimelinessCommittee preset fork) :
    (cutPtc post fits committee).toList = committee.toList.take (ptcSize preset post).toNat := by
  unfold cutPtc
  rw [Vector.toList_cast, Vector.toList_take]

/-- An upgrade from Gloas gives each slot a prefix of its previous committee. -/
private theorem upgradeNext_getPtc_prefix {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) (gloas : .glamsterdam ≤ pre.fork)
    {gloas' : .glamsterdam ≤ post.val.fork} {slot : Slot}
    {committee : PayloadTimelinessCommittee preset post.val.fork}
    (read : getPtc config post.val.state gloas' slot = .ok committee) :
    ∃ prev, getPtc config pre.state gloas slot = .ok prev ∧ committee.toList <+: prev.toList := by
  by_cases before : post.val.fork < .pq
  · obtain ⟨prev, prevOk, same⟩ := map_ok_iff.mp (getPtc_toList_of_window
      (by simp only [getCurrentEpoch, (upgradeFrame_upgradeNext computed).slot])
      (upgradeNext_ptcWindow computed gloas before) read)
    exact ⟨prev, prevOk, same ▸ List.prefix_refl _⟩
  · obtain ⟨preFork, preState⟩ := pre
    obtain ⟨⟨postFork, after⟩, lt⟩ := post
    cases preFork
    case hegota =>
      simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
      obtain ⟨after', upgraded, same⟩ := computed
      cases same
      rw [upgradeToPq_getPtc upgraded] at read
      obtain ⟨prev, prevOk, cut⟩ := map_ok_iff.mp read
      refine ⟨prev, prevOk, ?_⟩
      rw [← cut, toList_cutPtc]
      exact List.take_prefix _ _
    case glamsterdam =>
      simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
      obtain ⟨_, _, same⟩ := computed
      cases same
      exact absurd (show Fork.hegota < Fork.pq by decide) before
    all_goals first
      | exact absurd gloas (by dsimp only; decide)
      | (simp only [upgradeNext] at computed; cases computed)

/-- A chain step from Gloas gives each covered slot a prefix of its previous committee. -/
private theorem ChainStep.getPtc_prefix {x y : ForkedBeaconState preset}
    -- One step of the chain from `x` to `y`.
    (step : ChainStep config checks x y)
    -- The fork before the step is Gloas or later.
    (gloas : .glamsterdam ≤ x.fork) {gloas' : .glamsterdam ≤ y.fork} {slot : Slot}
    {committee : PayloadTimelinessCommittee preset y.fork}
    -- The epoch of the slot is within the lookahead of `x`.
    (lookahead : (computeEpochAtSlot preset slot).toNat ≤
      (getCurrentEpoch x.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The last epoch of the lookahead of `x` fits in 64 bits.
    (fits : (getCurrentEpoch x.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    -- The number of slots of the window fits in 64 bits.
    (windowFits :
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The state `y` gives `committee` for the slot.
    (computed : getPtc config y.state gloas' slot = .ok committee) :
    -- The state `x` gives a committee of which `committee` is a prefix.
    ∃ prev, getPtc config x.state gloas slot = .ok prev ∧ committee.toList <+: prev.toList := by
  cases step with
  | slot ok =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
    have back := processUpgrades_induction (config := config) (checks := checks)
      (forked := ⟨x.fork, advanced⟩)
      (property := fun u => ∃ late : .glamsterdam ≤ u.fork,
        ∀ c : PayloadTimelinessCommittee preset u.fork,
          getPtc config u.state late slot = .ok c →
          ∃ prev, getPtc config advanced gloas slot = .ok prev ∧ c.toList <+: prev.toList)
      (by
        intro pre post ⟨late, held⟩ stepOk
        refine ⟨Nat.le_trans late (Nat.le_of_lt post.property), fun c read => ?_⟩
        obtain ⟨c', read', prefixC⟩ := upgradeNext_getPtc_prefix stepOk late read
        obtain ⟨prev, prevOk, prefixPrev⟩ := held c' read'
        exact ⟨prev, prevOk, prefixC.trans prefixPrev⟩)
      ⟨gloas, fun c read => ⟨c, read, List.prefix_refl _⟩⟩ upgraded
    obtain ⟨_, held⟩ := back
    obtain ⟨prev, read, prefixPrev⟩ := held _ computed
    exact ⟨prev, getPtc_ok_of_advanceSlot advancedOk lookahead fits windowFits read, prefixPrev⟩
  | block engine signed validated ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    have processed := blockRun.processedOk
    exact ⟨committee, getPtc_ok_of_window
      (by simp only [getCurrentEpoch, (frame_processBlock processed).slot])
      (congrFun (processBlock_ptcWindow processed) gloas) computed, List.prefix_refl _⟩

/-- Along chain steps from Gloas, a committee at the end is a prefix of the first one. -/
private theorem getPtc_prefix_of_chainSteps {first last : ForkedBeaconState preset}
    -- Chain steps lead from `first` to `last`.
    (steps : Relation.ReflTransGen (ChainStep config checks) first last)
    -- The fork of `first` is Gloas or later.
    (gloas : .glamsterdam ≤ first.fork) {gloas' : .glamsterdam ≤ last.fork} {slot : Slot}
    {committee : PayloadTimelinessCommittee preset last.fork}
    -- The epoch of the slot is within the lookahead of `first`.
    (lookahead : (computeEpochAtSlot preset slot).toNat ≤
      (getCurrentEpoch first.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The last epoch of the lookahead of `last` fits in 64 bits.
    (fits : (getCurrentEpoch last.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    -- The number of slots of the window fits in 64 bits.
    (windowFits :
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The state `last` gives `committee` for the slot.
    (computed : getPtc config last.state gloas' slot = .ok committee) :
    -- The state `first` gives a committee of which `committee` is a prefix.
    ∃ prev, getPtc config first.state gloas slot = .ok prev ∧
      committee.toList <+: prev.toList := by
  induction steps using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨committee, computed, List.prefix_refl _⟩
  | head step more held =>
    have later := UInt64.le_iff_toNat_le.mp step.currentEpoch_le
    have rest := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps more)
    obtain ⟨mid, read, prefixMid⟩ :=
      held (Nat.le_trans gloas step.fork_le) (by omega)
    obtain ⟨prev, prevOk, prefixPrev⟩ := step.getPtc_prefix gloas lookahead (by omega)
      windowFits read
    exact ⟨prev, prevOk, prefixMid.trans prefixPrev⟩

/-- Along chain steps from Gloas, a committee at the end is the first one cut to its size. -/
theorem getPtc_take_of_chainSteps {first last : ForkedBeaconState preset}
    -- Chain steps lead from `first` to `last`, possibly crossing into PQ.
    (steps : Relation.ReflTransGen (ChainStep config checks) first last)
    -- The fork of `first` is Gloas or later.
    (gloas : .glamsterdam ≤ first.fork)
    -- The fork of `last` is Gloas or later.
    {gloas' : .glamsterdam ≤ last.fork} {slot : Slot}
    {committee : PayloadTimelinessCommittee preset last.fork}
    -- The epoch of the slot is at most the last epoch of the lookahead of `first`.
    (lookahead : (computeEpochAtSlot preset slot).toNat ≤
      (getCurrentEpoch first.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The last epoch of the lookahead of `last` fits in 64 bits.
    (fits : (getCurrentEpoch last.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    -- The number of slots in `MIN_SEED_LOOKAHEAD + 2` epochs fits in 64 bits.
    (windowFits :
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The state `last` gives `committee` for the slot.
    (computed : getPtc config last.state gloas' slot = .ok committee) :
    -- The state `first` gives a committee whose prefix of the last fork's size is `committee`.
    ∃ firstCommittee, getPtc config first.state gloas slot = .ok firstCommittee ∧
      committee.toList = firstCommittee.toList.take (ptcSize preset last.fork).toNat := by
  obtain ⟨prev, prevOk, pref⟩ :=
    getPtc_prefix_of_chainSteps steps gloas lookahead fits windowFits computed
  have taken := List.prefix_iff_eq_take.mp pref
  rw [Vector.length_toList] at taken
  exact ⟨prev, prevOk, taken⟩

end EthLib.Consensus
