module

public import EthLib.Consensus.Proofs.PayloadTimeliness
public import EthLib.Consensus.Proofs.Transition.ActiveKept
public import EthLib.Consensus.Proofs.Transition.SyncCommitteeProvenance

/-!
# Proofs: chain steps keep the payload timeliness committee of a slot

From Gloas the state keeps a window of payload timeliness committees.

It holds the previous epoch, the current epoch and the lookahead of seeds.

A step moves the window back one epoch at an epoch boundary and draws only the new last epoch.

So a committee that two states on a chain both hold is the committee of their common start.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}

/-- The position of a slot in the window, by the epoch of the slot.

The previous epoch takes the slot's place in its epoch.

An epoch from the current one on takes one epoch of slots more than the epochs before it. -/
theorem ptcWindowPosition_ok {state : BeaconState preset fork} {slot : Slot}
    {position : UInt64} (computed : ptcWindowPosition config state slot = .ok position) :
    config.GLOAS_FORK_EPOCH ≤ computeEpochAtSlot preset slot ∧
      ((computeEpochAtSlot preset slot).toNat + 1 = (getCurrentEpoch state).toNat ∧
          position.toNat = slot.toNat % preset.SLOTS_PER_EPOCH.toNat ∨
        (getCurrentEpoch state).toNat ≤ (computeEpochAtSlot preset slot).toNat ∧
          (computeEpochAtSlot preset slot).toNat ≤
            (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat ∧
          (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64 ∧
          position.toNat = ((computeEpochAtSlot preset slot).toNat -
            (getCurrentEpoch state).toNat + 1) * preset.SLOTS_PER_EPOCH.toNat +
            slot.toNat % preset.SLOTS_PER_EPOCH.toNat) := by
  by_cases forkLe : config.GLOAS_FORK_EPOCH ≤ computeEpochAtSlot preset slot
  case neg =>
    simp [ptcWindowPosition, forkLe, throw, throwThe, MonadExceptOf.throw, bind,
      Except.bind] at computed
  refine ⟨forkLe, ?_⟩
  by_cases lt : computeEpochAtSlot preset slot < getCurrentEpoch state
  · have ltNat := UInt64.lt_iff_toNat_lt.mp lt
    by_cases next : computeEpochAtSlot preset slot + 1 = getCurrentEpoch state
    · simp [ptcWindowPosition, forkLe, lt, next, pure, Except.pure] at computed
      subst computed
      refine .inl ⟨?_, UInt64.toNat_mod _ _⟩
      have := (getCurrentEpoch state).toNat_lt
      rw [← next, Uint64.toNat_add_of_lt (by simp; omega)]
      rfl
    · simp [ptcWindowPosition, forkLe, lt, next, throw, throwThe, MonadExceptOf.throw, bind,
        Except.bind] at computed
  · have current := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp lt)
    simp only [ptcWindowPosition, forkLe, lt, liftArith, ↓reduceIte] at computed
    obtain ⟨last, lastOk, computed⟩ := bind_ok_iff.mp computed
    rw [mapError_ok_iff] at lastOk
    split at computed
    case isFalse => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at computed
    rename_i within
    obtain ⟨offset, offsetOk, computed⟩ := bind_ok_iff.mp computed
    rw [mapError_ok_iff, bind_ok_iff] at offsetOk
    obtain ⟨plusOne, plusOneOk, offsetOk⟩ := offsetOk
    rw [mapError_ok_iff] at computed
    obtain ⟨lastFits, lastNat⟩ := addChecked_ok_iff.mp lastOk
    have withinNat := UInt64.le_iff_toNat_le.mp within
    have plusOneNat := (addChecked_ok_iff.mp plusOneOk).2
    have offsetNat := (mulChecked_ok_iff.mp offsetOk).2
    have positionNat := (addChecked_ok_iff.mp computed).2
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.not_lt.mp lt)] at plusOneNat
    rw [plusOneNat] at offsetNat
    rw [offsetNat, UInt64.toNat_mod] at positionNat
    refine .inr ⟨current, by omega, lastFits, ?_⟩
    rw [positionNat]
    rfl

/-- Two states of one current epoch give a slot the same position in the window. -/
theorem ptcWindowPosition_ok_of_epoch {post : Base.Fork} {state : BeaconState preset fork}
    {other : BeaconState preset post} {slot : Slot} {position : UInt64}
    (same : getCurrentEpoch other = getCurrentEpoch state)
    (computed : ptcWindowPosition config other slot = .ok position) :
    ptcWindowPosition config state slot = .ok position := by
  unfold ptcWindowPosition at computed ⊢
  rw [same] at computed
  revert computed
  generalize AccessorError.ptcSlotOutOfRange slot other.slot = one
  generalize AccessorError.ptcSlotOutOfRange slot state.slot = two
  intro computed
  simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure]
    at computed ⊢
  split at computed
  case isFalse => cases computed
  rename_i forkLe
  simp only [forkLe, ↓reduceIte] at computed ⊢
  split at computed
  · rename_i lt
    simp only [lt, ↓reduceIte] at computed ⊢
    split at computed
    · rename_i next
      simpa only [next, ↓reduceIte] using computed
    · cases computed
  · rename_i lt
    simp only [lt, ↓reduceIte] at computed ⊢
    split at computed
    · cases computed
    split at computed
    · rename_i within
      simpa only [within, ↓reduceIte] using computed
    · cases computed

/-- A committee that the window gives a slot sits at the position of the slot in the window. -/
theorem getPtc_ok {state : BeaconState preset fork} {gloas : .glamsterdam ≤ fork} {slot : Slot}
    {committee : PayloadTimelinessCommittee preset}
    (computed : getPtc config state gloas slot = .ok committee) :
    ∃ position, ptcWindowPosition config state slot = .ok position ∧
      ∃ inside : position.toNat <
          (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat,
        (state.ptcWindow gloas).elements[position.toNat] = committee := by
  unfold getPtc at computed
  obtain ⟨position, positionOk, computed⟩ := bind_ok_iff.mp computed
  refine ⟨position, positionOk, ?_⟩
  split at computed
  · rename_i found
    obtain ⟨inside, found⟩ := Vector.getElem?_eq_some_iff.mp found
    cases computed
    exact ⟨inside, found⟩
  · cases computed

/-- Two states with one current epoch and one window give each slot the same committee. -/
theorem getPtc_ok_of_window {post : Base.Fork} {state : BeaconState preset fork}
    {other : BeaconState preset post} {gloas : .glamsterdam ≤ fork}
    {gloas' : .glamsterdam ≤ post} {slot : Slot} {committee : PayloadTimelinessCommittee preset}
    (same : getCurrentEpoch other = getCurrentEpoch state)
    (window : other.ptcWindow gloas' = state.ptcWindow gloas)
    (computed : getPtc config other gloas' slot = .ok committee) :
    getPtc config state gloas slot = .ok committee := by
  obtain ⟨position, positionOk, inside, found⟩ := getPtc_ok computed
  rw [window] at found
  simp only [getPtc, ptcWindowPosition_ok_of_epoch same positionOk, bind, Except.bind,
    Vector.getElem?_eq_getElem inside, found]
  rfl

/-- Across the move of the window, a slot that both windows cover keeps its committee.

The state `other` follows the move by one epoch, with the moved window.

The slot must be at most the last epoch of the lookahead of the state before the move.

That epoch and the length of the window must fit in 64 bits. -/
theorem getPtc_ok_of_processPtcWindow {post : Base.Fork} {state moved : BeaconState preset fork}
    {other : BeaconState preset post} {gloas : .glamsterdam ≤ fork}
    {gloas' : .glamsterdam ≤ post} {slot : Slot} {committee : PayloadTimelinessCommittee preset}
    (move : processPtcWindow state gloas = .ok moved)
    (window : other.ptcWindow gloas' = moved.ptcWindow gloas)
    (next : (getCurrentEpoch other).toNat = (getCurrentEpoch state).toNat + 1)
    (lookahead : (computeEpochAtSlot preset slot).toNat ≤
      (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    (fits : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    (windowFits :
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    (computed : getPtc config other gloas' slot = .ok committee) :
    getPtc config state gloas slot = .ok committee := by
  obtain ⟨position, positionOk, inside, found⟩ := getPtc_ok computed
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat :=
    Nat.pos_of_ne_zero fun zero => by simp [zero] at inside
  obtain ⟨forkLe, recent⟩ := ptcWindowPosition_ok positionOk
  -- In the window before the move, the slot sits one epoch of slots later.
  have current : getCurrentEpoch state ≤ computeEpochAtSlot preset slot := by
    rw [UInt64.le_iff_toNat_le]
    omega
  obtain ⟨before, beforeOk, beforeNat⟩ :=
    ptcWindowPosition_of_le (state := state) positive forkLe current lookahead fits windowFits
  have shifted : before.toNat = position.toNat + preset.SLOTS_PER_EPOCH.toNat := by
    rcases recent with ⟨_, positionNat⟩ | ⟨_, _, _, positionNat⟩
    · rw [beforeNat, positionNat]
      have : (computeEpochAtSlot preset slot).toNat - (getCurrentEpoch state).toNat = 0 := by
        omega
      rw [this]
      omega
    · rw [beforeNat, positionNat]
      have : (computeEpochAtSlot preset slot).toNat - (getCurrentEpoch state).toNat =
          (computeEpochAtSlot preset slot).toNat - (getCurrentEpoch other).toNat + 1 := by
        omega
      rw [this, Nat.succ_mul]
      omega
  have kept : position.toNat + preset.SLOTS_PER_EPOCH.toNat <
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat := by
    rw [← shifted, beforeNat]
    have spread : ((computeEpochAtSlot preset slot).toNat - (getCurrentEpoch state).toNat + 1) *
        preset.SLOTS_PER_EPOCH.toNat + preset.SLOTS_PER_EPOCH.toNat ≤
        (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    have := Nat.mod_lt slot.toNat positive
    omega
  have moveSpec := (processPtcWindow_spec move).1 position.toNat kept
  rw [window] at found
  simp only [getPtc, beforeOk, bind, Except.bind]
  rw [Vector.getElem?_eq_getElem (by omega)]
  simp only [shifted]
  rw [← found]
  exact congrArg (fun c => Except.ok c) moveSpec.symm

/-- A slot step keeps the committee of each slot that both windows cover.

The slot must be at most the last epoch of the lookahead of the state before the step. -/
theorem getPtc_ok_of_advanceSlot {state after : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {slot : Slot} {committee : PayloadTimelinessCommittee preset}
    (ok : advanceSlot config checks state = .ok after)
    (lookahead : (computeEpochAtSlot preset slot).toNat ≤
      (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    (fits : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    (windowFits :
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    (computed : getPtc config after gloas slot = .ok committee) :
    getPtc config state gloas slot = .ok committee := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have epochedOk := run.epochedOk
  rw [cachedEq] at epochedOk
  rcases epochIfLast_cases epochedOk with ⟨boundary, epochOk⟩ | ⟨inside, same⟩
  · -- At an epoch boundary the window moves back one epoch, after stages that keep it.
    obtain ⟨m, mSlot, mWindow, move⟩ := processEpoch_ptcWindow_cut gloas epochOk
    have mEpoch : getCurrentEpoch m = getCurrentEpoch state := by
      simp only [getCurrentEpoch, mSlot]
    have next : (getCurrentEpoch run.result).toNat = (getCurrentEpoch m).toNat + 1 := by
      simp only [getCurrentEpoch_toNat, mSlot]
      exact nextSlot_epoch_of_boundary run.next_toNat boundary
    rw [mEpoch] at next
    have moved := getPtc_ok_of_processPtcWindow (state := m) (other := run.result) move rfl
      (by rw [mEpoch]; exact next) (by rw [mEpoch]; exact lookahead) (by rw [mEpoch]; exact fits)
      windowFits computed
    exact getPtc_ok_of_window mEpoch (congrFun mWindow gloas) moved
  · -- Inside an epoch the slot step keeps the epoch and the window.
    have epoch : getCurrentEpoch run.result = getCurrentEpoch state := by
      apply UInt64.toNat_inj.mp
      simp only [getCurrentEpoch_toNat]
      exact nextSlot_epoch_of_inside run.next_toNat inside
    rw [AdvanceSlotRun.result, same] at computed
    exact getPtc_ok_of_window (other := { run.epoched with slot := run.next })
      (by rw [← epoch]) (by rw [same]) (by rw [same]; exact computed)

/-- From Gloas, an upgrade keeps the window of payload timeliness committees. -/
theorem upgradeNext_ptcWindow {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) (gloas : .glamsterdam ≤ pre.fork) :
    post.val.state.ptcWindow (Nat.le_trans gloas (Nat.le_of_lt post.property)) =
      pre.state.ptcWindow gloas := by
  obtain ⟨fork, state⟩ := pre
  cases fork
  case glamsterdam =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    rfl
  -- Every earlier fork is before Gloas, and Heze and the blob forks have no next fork.
  all_goals first
    | exact absurd gloas (by dsimp only; decide)
    | (simp only [upgradeNext] at computed; cases computed)

/-- A step of a chain from Gloas keeps the committee of each slot that both windows cover.

The slot must be at most the last epoch of the lookahead of the state before the step. -/
theorem ChainStep.getPtc_ok {x y : ForkedBeaconState preset} (step : ChainStep config checks x y)
    {gloas : .glamsterdam ≤ x.fork} {gloas' : .glamsterdam ≤ y.fork} {slot : Slot}
    {committee : PayloadTimelinessCommittee preset}
    (lookahead : (computeEpochAtSlot preset slot).toNat ≤
      (getCurrentEpoch x.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    (fits : (getCurrentEpoch x.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    (windowFits :
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    (computed : getPtc config y.state gloas' slot = .ok committee) :
    getPtc config x.state gloas slot = .ok committee := by
  cases step with
  | slot ok =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
    -- Each upgrade after the slot step keeps the epoch and the window.
    have back := processUpgrades_induction (config := config) (checks := checks)
      (forked := ⟨x.fork, advanced⟩)
      (property := fun u => ∃ late : .glamsterdam ≤ u.fork,
        ∀ c, getPtc config u.state late slot = .ok c → getPtc config advanced gloas slot = .ok c)
      (by
        intro pre post ⟨late, held⟩ stepOk
        refine ⟨Nat.le_trans late (Nat.le_of_lt post.property), fun c read => held c ?_⟩
        exact getPtc_ok_of_window
          (by simp only [getCurrentEpoch, (upgradeFrame_upgradeNext stepOk).slot])
          (upgradeNext_ptcWindow stepOk late) read)
      ⟨gloas, fun _ read => read⟩ upgraded
    obtain ⟨_, held⟩ := back
    exact getPtc_ok_of_advanceSlot advancedOk lookahead fits windowFits (held _ computed)
  | block engine signed validated ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    have processed := blockRun.processedOk
    exact getPtc_ok_of_window
      (by simp only [getCurrentEpoch, (frame_processBlock processed).slot])
      (congrFun (processBlock_ptcWindow processed) gloas) computed

/-- Along chain steps from Gloas, a committee of the last window is one of the first window.

The slot must be at most the last epoch of the lookahead of the first state. -/
theorem getPtc_ok_of_chainSteps {first last : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) first last)
    (gloas : .glamsterdam ≤ first.fork) {gloas' : .glamsterdam ≤ last.fork} {slot : Slot}
    {committee : PayloadTimelinessCommittee preset}
    (lookahead : (computeEpochAtSlot preset slot).toNat ≤
      (getCurrentEpoch first.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The last epoch of the last lookahead, and the length of the window, fit in 64 bits.
    (fits : (getCurrentEpoch last.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    (windowFits :
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    (computed : getPtc config last.state gloas' slot = .ok committee) :
    getPtc config first.state gloas slot = .ok committee := by
  induction steps using Relation.ReflTransGen.head_induction_on with
  | refl => exact computed
  | head step more held =>
    -- The current epoch and the fork never go back along a chain.
    have later := UInt64.le_iff_toNat_le.mp step.currentEpoch_le
    have rest := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps more)
    exact step.getPtc_ok lookahead (by omega) windowFits
      (held (Nat.le_trans gloas step.fork_le) (by omega))

/-- Two states that chain steps reach from one state give a slot the same committee.

The common state is from Gloas, and the slot is at most the last epoch of its lookahead. -/
theorem getPtc_eq_of_chainSteps {base duty last : ForkedBeaconState preset}
    (toDuty : Relation.ReflTransGen (ChainStep config checks) base duty)
    (toLast : Relation.ReflTransGen (ChainStep config checks) base last)
    (gloas : .glamsterdam ≤ base.fork) {dutyGloas : .glamsterdam ≤ duty.fork}
    {lastGloas : .glamsterdam ≤ last.fork} {slot : Slot}
    {assigned seated : PayloadTimelinessCommittee preset}
    (lookahead : (computeEpochAtSlot preset slot).toNat ≤
      (getCurrentEpoch base.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The last epoch of each lookahead, and the length of the window, fit in 64 bits.
    (dutyFits : (getCurrentEpoch duty.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    (lastFits : (getCurrentEpoch last.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    (windowFits :
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    (dutyOk : getPtc config duty.state dutyGloas slot = .ok assigned)
    (lastOk : getPtc config last.state lastGloas slot = .ok seated) : seated = assigned :=
  Except.ok.inj
    ((getPtc_ok_of_chainSteps toLast gloas lookahead lastFits windowFits lastOk).symm.trans
      (getPtc_ok_of_chainSteps toDuty gloas lookahead dutyFits windowFits dutyOk))

end EthLib.Consensus
