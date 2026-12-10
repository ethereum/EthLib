module

public import EthLib.Consensus.Proofs.PayloadTimeliness
public import EthLib.Consensus.Proofs.Transition.Chain
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.SyncCommitteeProvenance

/-!
# Proofs: chain steps keep the payload timeliness committee of a slot

From Gloas the state keeps a window of payload timeliness committees.

It holds the previous epoch, the current epoch and the lookahead of seeds.

At an epoch boundary a step drops the first epoch of committees and draws one new last epoch.

Take a common state from Gloas, and a slot whose epoch is at most the last of its lookahead.

Two states that chain steps reach from it give that slot the committee of the common state.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}

/-- A slot step keeps the committee of each slot that both windows cover.

The epoch of the slot must be at most the last epoch of the lookahead before the step. -/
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
  rcases processEpochIfLastSlot_cases epochedOk with ⟨boundary, epochOk⟩ | ⟨inside, same⟩
  · -- At an epoch boundary the window drops its first epoch, after stages that keep it.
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

The epoch of the slot must be at most the last epoch of the lookahead before the step. -/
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

The epoch of the slot must be at most the last epoch of the lookahead of the first state. -/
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

The common state is from Gloas.

The epoch of the slot is at most the last epoch of the lookahead of that state. -/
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
