module

public import EthLib.Consensus.Proofs.Transition.Chain
public import EthLib.Consensus.Proofs.Transition.LookaheadActive
public import EthLib.Consensus.Transition.UpgradePq
import EthLib.Consensus.Proofs.Transition.Invariants
import EthLib.Consensus.Proofs.Transition.UpgradePq

/-!
# Proofs: lookahead proposer activity across the PQ upgrade

Before PQ, every proposer in the lookahead along a run from genesis is active in its epoch.

The upgrade to PQ copies the Heze lookahead and exits unregistered validators at the fork epoch.

Across PQ, every lookahead entry is active in its epoch unless that epoch is carried over.

Past the carried-over window, the standard lookahead activity invariant holds again.
-/

@[expose] public section

namespace EthLib.Consensus

open EthLib.Base

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- Every lookahead entry is active, or the state is at PQ inside the carried-over window. -/
private def LookaheadCarried (config : Config) (s : BeaconState preset fork) : Prop :=
  ∀ fulu : Fork.fusaka ≤ fork,
    ∀ (k : Nat) (inside : k < (preset.MIN_SEED_LOOKAHEAD.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat),
      ∀ epoch : Epoch, epoch.toNat = (getCurrentEpoch s).toNat + k / preset.SLOTS_PER_EPOCH.toNat →
        isActiveAt s epoch ((s.proposerLookahead fulu)[k]'inside).toNat = true ∨
          (Fork.pq ≤ fork ∧
            epoch.toNat ≤ config.PQ_FORK_EPOCH.toNat + preset.MIN_SEED_LOOKAHEAD.toNat)

/-- An entry's epoch is at most the minimum seed lookahead after the current epoch. -/
private theorem div_le_lookahead {k : Nat}
    (inside : k < (preset.MIN_SEED_LOOKAHEAD.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat) :
    k / preset.SLOTS_PER_EPOCH.toNat ≤ preset.MIN_SEED_LOOKAHEAD.toNat :=
  Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact inside))

/-- An entry's epoch, shifted by at most one epoch, lies within the activity-fixed horizon. -/
private theorem le_activityFixedEpoch
    (covers : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {s : BeaconState preset fork} {k : Nat}
    (inside : k < (preset.MIN_SEED_LOOKAHEAD.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat)
    {epoch : Epoch} {shift : Nat}
    (he : epoch.toNat = (getCurrentEpoch s).toNat + shift + k / preset.SLOTS_PER_EPOCH.toNat)
    (small : shift ≤ 1) : epoch ≤ activityFixedEpoch s := by
  rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat]
  have q := div_le_lookahead inside
  have := epoch.toNat_lt
  generalize k / preset.SLOTS_PER_EPOCH.toNat = d at he q
  omega

/-- Preserving the epoch, lookahead, and activity preserves the carried-over invariant. -/
private theorem LookaheadCarried.keep
    (covers : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {s t : BeaconState preset fork} (h : LookaheadCarried config s)
    (epoch : getCurrentEpoch t = getCurrentEpoch s)
    (look : t.proposerLookahead = s.proposerLookahead)
    (kept : ActiveKept (activityFixedEpoch s) s t) : LookaheadCarried config t := by
  intro fulu k inside e he
  rw [epoch] at he
  rw [look]
  rcases h fulu k inside e he with active | stale
  · left
    rw [kept e (le_activityFixedEpoch covers inside (shift := 0)
      (by rw [he, Nat.add_zero]) (Nat.zero_le _))]
    exact active
  · exact .inr stale

/-- Processing a block preserves the carried-over lookahead invariant. -/
private theorem LookaheadCarried.processBlock
    (covers : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {engine : ExecutionEngine preset fork} {s after : BeaconState preset fork}
    {block : BeaconBlock preset fork} (h : LookaheadCarried config s)
    (ok : EthLib.Consensus.processBlock config checks engine s block = .ok after) :
    LookaheadCarried config after :=
  h.keep covers
    (UInt64.toNat_inj.mp (by rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat,
      (frame_processBlock ok).slot]))
    (processBlock_proposerLookahead ok) (activeKept_processBlock ok)

/-- Advancing a slot preserves the carried-over lookahead invariant. -/
private theorem LookaheadCarried.advanceSlot
    (covers : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {s after : BeaconState preset fork} (h : LookaheadCarried config s)
    (ok : EthLib.Consensus.advanceSlot config checks s = .ok after) :
    LookaheadCarried config after := by
  have kept := activeKept_advanceSlot ok
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  obtain ⟨w, cachedEq⟩ := processSlot_ok run.cachedOk
  have epochedOk := run.epochedOk
  rw [cachedEq] at epochedOk
  rcases epochIfLast_cases epochedOk with ⟨boundary, epochOk⟩ | ⟨inner, same⟩
  · intro fulu k inside e he
    obtain ⟨m, looked, mSlot, mLook, draw, validators, lookEq, -⟩ :=
      processEpoch_lookahead_cut fulu epochOk
    obtain ⟨ahead, last, aheadEq, drawn, spec⟩ := processProposerLookahead_spec draw
    have positive : 0 < preset.SLOTS_PER_EPOCH.toNat :=
      Nat.pos_of_ne_zero fun zero => by simp [zero] at inside
    have epochNext : (getCurrentEpoch run.result).toNat = (getCurrentEpoch s).toNat + 1 := by
      rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat]
      exact nextSlot_epoch_of_boundary run.next_toNat boundary
    rw [show run.result.proposerLookahead fulu = looked.proposerLookahead fulu from
      congrFun lookEq fulu, spec k inside]
    by_cases shifted : k + preset.SLOTS_PER_EPOCH.toNat < (m.proposerLookahead fulu).size
    · rw [dite_eq_left shifted,
        show m.proposerLookahead fulu = s.proposerLookahead fulu from congrFun mLook fulu]
      rcases h fulu (k + preset.SLOTS_PER_EPOCH.toNat) shifted e (by
          rw [Nat.add_div_right _ positive, he, epochNext]; omega) with active | stale
      · left
        rw [kept e (le_activityFixedEpoch covers inside (shift := 1)
          (by rw [he, epochNext]) (Nat.le_refl _))]
        exact active
      · exact .inr stale
    · rw [dite_eq_right shifted]
      have curM : (getCurrentEpoch m).toNat = (getCurrentEpoch s).toNat := by
        rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, mSlot]
      have top : k / preset.SLOTS_PER_EPOCH.toNat = preset.MIN_SEED_LOOKAHEAD.toNat :=
        Nat.div_eq_of_lt_le (by
          have := shifted
          simp only [Vector.size, Nat.not_lt, Nat.add_mul, Nat.one_mul] at this
          omega) inside
      obtain rfl : e = ahead := UInt64.toNat_inj.mp (by
        rw [he, epochNext, top, aheadEq, curM]
        omega)
      left
      rw [isActiveAt_eq_true_iff,
        show run.result.validators.data = m.validators.data from validators]
      exact getBeaconProposerIndices_active drawn _ (by simp)
  · rw [AdvanceSlotRun.result, same]
    refine h.keep covers (UInt64.toNat_inj.mp ?_) rfl (ActiveKept.of_validators rfl _)
    rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat]
    exact nextSlot_epoch_of_inside run.next_toNat inner

/-- At PQ in the fork epoch, every lookahead entry lies inside the carried-over window. -/
private theorem lookaheadCarried_of_pq_epoch {s : BeaconState preset fork} (pq : Fork.pq ≤ fork)
    (atFork : getCurrentEpoch s = config.PQ_FORK_EPOCH) : LookaheadCarried config s := by
  intro fulu k inside e he
  refine .inr ⟨pq, ?_⟩
  have q := div_le_lookahead inside
  rw [he, atFork]
  omega

/-- Upgrades that cross into PQ finish in the PQ fork epoch. -/
private theorem crossing_pq_epoch {forked after : ForkedBeaconState preset}
    (early : forked.fork < .pq) (late : Fork.pq ≤ after.fork)
    (ok : processUpgrades config checks forked = .ok after) :
    getCurrentEpoch after.state = config.PQ_FORK_EPOCH := by
  have ends := processUpgrades_induction_due (config := config) (checks := checks)
    (property := fun u => u.fork < .pq ∨ getCurrentEpoch u.state = config.PQ_FORK_EPOCH)
    (fun {pre post} due _ stepOk => by
      by_cases reached : Fork.pq ≤ post.val.fork
      · exact .inr
          ((congrArg (computeEpochAtSlot preset) (upgradeFrame_upgradeNext stepOk).slot).trans
          (upgradeNext_epoch_of_pq due stepOk reached))
      · exact .inl (Nat.lt_of_not_le reached))
    (.inl early) ok
  rcases ends with before | atFork
  · exact absurd late (Nat.not_le_of_lt before)
  · exact atFork

private theorem lookaheadCarried_of_run
    (covers : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {g x : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (run : Run config checks g x) : LookaheadCarried config x.state := by
  induction run with
  | nil =>
    intro hfulu
    exact (Nat.not_le_of_lt genesis.before (Nat.le_trans (by decide) hfulu)).elim
  | @snoc m y pre step ih =>
    by_cases early : y.fork < .pq
    · intro hfulu k' inside' e' he'
      exact .inl (Run.lookaheadActive covers genesis (.snoc pre step) early hfulu k' inside' e' he')
    · have late : Fork.pq ≤ y.fork := Nat.le_of_not_lt early
      cases step with
      | slot ok =>
        obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
        by_cases before : m.fork < .pq
        · exact lookaheadCarried_of_pq_epoch late
            (crossing_pq_epoch (forked := ⟨m.fork, advanced⟩) before late upgraded)
        · have stays := processUpgrades_induction (config := config) (checks := checks)
            (forked := ⟨m.fork, advanced⟩)
            (property := fun u => LookaheadCarried config u.state ∧ Fork.pq ≤ u.fork)
            (fun held stepOk => absurd (fork_lt_pq_of_upgradeNext stepOk) (Nat.not_lt_of_le held.2))
            ⟨ih.advanceSlot covers advancedOk, Nat.le_of_not_lt before⟩ upgraded
          exact stays.1
      | block engine signed due ok =>
        obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
        exact ih.processBlock covers blockRun.processedOk

/-- Along a run from genesis, every lookahead proposer is active outside the PQ carried window. -/
theorem Run.lookaheadActive_or_pq_carried
    (covers : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {g x : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (run : Run config checks g x)
    (fulu : Fork.fusaka ≤ x.fork) (k : Nat)
    (inside : k < (preset.MIN_SEED_LOOKAHEAD.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat)
    (epoch : Epoch)
    (he : epoch.toNat = (getCurrentEpoch x.state).toNat + k / preset.SLOTS_PER_EPOCH.toNat) :
    isActiveAt x.state epoch ((x.state.proposerLookahead fulu)[k]'inside).toNat = true ∨
      (Fork.pq ≤ x.fork ∧
        epoch.toNat ≤ config.PQ_FORK_EPOCH.toNat + preset.MIN_SEED_LOOKAHEAD.toNat) :=
  lookaheadCarried_of_run covers genesis run fulu k inside epoch he

/-- Past the carried-over PQ window, the standard lookahead activity invariant holds again. -/
theorem Run.lookaheadActive_of_pq_past_window
    (covers : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {g x : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (run : Run config checks g x)
    (past : config.PQ_FORK_EPOCH.toNat + preset.MIN_SEED_LOOKAHEAD.toNat <
      (getCurrentEpoch x.state).toNat) :
    LookaheadActive x.state := by
  intro fulu k inside e he
  rcases Run.lookaheadActive_or_pq_carried covers genesis run fulu k inside e he with
    active | ⟨-, stale⟩
  · exact active
  · generalize k / preset.SLOTS_PER_EPOCH.toNat = d at he
    omega

/-- At the PQ upgrade, a lookahead proposer with no PQ registration is inactive in its epoch. -/
theorem upgradeToPq_lookahead_inactive_of_unregistered
    {pre : BeaconState preset .hegota} {post : BeaconState preset .pq}
    (ok : upgradeToPq config pre = .ok post)
    (k : Nat) (inside : k < (preset.MIN_SEED_LOOKAHEAD.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat)
    (epoch : Epoch)
    (he : epoch.toNat = (getCurrentEpoch pre).toNat + k / preset.SLOTS_PER_EPOCH.toNat)
    (unnamed : ∀ registration ∈ getValidatorPqRegistrations pre,
      registration.validatorIndex ≠ (pre.proposerLookahead (by decide))[k]'inside) :
    isActiveAt post epoch ((post.proposerLookahead (by decide))[k]'inside).toNat = false := by
  have look : post.proposerLookahead (by decide) = pre.proposerLookahead (by decide) := by
    obtain ⟨_, _, _, _, _, -, -, -, -, -, rfl⟩ := upgradeToPq_ok_iff.mp ok
    rfl
  rw [upgradeToPq_isActiveAt ok, look]
  have notBefore : decide (epoch < getCurrentEpoch pre) = false := by
    rw [decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt, he]
    generalize k / preset.SLOTS_PER_EPOCH.toNat = d
    omega
  have none : (getValidatorPqRegistrations pre).any
      (·.validatorIndex == ((pre.proposerLookahead (by decide))[k]'inside).toNat.toUInt64) =
      false := by
    rw [Array.any_eq_false']
    intro registration member same
    exact unnamed registration member (by simpa using same)
  rw [notBefore, none]
  simp

end EthLib.Consensus
