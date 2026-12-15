module

public import EthLib.Consensus.Proofs.Proposers
public import EthLib.Consensus.Proofs.Transition.ActiveKept
public import EthLib.Consensus.Proofs.Transition.AssignedProposers
public import EthLib.Consensus.Proofs.Transition.ForkBoundary
public import EthLib.Consensus.Proofs.Transition.SyncCommitteeProvenance
import EthLib.Consensus.Proofs.Transition.ProposerLookahead

/-!
# Proofs: each proposer of the lookahead is active in its epoch along a run

From Fulu the state keeps the proposers of the current epoch and of the epochs after it.

Along a run from genesis, each of them is active in its epoch.

Under this invariant, a successful proposer read is active in the current epoch at every fork.

Before Fulu that holds because the proposer is sampled from the active indices.

A weaker invariant needs no bound on the seed lookahead: each entry is activated by its epoch.

So a successful proposer read is activated by the current epoch, for every preset.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}

/-- From Fulu, each entry of the proposer lookahead is active in the epoch of its position.

Position `k` is `k / SLOTS_PER_EPOCH` epochs after the current epoch. -/
def LookaheadActive (state : BeaconState preset fork) : Prop :=
  ∀ fulu : .fusaka ≤ fork,
    ∀ (k : Nat) (inside : k < (preset.MIN_SEED_LOOKAHEAD.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat),
      ∀ epoch : Epoch,
        epoch.toNat = (getCurrentEpoch state).toNat + k / preset.SLOTS_PER_EPOCH.toNat →
        isActiveAt state epoch ((state.proposerLookahead fulu)[k]'inside).toNat = true

/-- An epoch in the lookahead is no later than the fixed epoch, one epoch on. -/
private theorem lookahead_le_fixed (covers : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤
      preset.MAX_SEED_LOOKAHEAD.toNat)
    {state : BeaconState preset fork} {k : Nat}
    (inside : k < (preset.MIN_SEED_LOOKAHEAD.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat)
    {epoch : Epoch} (shift : Nat)
    (he : epoch.toNat = (getCurrentEpoch state).toNat + shift + k / preset.SLOTS_PER_EPOCH.toNat)
    (small : shift ≤ 1) : epoch ≤ activityFixedEpoch state := by
  -- The steps keep activity up to the current epoch plus `MAX_SEED_LOOKAHEAD`.
  --
  -- That bound covers the whole lookahead.
  rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat]
  have div : k / preset.SLOTS_PER_EPOCH.toNat < preset.MIN_SEED_LOOKAHEAD.toNat + 1 :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact inside)
  have := epoch.toNat_lt
  generalize k / preset.SLOTS_PER_EPOCH.toNat = q at he div
  omega

/-- From Fulu, each lookahead entry is active in its epoch, or that epoch is excused.

The excuse reads only the epoch, so the steps that keep the activity keep the invariant. -/
def LookaheadActiveOr (excused : Epoch → Prop) (state : BeaconState preset fork) : Prop :=
  ∀ fulu : .fusaka ≤ fork,
    ∀ (k : Nat) (inside : k < (preset.MIN_SEED_LOOKAHEAD.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat),
      ∀ epoch : Epoch,
        epoch.toNat = (getCurrentEpoch state).toNat + k / preset.SLOTS_PER_EPOCH.toNat →
        isActiveAt state epoch ((state.proposerLookahead fulu)[k]'inside).toNat = true ∨
          excused epoch

/-- With no epoch excused, the weaker invariant is the invariant. -/
private theorem lookaheadActive_iff_or {state : BeaconState preset fork} :
    LookaheadActive state ↔ LookaheadActiveOr (fun _ => False) state :=
  ⟨fun h fulu k inside e he => .inl (h fulu k inside e he),
    fun h fulu k inside e he => (h fulu k inside e he).resolve_right id⟩

/-- A state of the same epoch and lookahead, with the activity of the first, keeps the invariant. -/
private theorem LookaheadActiveOr.keep {excused : Epoch → Prop} {s t : BeaconState preset fork}
    (covers : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (h : LookaheadActiveOr excused s) (epoch : getCurrentEpoch t = getCurrentEpoch s)
    (look : t.proposerLookahead = s.proposerLookahead)
    (kept : ActiveKept (activityFixedEpoch s) s t) : LookaheadActiveOr excused t := by
  intro fulu k inside e he
  rw [epoch] at he
  rw [look, kept e (lookahead_le_fixed covers inside 0 (by simpa using he) (Nat.zero_le _))]
  exact h fulu k inside e he

/-- A block keeps the invariant. -/
theorem LookaheadActiveOr.processBlock {excused : Epoch → Prop}
    (covers : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}
    {block : BeaconBlock preset fork} (h : LookaheadActiveOr excused state)
    (ok : Consensus.processBlock config checks engine state block = .ok after) :
    LookaheadActiveOr excused after :=
  -- Every step other than the upgrade to Fulu and the epoch step keeps the lookahead.
  h.keep covers (by simp only [getCurrentEpoch, (frame_processBlock ok).slot])
    (processBlock_proposerLookahead ok) (activeKept_processBlock ok)

/-- The upgrade to Fulu draws the lookahead from its own registry, so it starts the invariant. -/
private theorem LookaheadActive.upgradeToFulu {pre : BeaconState preset .pectra}
    {post : BeaconState preset .fusaka} (ok : Consensus.upgradeToFulu config pre = .ok post) :
    LookaheadActive post := by
  simp only [Consensus.upgradeToFulu, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
    Except.ok.injEq] at ok
  obtain ⟨lookahead, drawn, rfl⟩ := ok
  intro _ k inside e he
  obtain ⟨epoch, proposers, epochNat, computed, member⟩ :=
    initializeProposerLookahead_drawn drawn k inside
  obtain rfl : e = epoch := UInt64.toNat_inj.mp (by rw [he, epochNat]; rfl)
  obtain ⟨validator, found, active⟩ := getBeaconProposerIndices_active computed _ member
  exact isActiveAt_eq_true_iff.mpr ⟨validator, found, active⟩

/-- A slot keeps the invariant. -/
theorem LookaheadActiveOr.advanceSlot {excused : Epoch → Prop}
    (covers : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {state after : BeaconState preset fork} (h : LookaheadActiveOr excused state)
    (ok : Consensus.advanceSlot config checks state = .ok after) :
    LookaheadActiveOr excused after := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have epochedOk := run.epochedOk
  rw [cachedEq] at epochedOk
  obtain ⟨end_, epochedOk⟩ | ⟨inner, same⟩ := processEpochIfLastSlot_cases epochedOk
  · intro fulu k inside e he
    obtain ⟨m, looked, mSlot, mLook, draw, validators, lookEq, -⟩ :=
      processEpoch_lookahead_cut fulu epochedOk
    -- The epoch step shifts the lookahead by one epoch.
    --
    -- It draws the new last epoch from the registry.
    obtain ⟨ahead, last, aheadEq, drawn, spec⟩ := processProposerLookahead_spec draw
    have positive : 0 < preset.SLOTS_PER_EPOCH.toNat :=
      Nat.pos_of_ne_zero fun zero => by simp [zero] at inside
    have epochNext :
        (getCurrentEpoch run.result).toNat =
        (getCurrentEpoch state).toNat + 1 := by
      simp only [getCurrentEpoch_toNat]
      exact nextSlot_epoch_of_boundary run.next_toNat end_
    have kept : ActiveKept (activityFixedEpoch state) state
        run.result :=
      (ActiveKept.of_validators rfl _).trans
        ((activeKept_processEpoch epochedOk).trans (ActiveKept.of_validators rfl _))
    rw [show run.result.proposerLookahead fulu =
      looked.proposerLookahead fulu from congrFun lookEq fulu, spec k inside]
    split
    · rename_i shifted
      rw [show m.proposerLookahead fulu = state.proposerLookahead fulu from congrFun mLook fulu,
        kept e (lookahead_le_fixed covers inside 1 (by rw [he, epochNext]) (Nat.le_refl _))]
      exact h fulu (k + preset.SLOTS_PER_EPOCH.toNat) shifted e (by
        rw [Nat.add_div_right _ positive, he, epochNext]; omega)
    · rename_i unshifted
      have curM : (getCurrentEpoch m).toNat = (getCurrentEpoch state).toNat := by
        simp only [getCurrentEpoch_toNat, mSlot]
      have top : k / preset.SLOTS_PER_EPOCH.toNat = preset.MIN_SEED_LOOKAHEAD.toNat :=
        Nat.div_eq_of_lt_le (by
          have := unshifted
          simp only [Nat.not_lt, Nat.add_mul, Nat.one_mul] at this
          omega) inside
      obtain rfl : e = ahead := UInt64.toNat_inj.mp (by
        rw [he, epochNext, top, aheadEq, curM]
        omega)
      left
      rw [isActiveAt_eq_true_iff,
        show run.result.validators.data =
          m.validators.data from validators]
      exact getBeaconProposerIndices_active drawn _ (by simp)
  · rw [AdvanceSlotRun.result, same]
    refine h.keep covers (UInt64.toNat_inj.mp ?_) rfl (ActiveKept.of_validators rfl _)
    simp only [getCurrentEpoch_toNat]
    exact nextSlot_epoch_of_inside run.next_toNat inner

/-- The upgrades keep the invariant, and Fulu starts it.

From Fulu, an upgrade copies the registry, the slot and the lookahead.

The upgrade must end before PQ, whose upgrade exits each unregistered validator. -/
private theorem LookaheadActive.upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (h : LookaheadActive pre.state) (ok : upgradeNext config checks pre = .ok post)
    (beforePq : post.val.fork < .pq) :
    LookaheadActive post.val.state := by
  by_cases early : .fusaka ≤ pre.fork
  · -- From Fulu, each entry and the validator it names are those of the state before.
    intro late k inside e he
    have held := h early k inside e (by
      rw [he]
      simp only [getCurrentEpoch, (upgradeFrame_upgradeNext ok).slot])
    rw [upgradeNext_proposerLookahead ok early]
    unfold isActiveAt at held ⊢
    rw [upgradeNext_validators_of_electra (Nat.le_trans (by decide) early) ok beforePq]
    exact held
  · -- Before Fulu, only the upgrade to Fulu reaches a fork with a lookahead.
    obtain ⟨fork, state⟩ := pre
    change ¬ .fusaka ≤ fork at early
    cases fork <;>
      simp only [Consensus.upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
        throwThe, MonadExceptOf.throw, reduceCtorEq] at ok <;>
      first
        | (obtain ⟨_, upgraded, rfl⟩ := ok
           first
             | exact LookaheadActive.upgradeToFulu upgraded
             | exact fun fulu => absurd fulu (by dsimp only; decide)
             | exact absurd (by decide) early)

/-- A step of a chain keeps the invariant, when it does not cross into PQ. -/
private theorem LookaheadActive.chainStep
    (covers : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {x y : ForkedBeaconState preset} (step : ChainStep config checks x y)
    (h : LookaheadActive x.state) (within : PqUncrossed x.fork y.fork) :
    LookaheadActive y.state := by
  cases step with
  | slot ok =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
    exact processUpgrades_induction_within (config := config) (checks := checks)
      (forked := ⟨x.fork, advanced⟩) (property := fun u => LookaheadActive u.state)
      (fun held stepOk later => held.upgradeNext stepOk later)
      (lookaheadActive_iff_or.mpr ((lookaheadActive_iff_or.mp h).advanceSlot covers advancedOk))
      upgraded within
  | block engine signed validated ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    exact lookaheadActive_iff_or.mpr
      ((lookaheadActive_iff_or.mp h).processBlock covers blockRun.processedOk)

/-- Along a run from genesis, each proposer of the lookahead is active in its epoch.

The preset must have `MAX_SEED_LOOKAHEAD` above `MIN_SEED_LOOKAHEAD`.

The run must end before PQ, whose upgrade exits each unregistered validator. -/
theorem Run.lookaheadActive {g x : ForkedBeaconState preset}
    (covers : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (genesis : Genesis config checks g) (run : Run config checks g x) (early : x.fork < .pq) :
    LookaheadActive x.state := by
  induction run with
  | nil =>
    have before := genesis.before
    exact fun fulu => (Nat.not_le_of_lt before (Nat.le_trans (by decide) fulu)).elim
  | snoc pre step ih =>
    exact LookaheadActive.chainStep covers step.chainStep
      (ih (Nat.lt_of_le_of_lt step.chainStep.fork_le early)) (.inl early)

/-- Under the lookahead invariant, a successful proposer read returns an active validator.

The validator is active in the state's current epoch, at every fork.

Before Fulu the invariant is vacuous, and the proposer is sampled from the active indices.

From Fulu the invariant constrains the cached proposer indices. -/
theorem LookaheadActive.proposer_active {state : BeaconState preset fork}
    (h : LookaheadActive state) {proposer : ValidatorIndex}
    (ok : getBeaconProposerIndex state = .ok proposer) :
    isActiveAt state (getCurrentEpoch state) proposer.toNat = true := by
  by_cases fulu : .fusaka ≤ fork
  · -- From Fulu the proposer is read from the lookahead, so it is active in the epoch of its slot.
    unfold getBeaconProposerIndex at ok
    simp only [fulu, ↓reduceDIte] at ok
    split at ok
    · cases ok
    · rename_i nonzero
      simp only [pure, Except.pure, Except.ok.injEq] at ok
      subst ok
      have small := toNat_mod_lt (i := state.slot) nonzero
      exact h fulu _ (Nat.lt_of_lt_of_le small (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
        _ (by rw [Nat.div_eq_of_lt small]; rfl)
  · -- Before Fulu the proposer is sampled from the active indices, in a bounded registry.
    have early : fork < .glamsterdam := Nat.lt_trans (Nat.lt_of_not_le fulu) (by decide)
    exact isActiveAt_eq_true_iff.mpr ((mem_getActiveValidatorIndices
      (state.validators.size_le early)).mp (mem_getActiveValidatorIndices_of_getBeaconProposerIndex
        fulu ok))

/-! ### Activation by the epoch of each position -/

/-- From Fulu, each lookahead entry names a validator activated by the epoch of its position.

Position `k` is `k / SLOTS_PER_EPOCH` epochs after the current epoch. -/
def LookaheadActivated (state : BeaconState preset fork) : Prop :=
  ∀ fulu : .fusaka ≤ fork,
    ∀ (k : Nat) (inside : k < (preset.MIN_SEED_LOOKAHEAD.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat),
      ∃ v, state.validators.data[((state.proposerLookahead fulu)[k]'inside).toNat]? = some v ∧
        v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧
        v.activationEpoch.toNat ≤ (getCurrentEpoch state).toNat + k / preset.SLOTS_PER_EPOCH.toNat

/-- A later state with the same lookahead and the lifecycle of the first keeps the invariant. -/
private theorem LookaheadActivated.keep {s t : BeaconState preset fork}
    (h : LookaheadActivated s) (epoch : (getCurrentEpoch s).toNat ≤ (getCurrentEpoch t).toNat)
    (look : t.proposerLookahead = s.proposerLookahead) (life : RegistryLifecycle s t) :
    LookaheadActivated t := by
  intro fulu k inside
  obtain ⟨v, found, assigned, bound⟩ := h fulu k inside
  obtain ⟨w, read, kept⟩ := life.validators _ v found
  refine ⟨w, by rw [look]; exact read, by rw [kept.activationEpoch assigned]; exact assigned, ?_⟩
  rw [kept.activationEpoch assigned]
  omega

/-- A block keeps the invariant. -/
theorem LookaheadActivated.processBlock {engine : ExecutionEngine preset fork}
    {state after : BeaconState preset fork} {block : BeaconBlock preset fork}
    (h : LookaheadActivated state)
    (ok : Consensus.processBlock config checks engine state block = .ok after) :
    LookaheadActivated after :=
  h.keep (by simp only [getCurrentEpoch, (frame_processBlock ok).slot, Nat.le_refl])
    (processBlock_proposerLookahead ok) (registryLifecycle_processBlock ok)

/-- A slot keeps the invariant.

At the end of an epoch the lookahead shifts by one epoch, and the new last epoch is drawn. -/
theorem LookaheadActivated.advanceSlot {state after : BeaconState preset fork}
    (h : LookaheadActivated state) (ok : Consensus.advanceSlot config checks state = .ok after) :
    LookaheadActivated after := by
  have life := registryLifecycle_advanceSlot ok
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have epochedOk := run.epochedOk
  rw [cachedEq] at epochedOk
  obtain ⟨end_, epochedOk⟩ | ⟨inner, same⟩ := processEpochIfLastSlot_cases epochedOk
  · intro fulu k inside
    obtain ⟨m, looked, mSlot, mLook, draw, validators, lookEq, -⟩ :=
      processEpoch_lookahead_cut fulu epochedOk
    -- The epoch step shifts the lookahead by one epoch.
    --
    -- It draws the new last epoch from the registry.
    obtain ⟨ahead, last, aheadEq, drawn, spec⟩ := processProposerLookahead_spec draw
    have positive : 0 < preset.SLOTS_PER_EPOCH.toNat :=
      Nat.pos_of_ne_zero fun zero => by simp [zero] at inside
    have epochNext :
        (getCurrentEpoch run.result).toNat = (getCurrentEpoch state).toNat + 1 := by
      simp only [getCurrentEpoch_toNat]
      exact nextSlot_epoch_of_boundary run.next_toNat end_
    rw [show run.result.proposerLookahead fulu = looked.proposerLookahead fulu from
      congrFun lookEq fulu, spec k inside]
    split
    · rename_i shifted
      rw [show m.proposerLookahead fulu = state.proposerLookahead fulu from congrFun mLook fulu]
      obtain ⟨v, found, assigned, bound⟩ := h fulu (k + preset.SLOTS_PER_EPOCH.toNat) shifted
      obtain ⟨w, read, kept⟩ := life.validators _ v found
      refine ⟨w, read, by rw [kept.activationEpoch assigned]; exact assigned, ?_⟩
      rw [kept.activationEpoch assigned, epochNext]
      rw [Nat.add_div_right _ positive] at bound
      omega
    · rename_i unshifted
      have curM : (getCurrentEpoch m).toNat = (getCurrentEpoch state).toNat := by
        simp only [getCurrentEpoch_toNat, mSlot]
      have top : k / preset.SLOTS_PER_EPOCH.toNat = preset.MIN_SEED_LOOKAHEAD.toNat :=
        Nat.div_eq_of_lt_le (by
          have := unshifted
          simp only [Nat.not_lt, Nat.add_mul, Nat.one_mul] at this
          omega) inside
      -- Each drawn proposer is active in the new last epoch of the lookahead.
      have drawnActivated : ∀ p ∈ last.toList, ∃ v, m.validators.data[p.toNat]? = some v ∧
          v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧
          v.activationEpoch.toNat ≤ (getCurrentEpoch state).toNat + 1 +
            preset.MIN_SEED_LOOKAHEAD.toNat := by
        intro p member
        obtain ⟨v, found, active⟩ := getBeaconProposerIndices_active drawn p member
        have low := UInt64.le_iff_toNat_le.mp (activationLe_of_active active)
        exact ⟨v, found, Internal.assigned_of_active active, by omega⟩
      rw [show run.result.validators.data = m.validators.data from validators, epochNext, top]
      exact drawnActivated _ (by simp)
  · have look : run.result.proposerLookahead = state.proposerLookahead := by
      rw [AdvanceSlotRun.result, same]
    have epoch : (getCurrentEpoch run.result).toNat = (getCurrentEpoch state).toNat := by
      simp only [getCurrentEpoch_toNat]
      exact nextSlot_epoch_of_inside run.next_toNat inner
    exact h.keep (Nat.le_of_eq epoch.symm) look life

/-- The upgrade to Fulu draws the lookahead from its own registry, so it starts the invariant. -/
private theorem LookaheadActivated.upgradeToFulu {pre : BeaconState preset .pectra}
    {post : BeaconState preset .fusaka} (ok : Consensus.upgradeToFulu config pre = .ok post) :
    LookaheadActivated post := by
  simp only [Consensus.upgradeToFulu, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
    Except.ok.injEq] at ok
  obtain ⟨lookahead, drawn, rfl⟩ := ok
  intro _ k inside
  obtain ⟨epoch, proposers, epochNat, computed, member⟩ :=
    initializeProposerLookahead_drawn drawn k inside
  obtain ⟨validator, found, active⟩ := getBeaconProposerIndices_active computed _ member
  exact ⟨validator, found, Internal.assigned_of_active active,
    (UInt64.le_iff_toNat_le.mp (activationLe_of_active active)).trans (Nat.le_of_eq epochNat)⟩

/-- The upgrades before PQ keep the invariant, and Fulu starts it. -/
private theorem LookaheadActivated.upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (h : LookaheadActivated pre.state) (ok : upgradeNext config checks pre = .ok post)
    (beforePq : post.val.fork < .pq) :
    LookaheadActivated post.val.state := by
  by_cases early : .fusaka ≤ pre.fork
  · -- From Fulu, an upgrade copies the lookahead and keeps each activation epoch.
    intro late k inside
    obtain ⟨v, found, assigned, bound⟩ := h early k inside
    obtain ⟨w, read, kept⟩ := (registryLifecycle_upgradeNext ok beforePq).validators _ v found
    refine ⟨w, by rw [upgradeNext_proposerLookahead ok early]; exact read,
      by rw [kept.activationEpoch assigned]; exact assigned, ?_⟩
    rw [kept.activationEpoch assigned]
    simpa only [getCurrentEpoch, (upgradeFrame_upgradeNext ok).slot] using bound
  · -- Before Fulu, only the upgrade to Fulu reaches a fork with a lookahead.
    obtain ⟨fork, state⟩ := pre
    change ¬ .fusaka ≤ fork at early
    cases fork <;>
      simp only [Consensus.upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
        throwThe, MonadExceptOf.throw, reduceCtorEq] at ok <;>
      first
        | (obtain ⟨_, upgraded, rfl⟩ := ok
           first
             | exact LookaheadActivated.upgradeToFulu upgraded
             | exact fun fulu => absurd fulu (by dsimp only; decide)
             | exact absurd (by decide) early)

/-- A step of a chain keeps the invariant, when it does not cross into PQ. -/
private theorem LookaheadActivated.chainStep {x y : ForkedBeaconState preset}
    (step : ChainStep config checks x y) (h : LookaheadActivated x.state)
    (within : PqUncrossed x.fork y.fork) : LookaheadActivated y.state := by
  cases step with
  | slot ok =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
    exact processUpgrades_induction_within (config := config) (checks := checks)
      (forked := ⟨x.fork, advanced⟩) (property := fun u => LookaheadActivated u.state)
      (fun held stepOk later => held.upgradeNext stepOk later)
      (h.advanceSlot advancedOk) upgraded within
  | block engine signed validated ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    exact h.processBlock blockRun.processedOk

/-- Along a run from genesis, each proposer of the lookahead is activated by its epoch.

The run must end before PQ, whose upgrade exits each unregistered validator. -/
theorem Run.lookaheadActivated {g x : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (run : Run config checks g x) (early : x.fork < .pq) :
    LookaheadActivated x.state := by
  induction run with
  | nil =>
    have before := genesis.before
    exact fun fulu => (Nat.not_le_of_lt before (Nat.le_trans (by decide) fulu)).elim
  | snoc pre step ih =>
    exact LookaheadActivated.chainStep step.chainStep
      (ih (Nat.lt_of_le_of_lt step.chainStep.fork_le early)) (.inl early)

/-- Under the invariant, a successful proposer read is activated by the current epoch. -/
theorem LookaheadActivated.proposerActivated {state : BeaconState preset fork}
    (h : LookaheadActivated state) : ProposerActivated state := by
  by_cases fulu : .fusaka ≤ fork
  · -- From Fulu the proposer is the lookahead entry of the slot, in the current epoch.
    intro proposer ok
    unfold getBeaconProposerIndex at ok
    simp only [fulu, ↓reduceDIte] at ok
    split at ok
    · cases ok
    · rename_i nonzero
      simp only [pure, Except.pure, Except.ok.injEq] at ok
      subst ok
      have small := toNat_mod_lt (i := state.slot) nonzero
      obtain ⟨v, found, assigned, bound⟩ := h fulu _
        (Nat.lt_of_lt_of_le small (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
      rw [Nat.div_eq_of_lt small, Nat.add_zero] at bound
      exact ⟨v, found, assigned, UInt64.le_iff_toNat_le.mpr bound⟩
  · exact proposerActivated_of_lt_fulu fulu

end EthLib.Consensus
