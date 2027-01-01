module

public import EthLib.Consensus.Proofs.Proposers
public import EthLib.Consensus.Proofs.Transition.ForkBoundary
public import EthLib.Consensus.Proofs.Transition.PayloadInputs
public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import EthLib.Consensus.Proofs.Transition.SyncCommitteeProvenance
import EthLib.Consensus.Proofs.Transition.Totality.ProposerLookahead

/-!
# Proofs: from Fulu, a run keeps the proposer that the lookahead names for a slot

The upgrade to Fulu draws the proposers of this epoch and of the next epochs of the seed lookahead.

The epoch step moves each kept entry back by one epoch, and fills the last epoch with a fresh draw.

Blocks keep the lookahead, and so do the upgrades to Gloas and to Heze.

So along a run, the entry of a slot names one proposer until the run reaches that slot.

At that slot, the state computes that proposer for its block.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

section Moves

variable {fork : Fork} {state after : BeaconState preset fork}

/-- Two states with the same lookahead of proposers. -/
private def Kept (state after : BeaconState preset fork) : Prop :=
  after.proposerLookahead = state.proposerLookahead

/-- Every state keeps its own lookahead. -/
private theorem Kept.refl (state : BeaconState preset fork) : Kept state state :=
  rfl

/-- Two steps in a row that keep the lookahead keep it. -/
private theorem Kept.trans {first second third : BeaconState preset fork}
    (one : Kept first second) (two : Kept second third) : Kept first third :=
  Eq.trans two one

/-- A step that keeps the inputs of a payload keeps the lookahead. -/
private theorem Kept.of_payloadInputs (inputs : PayloadInputs state after) : Kept state after :=
  inputs.proposerLookahead

/-- From Fulu, the epoch transition moves each kept proposer of the lookahead back by one epoch. -/
theorem processEpoch_proposerLookahead (fulu : .fusaka ≤ fork)
    (computed : processEpoch config checks state = .ok after) {position : Nat}
    (inside : position + preset.SLOTS_PER_EPOCH.toNat <
      (preset.MIN_SEED_LOOKAHEAD.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat) :
    (after.proposerLookahead fulu)[position]? =
      (state.proposerLookahead fulu)[position + preset.SLOTS_PER_EPOCH.toNat]? := by
  obtain ⟨synced, looked, head, lookedOk, tail⟩ := processEpoch_cut .proposerLookahead computed
  -- Each other stage keeps the lookahead.
  have keeps {stage : EpochStage} {a b : BeaconState preset fork}
      (other : stage ≠ .proposerLookahead)
      (ok : EpochStage.action config checks stage a = .ok b) : Kept a b := by
    have edge := EpochStage.action_cases.mp ok
    by_cases reset : stage = .randaoReset
    · subst reset
      obtain ⟨_, _, _, _, _, _, rfl⟩ := processRandaoMixesReset_eq edge
      rfl
    · exact Kept.of_payloadInputs (edge.payloadInputs ⟨reset, other⟩)
  have before : Kept state synced := head.transport Kept Kept.refl (fun one two => one.trans two)
    fun _ member _ _ ok => keeps (ne_of_mem_of_not_mem member (by decide)) ok
  have tailKept : Kept looked after := tail.transport Kept Kept.refl (fun one two => one.trans two)
    fun _ member _ _ ok => keeps (ne_of_mem_of_not_mem member (by decide)) ok
  have lookedOk := EpochStage.action_cases.mp lookedOk
  simp only [EpochStage.Edge, fulu, ↓reduceDIte] at lookedOk
  obtain ⟨_, _, _, _, shifted⟩ := processProposerLookahead_spec lookedOk
  rw [show after.proposerLookahead = looked.proposerLookahead from tailKept, ← before,
    Vector.getElem?_eq_getElem (by omega), Vector.getElem?_eq_getElem inside,
    shifted _ (by omega)]
  simp only [Vector.size, inside, ↓reduceDIte]

/-- From Fulu, the epoch transition fills the last epoch of the lookahead with a fresh draw. -/
theorem processEpoch_proposerLookahead_last
    -- The fork is Fulu or later.
    (fulu : .fusaka ≤ fork)
    -- The epoch transition takes `state` to `after`.
    (computed : processEpoch config checks state = .ok after) :
    -- The epoch `epoch` is `MIN_SEED_LOOKAHEAD + 1` after the current epoch of `state`.
    ∃ epoch last, epoch.toNat =
        (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 ∧
      -- The state after draws the proposers `last` for that epoch.
      getBeaconProposerIndices after epoch = .ok last ∧
      -- The last epoch of the lookahead of `after` holds that draw, slot by slot.
      ∀ (position : Nat) (inside : position < preset.SLOTS_PER_EPOCH.toNat),
        (after.proposerLookahead fulu)[
          preset.MIN_SEED_LOOKAHEAD.toNat * preset.SLOTS_PER_EPOCH.toNat + position]? =
          some last[position] := by
  obtain ⟨-, -, -, -, -, -, -, sameSlot⟩ := processEpoch_lookahead_cut fulu computed
  obtain ⟨drawing, looked, -, lookedOk, tail⟩ := processEpoch_cut .proposerLookahead computed
  -- The stages after the lookahead keep the registry, the mixes and the lookahead.
  have records := EpochTrace.records (by decide) tail
  have kept : after.randaoMixes = looked.randaoMixes ∧
      after.proposerLookahead = looked.proposerLookahead :=
    tail.transport (fun a b : BeaconState preset fork =>
        b.randaoMixes = a.randaoMixes ∧ b.proposerLookahead = a.proposerLookahead)
      (fun _ => ⟨rfl, rfl⟩) (fun one two => ⟨two.1.trans one.1, two.2.trans one.2⟩)
      fun _ member _ _ ok => by
        have inputs := (EpochStage.action_cases.mp ok).payloadInputs
          ⟨ne_of_mem_of_not_mem member (by decide), ne_of_mem_of_not_mem member (by decide)⟩
        exact ⟨inputs.randaoMixes, inputs.proposerLookahead⟩
  have lookedOk := EpochStage.action_cases.mp lookedOk
  simp only [EpochStage.Edge, fulu, ↓reduceDIte] at lookedOk
  -- The lookahead step changes only the lookahead.
  have frame : looked.validators = drawing.validators ∧
      looked.randaoMixes = drawing.randaoMixes ∧ looked.slot = drawing.slot := by
    rw [processProposerLookahead_frame lookedOk]
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨epoch, last, counted, drawn, shifted⟩ := processProposerLookahead_spec lookedOk
  have epochs : (getCurrentEpoch drawing).toNat = (getCurrentEpoch state).toNat := by
    rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, ← frame.2.2, ← records.2.2.2.2, sameSlot]
  refine ⟨epoch, last, by omega, ?_, fun position inside => ?_⟩
  · rw [getBeaconProposerIndices_eq_of_eq epoch (congrArg (·.data) (records.1.trans frame.1))
      (congrArg (·.elements) (kept.1.trans frame.2.1))]
    exact drawn
  · have room : preset.MIN_SEED_LOOKAHEAD.toNat * preset.SLOTS_PER_EPOCH.toNat + position <
        (preset.MIN_SEED_LOOKAHEAD.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    rw [kept.2, Vector.getElem?_eq_getElem room, shifted _ room]
    have far : ¬preset.MIN_SEED_LOOKAHEAD.toNat * preset.SLOTS_PER_EPOCH.toNat + position +
        preset.SLOTS_PER_EPOCH.toNat < (drawing.proposerLookahead fulu).size := by
      simp only [Vector.size, Nat.add_mul, Nat.one_mul]
      omega
    simp only [far, ↓reduceDIte, Option.some.injEq]
    congr 1
    simp only [Vector.size, Nat.add_mul, Nat.one_mul]
    omega

/-- Two states whose lookaheads name the same proposer for each slot that both cover, from Fulu.

The epoch of the second state starts no earlier than that of the first. -/
def ProposerLookaheadShifted (x y : ForkedBeaconState preset) : Prop :=
  currentEpochStart x.state ≤ currentEpochStart y.state ∧
    ∀ (early : .fusaka ≤ x.fork) (late : .fusaka ≤ y.fork) (slot : Nat),
      currentEpochStart y.state ≤ slot →
      slot < currentEpochStart x.state +
        (preset.MIN_SEED_LOOKAHEAD.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat →
      (y.state.proposerLookahead late)[slot - currentEpochStart y.state]? =
        (x.state.proposerLookahead early)[slot - currentEpochStart x.state]?

/-- Every state agrees with itself. -/
theorem ProposerLookaheadShifted.refl (x : ForkedBeaconState preset) :
    ProposerLookaheadShifted x x :=
  ⟨Nat.le_refl _, fun _ _ _ _ _ => rfl⟩

/-- Two agreements in a row give one, when the fork does not move back between them. -/
theorem ProposerLookaheadShifted.trans {first second third : ForkedBeaconState preset}
    (one : ProposerLookaheadShifted first second)
    (two : ProposerLookaheadShifted second third) (forks : first.fork ≤ second.fork) :
    ProposerLookaheadShifted first third :=
  ⟨Nat.le_trans one.1 two.1, fun early late slot low high => by
    rw [two.2 (Nat.le_trans early forks) late slot low (by have := one.1; omega),
      one.2 early (Nat.le_trans early forks) slot (by have := two.1; omega) high]⟩

/-- One slot keeps the proposer of each slot that both lookaheads cover. -/
theorem proposerLookaheadShifted_advanceSlot
    (computed : advanceSlot config checks state = .ok after) :
    ProposerLookaheadShifted ⟨fork, state⟩ ⟨fork, after⟩ := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have epochedOk := run.epochedOk
  rw [cachedEq] at epochedOk
  have startAfter : currentEpochStart run.result =
      (state.slot.toNat + 1) / preset.SLOTS_PER_EPOCH.toNat * preset.SLOTS_PER_EPOCH.toNat := by
    rw [currentEpochStart, getCurrentEpoch_toNat, run.next_toNat]
  unfold ProposerLookaheadShifted
  dsimp only
  rw [startAfter, currentEpochStart, getCurrentEpoch_toNat]
  obtain ⟨boundary, epochedOk⟩ | ⟨inside, same⟩ := processEpochIfLastSlot_cases epochedOk
  · have mod : (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 := by
      have := congrArg UInt64.toNat boundary
      simpa [UInt64.toNat_mod, run.next_toNat] using this
    -- The slot ends the epoch, so the next epoch starts one epoch later.
    rw [Nat.succ_div_of_mod_eq_zero mod, Nat.add_mul, Nat.one_mul]
    refine ⟨by omega, fun fulu _ slot low high => ?_⟩
    have moved := processEpoch_proposerLookahead fulu epochedOk
      (position := slot - (state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat *
        preset.SLOTS_PER_EPOCH.toNat + preset.SLOTS_PER_EPOCH.toNat)) (by omega)
    rw [show slot - state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat * preset.SLOTS_PER_EPOCH.toNat =
      slot - (state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat * preset.SLOTS_PER_EPOCH.toNat +
        preset.SLOTS_PER_EPOCH.toNat) + preset.SLOTS_PER_EPOCH.toNat by omega]
    exact moved
  · have mod : (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat ≠ 0 := fun zero =>
      inside (UInt64.toNat_inj.mp (by simpa [UInt64.toNat_mod, run.next_toNat] using zero))
    -- Inside the epoch, the epoch and the lookahead stay.
    rw [Nat.succ_div_of_mod_ne_zero mod]
    exact ⟨Nat.le_refl _, fun _ _ _ _ _ => by simp only [same]⟩

/-- From Fulu, each entry that one slot adds past the old lookahead comes from a fresh draw.

That draw is on the new state, for the last epoch that the new lookahead covers. -/
theorem proposerLookahead_advanceSlot_drawn
    -- The fork is Fulu or later.
    (fulu : .fusaka ≤ fork)
    -- The slot step takes `state` to `after`.
    (computed : advanceSlot config checks state = .ok after)
    -- The old lookahead does not cover the slot.
    {slot : Nat} {proposer : ValidatorIndex} (beyond : currentEpochStart state +
      (preset.MIN_SEED_LOOKAHEAD.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat ≤ slot)
    -- The new lookahead names `proposer` for the slot.
    (found : (after.proposerLookahead fulu)[slot - currentEpochStart after]? = some proposer) :
    -- The epoch `epoch` is the last that the new lookahead covers.
    ∃ epoch proposers, epoch.toNat =
        (getCurrentEpoch after).toNat + preset.MIN_SEED_LOOKAHEAD.toNat ∧
      -- The draw of its proposers on `after` contains `proposer`.
      getBeaconProposerIndices after epoch = .ok proposers ∧ proposer ∈ proposers.toList := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨writes, cachedEq⟩ := processSlot_ok run.cachedOk
  have epochedOk := run.epochedOk
  rw [cachedEq] at epochedOk
  have inside := (Vector.getElem?_eq_some_iff.mp found).1
  -- Caching the slot keeps the slot.
  have cachedSlot : (writes.apply state).slot = state.slot := rfl
  obtain ⟨boundary, epoch⟩ | ⟨inner, same⟩ := processEpochIfLastSlot_cases epochedOk
  · -- The first slot of the new epoch is one epoch past the old origin.
    have moved : currentEpochStart run.result =
        currentEpochStart state + preset.SLOTS_PER_EPOCH.toNat := by
      simp only [currentEpochStart, getCurrentEpoch_toNat]
      rw [nextSlot_epoch_of_boundary run.next_toNat boundary, Nat.add_mul, Nat.one_mul]
    rw [moved] at found inside
    -- The slot falls in the last epoch of the new lookahead, which the epoch step draws.
    obtain ⟨_, last, counted, drawn, row⟩ := processEpoch_proposerLookahead_last fulu epoch
    let start := preset.MIN_SEED_LOOKAHEAD.toNat * preset.SLOTS_PER_EPOCH.toNat
    let k := slot - (currentEpochStart state + preset.SLOTS_PER_EPOCH.toNat)
    simp only [Nat.add_mul, Nat.one_mul] at inside beyond
    have pos := row (k - start) (by unfold k start; omega)
    rw [show start + (k - start) = k by unfold k start; omega] at pos
    refine ⟨_, last, ?_, drawn, ?_⟩
    · rw [counted, getCurrentEpoch_toNat, getCurrentEpoch_toNat, cachedSlot,
        nextSlot_epoch_of_boundary run.next_toNat boundary]
      omega
    rw [Option.some.inj (found.symm.trans pos)]
    simp
  · -- Within an epoch the lookahead and its origin stay, so the slot was already covered.
    have unmoved : currentEpochStart run.result = currentEpochStart state := by
      simp only [currentEpochStart, getCurrentEpoch_toNat]
      rw [nextSlot_epoch_of_inside run.next_toNat inner]
    rw [unmoved] at inside
    omega

/-- Any count of slots keeps the proposer of each slot that both lookaheads cover. -/
theorem proposerLookaheadShifted_advanceSlots :
    ∀ (count : Nat) {state after : BeaconState preset fork},
      advanceSlots config checks count state = .ok after →
        ProposerLookaheadShifted ⟨fork, state⟩ ⟨fork, after⟩ := fun _ =>
  relation_of_advanceSlots (fun s t => ProposerLookaheadShifted ⟨fork, s⟩ ⟨fork, t⟩)
    (fun _ => ProposerLookaheadShifted.refl _) (fun one two => one.trans two (Nat.le_refl _))
    proposerLookaheadShifted_advanceSlot

/-- From Fulu, the proposer of a state is the entry of its lookahead at its slot.

With no slot in an epoch, the lookahead is empty and the read fails, so both sides are false. -/
theorem getBeaconProposerIndex_eq_ok_iff_proposerLookahead (fulu : .fusaka ≤ fork)
    {index : ValidatorIndex} :
    getBeaconProposerIndex state = .ok index ↔
      (state.proposerLookahead fulu)[state.slot.toNat - currentEpochStart state]? = some index := by
  -- The read uses the position of the slot within its epoch.
  have position : state.slot.toNat - currentEpochStart state =
      (state.slot % preset.SLOTS_PER_EPOCH).toNat := by
    rw [currentEpochStart, getCurrentEpoch_toNat, UInt64.toNat_mod]
    have := Nat.mod_add_div' state.slot.toNat preset.SLOTS_PER_EPOCH.toNat
    omega
  simp only [getBeaconProposerIndex, fulu, ↓reduceDIte, position]
  split
  · rename_i zero
    simp [zero, throw, throwThe, MonadExceptOf.throw]
  · rename_i nonzero
    rw [Vector.getElem?_eq_getElem (Nat.lt_of_lt_of_le (toNat_mod_lt nonzero)
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))]
    simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq]

end Moves

/-- The upgrade to Fulu stores the initial lookahead drawn on the Electra state.

The upgrade draws it on the state it carries over, which has the same validators and mixes. -/
theorem upgradeToFulu_proposerLookahead {pre : BeaconState preset .pectra}
    {after : BeaconState preset .fusaka} (computed : upgradeToFulu config pre = .ok after) :
    initializeProposerLookahead pre = .ok (after.proposerLookahead (by decide)) := by
  simp only [upgradeToFulu, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
    Except.ok.injEq] at computed
  obtain ⟨lookahead, drawn, rfl⟩ := computed
  show initializeProposerLookahead pre = .ok lookahead
  obtain ⟨epochs, each, flat⟩ := initializeProposerLookahead_eq_ok_iff.mp drawn
  refine initializeProposerLookahead_eq_ok_iff.mpr ⟨epochs, fun offset inside => ?_, flat⟩
  -- Both states are at the same epoch and draw the same proposers for each epoch.
  obtain ⟨epoch, counted, row⟩ := each offset inside
  exact ⟨epoch, counted, (getBeaconProposerIndices_eq_of_eq_of_fork (state := pre)
    (other := carryFields config .fusaka pre (by decide) (by decide)) epoch rfl rfl (by decide)
    (by decide)).symm.trans row⟩

/-- From Fulu, an upgrade keeps the lookahead: those to Gloas and to Heze copy it. -/
theorem upgradeNext_proposerLookahead {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) (early : .fusaka ≤ pre.fork) :
    post.val.state.proposerLookahead (Nat.le_trans early (Nat.le_of_lt post.property)) =
      pre.state.proposerLookahead early := by
  obtain ⟨fork, state⟩ := pre
  cases fork
  case fusaka =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    obtain ⟨_, _, _, _, rfl, -⟩ := upgradeToGloas_steps upgraded
    rfl
  case glamsterdam =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    rfl
  -- Every earlier fork is before Fulu, and Heze and the blob forks have no next fork.
  all_goals first
    | exact absurd early (by dsimp only; decide)
    | (simp only [upgradeNext] at computed; cases computed)

/-- An upgrade keeps the slot, and from Fulu the lookahead. -/
private theorem proposerLookaheadShifted_upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) :
    ProposerLookaheadShifted pre post.val := by
  have epoch : getCurrentEpoch post.val.state = getCurrentEpoch pre.state := by
    simp only [getCurrentEpoch, (upgradeFrame_upgradeNext computed).slot]
  unfold ProposerLookaheadShifted currentEpochStart
  refine ⟨Nat.le_of_eq (by rw [epoch]), fun early late _ _ _ => ?_⟩
  rw [epoch, upgradeNext_proposerLookahead computed early]

/-- A step of a chain keeps the proposer of each slot that both lookaheads cover. -/
private theorem ChainStep.proposerLookaheadShifted {x y : ForkedBeaconState preset}
    (step : ChainStep config checks x y) : ProposerLookaheadShifted x y := by
  cases step with
  | slot ok =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
    -- The slot, then each upgrade due at the slot it reaches.
    exact (processUpgrades_induction (forked := ⟨x.fork, advanced⟩)
      (property := fun u => x.fork ≤ u.fork ∧ ProposerLookaheadShifted x u)
      (fun {_ post} ⟨le, holds⟩ stepOk => ⟨Nat.le_trans le (Nat.le_of_lt post.property),
        holds.trans (proposerLookaheadShifted_upgradeNext stepOk) le⟩)
      ⟨Nat.le_refl _, proposerLookaheadShifted_advanceSlot advancedOk⟩ upgraded).2
  | @block _ state after engine signed validated ok =>
    -- A block keeps the slot and the lookahead.
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    have frame := frame_processBlock blockRun.processedOk
    have look := processBlock_proposerLookahead blockRun.processedOk
    have epoch : getCurrentEpoch blockRun.result = getCurrentEpoch state := frame.epochs.1
    unfold ProposerLookaheadShifted currentEpochStart
    refine ⟨Nat.le_of_eq (by dsimp only; rw [epoch]), fun early _ _ _ _ => ?_⟩
    dsimp only
    rw [epoch, look]

/-- A run keeps the proposer of each slot that both lookaheads cover. -/
private theorem Run.proposerLookaheadShifted {x y : ForkedBeaconState preset}
    (run : Run config checks x y) : ProposerLookaheadShifted x y := by
  induction run with
  | nil => exact .refl _
  | snoc pre step ih =>
    exact ih.trans step.chainStep.proposerLookaheadShifted (fork_le_of_chainSteps pre.chainSteps)

/-- From Fulu, a run keeps the proposer that the lookahead of its first state names for a slot. -/
theorem Run.proposerLookahead_getElem? {x y : ForkedBeaconState preset}
    -- A run from `x` to `y`.
    (run : Run config checks x y)
    -- The fork of `x` is Fulu or later, and a slot.
    (fulu : .fusaka ≤ x.fork) {slot : Nat}
    -- The slot is at or after the first slot of the current epoch of `x`.
    (started : currentEpochStart x.state ≤ slot)
    -- A validator index.
    {proposer : ValidatorIndex}
    -- The lookahead of `x` covers the slot and names `proposer` for it.
    (found : (x.state.proposerLookahead fulu)[slot - currentEpochStart x.state]? = some proposer)
    -- The run ends at or before the slot.
    (early : y.state.slot.toNat ≤ slot) :
    -- The lookahead of `y` names the same proposer at the position of the slot.
    (y.state.proposerLookahead (Nat.le_trans fulu (fork_le_of_chainSteps run.chainSteps)))[slot -
        currentEpochStart y.state]? = some proposer := by
  -- The found entry lies inside the lookahead of the first state.
  have inside := (Vector.getElem?_eq_some_iff.mp found).1
  -- The last epoch starts at or before the slot of the last state.
  have reached : currentEpochStart y.state ≤ y.state.slot.toNat := by
    rw [currentEpochStart, getCurrentEpoch_toNat]
    exact Nat.div_mul_le_self _ _
  rw [run.proposerLookaheadShifted.2 fulu _ slot (by omega) (by omega)]
  exact found

/-- From Fulu, the state that a run reaches at a slot computes the proposer named for it earlier.

The name is the entry of that slot in the lookahead of the first state of the run. -/
theorem Run.getBeaconProposerIndex_of_proposerLookahead {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (fulu : .fusaka ≤ x.fork) {slot : Nat}
    (started : currentEpochStart x.state ≤ slot)
    {proposer : ValidatorIndex}
    (found : (x.state.proposerLookahead fulu)[slot - currentEpochStart x.state]? = some proposer)
    (reached : y.state.slot.toNat = slot) :
    getBeaconProposerIndex y.state = .ok proposer := by
  apply (getBeaconProposerIndex_eq_ok_iff_proposerLookahead
    (Nat.le_trans fulu (fork_le_of_chainSteps run.chainSteps))).mpr
  rw [reached]
  exact run.proposerLookahead_getElem? fulu started found (Nat.le_of_eq reached)

/-- After a run leaves Electra, its last state computes the proposer the Electra state draws. -/
theorem Run.getBeaconProposerIndex_of_upgradeToFulu {g x y : ForkedBeaconState preset}
    -- Two Electra states, and a run from `g` to `y`.
    {before pre : BeaconState preset .pectra} (run : Run config checks g y)
    -- A slot step from the Electra state `before` to `x`.
    {step : advanceSlotAcross config checks ⟨.pectra, before⟩ = .ok x}
    -- The run contains that step.
    (member : run.Contains (.slot step))
    -- The fork of `x` is Fulu or later.
    (fulu : .fusaka ≤ x.fork)
    -- The state `pre` is `before` at the new slot, before any upgrade.
    (advanced : advanceSlot config checks before = .ok pre)
    -- An epoch offset of at most the seed lookahead.
    {offset position : Nat} (covered : offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    -- A position within an epoch.
    (inside : position < preset.SLOTS_PER_EPOCH.toNat)
    -- The slot of `y` is that position of the epoch `offset` after the current epoch of `pre`.
    (reached : y.state.slot.toNat =
      currentEpochStart pre + (offset * preset.SLOTS_PER_EPOCH.toNat + position)) :
    -- The epoch `epoch` is `offset` after the current epoch of `pre`.
    ∃ epoch proposers, epoch.toNat = (getCurrentEpoch pre).toNat + offset ∧
      -- The state `pre` draws the proposers `proposers` for that epoch.
      getBeaconProposerIndices pre epoch = .ok proposers ∧
      -- The proposer of `y` is the one drawn at the position.
      getBeaconProposerIndex y.state = .ok proposers[position] := by
  -- The slot step runs the Electra transition before any upgrade.
  obtain ⟨_, tail, _⟩ := run.contains_split (.slot step) member
  obtain ⟨_, advanced', upgrades⟩ := bind_ok_iff.mp step
  cases advanced.symm.trans advanced'
  change processUpgrades config checks ⟨.pectra, pre⟩ = .ok x at upgrades
  -- The upgrades keep the slot, so the epoch starts at the same slot.
  have start : currentEpochStart x.state = currentEpochStart pre := by
    simp only [currentEpochStart, getCurrentEpoch, processUpgrades_slot upgrades]
  rw [processUpgrades] at upgrades
  split at upgrades
  · obtain ⟨next, nextOk, rest⟩ := bind_ok_iff.mp upgrades
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at nextOk
    obtain ⟨after, upgraded, rfl⟩ := nextOk
    obtain ⟨epoch, proposers, counted, row, entries⟩ :=
      initializeProposerLookahead_getElem? (upgradeToFulu_proposerLookahead upgraded) covered
    -- Further upgrades at the same slot copy the initial lookahead.
    obtain ⟨_, same⟩ := processUpgrades_induction (forked := ⟨.fusaka, after⟩)
      (property := fun z => ∃ h : .fusaka ≤ z.fork,
        z.state.proposerLookahead h = after.proposerLookahead (by decide))
      (fun {_ post} ⟨early, kept⟩ ok => ⟨Nat.le_trans early (Nat.le_of_lt post.property),
        (upgradeNext_proposerLookahead ok early).trans kept⟩)
      ⟨Nat.le_refl _, rfl⟩ rest
    refine ⟨epoch, proposers, counted, row, ?_⟩
    -- The rest of the run keeps the proposer of this slot.
    rw [← start] at reached
    apply tail.getBeaconProposerIndex_of_proposerLookahead fulu (Nat.le_add_right _ _) _ reached
    rw [same, Nat.add_sub_cancel_left]
    exact entries position inside
  · -- Without an upgrade the slot would still be in Electra.
    cases upgrades
    exact absurd fulu (by dsimp only; decide)

end EthLib.Consensus
