module

public import EthLib.Consensus.Proofs.ForkChoice.BlockAgreement
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalStatements
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.Indicators
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.QuorumReserve
public import EthLib.Consensus.Proofs.Transition.EffectiveKept
import EthLib.Consensus.Proofs.Transition.EffectiveFall
import EthLib.Consensus.Proofs.Transition.RiseBeforeAltair
import EthLib.Consensus.Proofs.ForkChoice.CheckpointAncestry
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.QuorumDriftBound
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalCoverage
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.ReceiverExits
public import EthLib.Consensus.Proofs.Transition.BuilderPayments
public import EthLib.Consensus.Proofs.Transition.Trace
public import EthLib.Consensus.Proofs.Transition.Upgrade
public import EthLib.Consensus.Proofs.Transition.ValidatorCaps

/-!
# The runs behind the quorum drift of a fast-confirmation call

A call of the fast confirmation rule reads the pulled-up head state of an honest store.

A later state that counts the call's target is on the chain of a block of another honest store.

The drift bound takes runs from one boundary state at the start of the target's epoch.

This file builds those runs from the stores, and so bounds the drift of every call.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- A run from genesis passes a boundary state at the start of the epoch of its last state. -/
private theorem run_boundaryEpoch {g : ForkedBeaconState preset}
    -- The state `g` is a genesis state.
    (genesis : Genesis config checks g)
    -- The increment must be positive and at most the upward band, as on mainnet.
    (bands : preset.IncrementWithinUpwardBand)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The activation balance is at most the largest effective balance before Electra.
    (activation : ActivationWithinMaxEffective preset) :
    -- Take a run from genesis to a last state `x`.
    ∀ {x : ForkedBeaconState preset}, Run config checks g x →
      -- A boundary state is genesis, or follows the transition and upgrades of the first slot.
      ∃ boundary : BeaconState preset x.fork,
        -- A last state at the first slot of an epoch has the boundary state at its own slot.
        (x.state.slot % preset.SLOTS_PER_EPOCH = 0 → boundary.slot = x.state.slot) ∧
        -- The boundary state is in the epoch of the last state.
        getCurrentEpoch boundary = getCurrentEpoch x.state ∧
        -- The bands of hysteresis hold at the boundary state.
        Hysteresis boundary ∧
        -- A run leads from genesis to the boundary state.
        Nonempty (Run config checks g ⟨x.fork, boundary⟩) ∧
        -- Only blocks at that slot lead from the boundary state to the last state.
        Nonempty (Run config checks ⟨x.fork, boundary⟩ x) := by
  intro x run
  induction run with
  | nil =>
    -- Genesis is its own boundary state: it is within the bands.
    exact ⟨g.state, fun _ => rfl, rfl, genesis.hysteresis bands, ⟨.nil⟩, ⟨.nil⟩⟩
  | @snoc middle last pre step ih =>
    cases step with
    | slot ok =>
      by_cases first : last.state.slot % preset.SLOTS_PER_EPOCH = 0
      -- The epoch transition of that step sets the bands.
      --
      -- An upgrade keeps them, since every effective balance is at most its cap.
      · exact ⟨last.state, fun _ => rfl, rfl,
          hysteresis_of_run_slot genesis bands caps activation pre ok first,
          ⟨pre.snoc (.slot ok)⟩, ⟨.nil⟩⟩
      -- Any other state is in the epoch of the state before its last step, at the same fork.
      · have next := (advanceSlotAcross_cases ok).1
        have notFirst : ¬ preset.SLOTS_PER_EPOCH.toNat ∣ middle.state.slot.toNat + 1 := by
          rw [Nat.dvd_iff_mod_eq_zero, ← next]
          intro zero
          exact first (UInt64.toNat_inj.mp (by rw [UInt64.toNat_mod, zero, UInt64.toNat_zero]))
        have same : getCurrentEpoch last.state = getCurrentEpoch middle.state := by
          apply UInt64.toNat_inj.mp
          rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, next, Nat.succ_div]
          simp [notFirst]
        obtain ⟨_, _, -, kept⟩ := advanceSlotAcross_of_same_epoch ok same
        have keptFork : last.fork = middle.fork := by rw [kept]
        obtain ⟨boundary, -, epoch, banded, toBoundary, ⟨rest⟩⟩ := ih
        have extended := rest.snoc (.slot ok)
        have epochLast := epoch.trans same.symm
        subst kept
        exact ⟨boundary, fun atStart => absurd atStart first, epochLast, banded, toBoundary,
          ⟨extended⟩⟩
    | block engine signed due ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      have kept := processBlock_slot blockRun.processedOk
      obtain ⟨boundary, atSlot, epoch, banded, first, ⟨rest⟩⟩ := ih
      exact ⟨boundary, fun atStart => (atSlot (kept ▸ atStart)).trans kept.symm,
        epoch.trans (by simp only [getCurrentEpoch, kept]), banded, first,
        ⟨rest.snoc (.block engine signed due ok)⟩⟩

/-- A run from genesis to a state at the first slot of an epoch passes the boundary state. -/
private theorem run_boundaryState {g : ForkedBeaconState preset}
    -- The state `g` is a genesis state.
    (genesis : Genesis config checks g)
    -- The increment must be positive and at most the upward band, as on mainnet.
    (bands : preset.IncrementWithinUpwardBand)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The activation balance is at most the largest effective balance before Electra.
    (activation : ActivationWithinMaxEffective preset) :
    -- Take a run from genesis to a last state `x`.
    ∀ {x : ForkedBeaconState preset}, Run config checks g x →
      -- The last state is at the first slot of an epoch.
      x.state.slot % preset.SLOTS_PER_EPOCH = 0 →
      -- A boundary state follows the epoch transition and the upgrades of the slot.
      ∃ boundary : BeaconState preset x.fork,
        -- The boundary state is at the slot of the last state.
        boundary.slot = x.state.slot ∧
        -- The bands of hysteresis hold at the boundary state.
        Hysteresis boundary ∧
        -- A run leads from genesis to the boundary state.
        Nonempty (Run config checks g ⟨x.fork, boundary⟩) ∧
        -- Only blocks at that slot lead from the boundary state to the last state.
        Nonempty (Run config checks ⟨x.fork, boundary⟩ x) := by
  intro x run atStart
  -- Genesis is within the bands, and so is the end of the epoch transition of a slot step.
  --
  -- An upgrade keeps them, since every effective balance is at most its cap.
  obtain ⟨boundary, atSlot, -, banded, toBoundary, fromBoundary⟩ :=
    run_boundaryEpoch genesis bands caps activation run
  exact ⟨boundary, atSlot atStart, banded, toBoundary, fromBoundary⟩

/-! ## Runs along the chains of a store -/

/-- The second state is at the same slot or later, and a run reaches it before the next fork. -/
private def RunsTo (config : Config) (checks : SignatureChecks)
    (first second : BeaconState preset fork) : Prop :=
  first.slot ≤ second.slot ∧
    ((∀ next ∈ config.nextConsensusFork fork,
      second.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat) →
      Nonempty (Run config checks ⟨fork, first⟩ ⟨fork, second⟩))

private theorem RunsTo.refl (state : BeaconState preset fork) : RunsTo config checks state state :=
  ⟨UInt64.le_refl _, fun _ => ⟨.nil⟩⟩

private theorem RunsTo.trans {first second third : BeaconState preset fork}
    (one : RunsTo config checks first second) (two : RunsTo config checks second third) :
    RunsTo config checks first third := by
  refine ⟨UInt64.le_trans one.1 two.1, fun before => ?_⟩
  have middle : (∀ next ∈ config.nextConsensusFork fork,
      second.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat) := fun next member =>
    Nat.lt_of_le_of_lt (UInt64.le_iff_toNat_le.mp two.1) (before next member)
  obtain ⟨left⟩ := one.2 middle
  obtain ⟨right⟩ := two.2 before
  exact ⟨left.append right⟩

/-- A block transition is a run. -/
private theorem RunsTo.ofTransition {first second : BeaconState preset fork}
    {engine : ExecutionEngine preset fork} {signed : SignedBeaconBlock preset fork}
    (transitioned : Consensus.stateTransition config checks engine first signed true = .ok second) :
    RunsTo config checks first second := by
  obtain ⟨lower, atBlock⟩ := stateTransition_slot transitioned
  refine ⟨atBlock ▸ UInt64.le_of_lt lower, fun before => ?_⟩
  obtain ⟨_, slots, due, applied, -⟩ := run_of_stateTransition transitioned (atBlock ▸ before)
  exact ⟨slots.snoc (.block engine signed due applied)⟩

/-- Slots processed up to a slot at or before a block, then the rest of its transition, run. -/
private theorem RunsTo.ofPrefix {first middle second : BeaconState preset fork} {slot : Slot}
    {engine : ExecutionEngine preset fork} {signed : SignedBeaconBlock preset fork}
    (prefixOk : processSlots config checks first slot = .ok middle)
    (atMost : slot ≤ signed.message.slot)
    (transitioned : Consensus.stateTransition config checks engine first signed true = .ok second) :
    RunsTo config checks middle second := by
  have middleSlot := (processSlots_slot prefixOk).2
  have secondSlot := (stateTransition_slot transitioned).2
  refine ⟨by rw [middleSlot, secondSlot]; exact atMost, fun before => ?_⟩
  rw [secondSlot] at before
  obtain ⟨run, rfl⟩ := stateTransition_steps transitioned
  have slotsOk := run.advancedOk
  have due : upgradeDue config ⟨fork, run.advanced⟩ = false :=
    upgradeDue_of_before fun next scheduled => run.advanced_slot ▸ before next scheduled
  -- The slots after the prefix, if any, lead to the state the block applies to.
  obtain ⟨slots⟩ : Nonempty (Run config checks ⟨fork, middle⟩ ⟨fork, run.advanced⟩) := by
    rcases UInt64.lt_or_eq_of_le atMost with lower | same
    · obtain ⟨middle', middleOk, restOk⟩ :=
        processSlots_split (processSlots_slot prefixOk).1 lower slotsOk
      rw [Except.ok.inj (middleOk.symm.trans prefixOk)] at restOk
      exact run_of_processSlots restOk before
    · rw [← same] at slotsOk
      rw [Except.ok.inj (slotsOk.symm.trans prefixOk)]
      exact ⟨.nil⟩
  exact ⟨slots.snoc (.block engine signed due run.applied)⟩

variable {store : Store preset fork}

/-- A slot of an epoch within the horizon is before the next fork. -/
private theorem beforeFork_of_epoch {horizon : Epoch}
    (window : ∀ next ∈ config.nextConsensusFork fork, horizon.toNat < next.2.toNat)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) {slot : Slot}
    (inside : slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ horizon.toNat) :
    (∀ next ∈ config.nextConsensusFork fork,
      slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat) := fun next member =>
  (Nat.div_lt_iff_lt_mul positive).mp (Nat.lt_of_le_of_lt inside (window next member))

/-- A store whose epoch is within the horizon holds states before the next fork. -/
private theorem held_beforeFork
    -- An epoch horizon.
    {horizon : Epoch}
    -- The horizon is before the first epoch of the next fork, if there is one.
    (window : ∀ next ∈ config.nextConsensusFork fork, horizon.toNat < next.2.toNat)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- Slots last a positive time.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The handlers build the store from the anchor, and no tick sets its time back.
    (forward : Store.ForwardReachable config anchorState anchorBlock store)
    -- The current epoch of the store, when computed, is at most the horizon.
    (bounded : ∀ epoch, store.getCurrentStoreEpoch config = .ok epoch → epoch ≤ horizon) :
    -- Each slot whose epoch is at most the store's current epoch is before the next fork.
    (∀ epoch, store.getCurrentStoreEpoch config = .ok epoch →
      ∀ slot : Slot, slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ epoch.toNat →
        (∀ next ∈ config.nextConsensusFork fork,
      slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)) ∧
    -- Each state that the store holds is at a slot before the next fork.
    ∀ (root : Root) (state : BeaconState preset fork),
      store.blockStates[root]? = some state →
        (∀ next ∈ config.nextConsensusFork fork,
      state.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat) := by
  -- The current slot is at or after each held state, and in an epoch within the horizon.
  obtain ⟨current, currentOk, -, statesLe⟩ :=
    forward.slots_le_current slots (UInt64.le_of_eq anchorSlot)
  have epochOk : store.getCurrentStoreEpoch config = .ok (computeEpochAtSlot preset current) := by
    simp [Store.getCurrentStoreEpoch, currentOk, bind, Except.bind, pure, Except.pure]
  have within := UInt64.le_iff_toNat_le.mp (bounded _ epochOk)
  have currentNat : (computeEpochAtSlot preset current).toNat =
      current.toNat / preset.SLOTS_PER_EPOCH.toNat := by
    simp only [computeEpochAtSlot, UInt64.toNat_div]
  refine ⟨fun epoch ok slot inside => ?_, fun root state stored => ?_⟩
  · have := UInt64.le_iff_toNat_le.mp (bounded epoch ok)
    exact beforeFork_of_epoch window positive (by omega)
  · have low := UInt64.le_iff_toNat_le.mp (statesLe root state stored)
    exact beforeFork_of_epoch window positive
      (Nat.le_trans (Nat.div_le_div_right low) (currentNat ▸ within))

/-- Honest stores whose epochs stay within a horizon before the next fork hold states before it. -/
theorem Execution.heldStatesBeforeUpgrade_of_bounded
    -- An anchor store, an epoch horizon and a time bound.
    {anchor : Store preset fork} {horizon : Epoch} {limit : ℕ}
    -- The anchor store is the store of the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The honest stores start from the anchor store.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- Slots last a positive time.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The horizon is before the first epoch of the next fork, if there is one.
    (forkWindow : ∀ next ∈ config.nextConsensusFork fork, horizon.toNat < next.2.toNat)
    -- Up to `limit`, the current epoch of each honest store is at most the horizon.
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit) :
    -- Up to `limit`, each state that an honest store holds is at a slot before the next fork.
    HeldStatesBeforeUpgrade (e := e) limit := by
  intro w honest k time next member root state stored
  have forward := e.forwardReachableWith (anchorState := anchorState) (anchorBlock := anchorBlock)
    (fun a member => (start a member) ▸ Store.ForwardReachableWith.anchor anchored) k w honest
  exact (held_beforeFork forkWindow positive slots anchorSlot forward.forwardReachable
    (fun epoch ok => bounded w honest k epoch time ok)).2 root state stored next member

/-- A slot step run is a run, when the last slot is before the next fork. -/
private theorem RunsTo.ofProcessSlots {first second : BeaconState preset fork} {slot : Slot}
    (processed : processSlots config checks first slot = .ok second) :
    RunsTo config checks first second := by
  obtain ⟨lower, reached⟩ := processSlots_slot processed
  exact ⟨reached ▸ UInt64.le_of_lt lower, fun before =>
    run_of_processSlots processed (reached ▸ before)⟩

/-- A state reached from a held state by processed slots runs on from it. -/
private theorem RunsTo.ofReach {first second : BeaconState preset fork}
    (reach : second = first ∨ ∃ slot, processSlots config checks first slot = .ok second) :
    RunsTo config checks first second := by
  rcases reach with rfl | ⟨_, processed⟩
  · exact RunsTo.refl _
  · exact RunsTo.ofProcessSlots processed

/-- The anchor state runs to each state that an honest store holds, before the next fork. -/
private theorem run_of_held
    -- The handlers build the store from the anchor with one setting of the signature checks.
    (forward : Store.ForwardReachableWith config checks anchorState
      anchorBlock store)
    -- Each state that the store holds is at a slot before the next fork.
    (before : ∀ (root : Root) (state : BeaconState preset fork),
      store.blockStates[root]? = some state → (∀ next ∈ config.nextConsensusFork fork,
        state.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat))
    {root : Root} {state : BeaconState preset fork}
    -- The store holds `state` at `root`.
    (stored : store.blockStates[root]? = some state) :
    -- A run reaches `state` from the anchor state.
    Nonempty (Run config checks ⟨fork, anchorState⟩ ⟨fork, state⟩) :=
  forward.reachable.nonempty_run_of_blockState forward.blockStatesFromParents
    (fun next member root state stored => before root state stored next member) stored

/-- A checkpoint read whose block is at or before the start of the epoch names that block. -/
private theorem eq_of_getCheckpointBlock {root checkpoint : Root} {epoch : Epoch} {start : Slot}
    {block : BeaconBlock preset fork}
    (read : store.getCheckpointBlock root epoch = .ok checkpoint)
    (startOk : computeStartSlotAtEpoch preset epoch = .ok start)
    (found : store.blocks[root]? = some block) (atMost : block.slot ≤ start) :
    root = checkpoint := by
  simp only [Store.getCheckpointBlock, bind_ok_iff, mapError_ok_iff, pure, Except.pure,
    Except.ok.injEq] at read
  obtain ⟨start', startOk', node, walk, rooted⟩ := read
  rw [startOk, Except.ok.injEq] at startOk'
  subst startOk'
  rw [Store.getAncestor_of_le (node := ⟨root, .pending⟩) found atMost, Except.ok.injEq] at walk
  rw [← rooted, ← walk]

/-- A held state whose chain reads a checkpoint runs on from the checkpoint's state at its start. -/
private theorem lookahead_runsTo
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The handlers build the store from the anchor with one setting of the signature checks.
    (forward : Store.ForwardReachableWith config checks anchorState anchorBlock store)
    {checkpoint : Checkpoint} {start : Slot} {base : BeaconState preset fork}
    -- The first slot of the checkpoint's epoch is `start`.
    (startOk : computeStartSlotAtEpoch preset checkpoint.epoch = .ok start)
    -- The store holds the state `base` of the checkpoint block.
    (baseFound : store.blockStates[checkpoint.root]? = some base)
    {root : Root} {rootState state : BeaconState preset fork}
    -- The store holds `rootState` at `root`.
    (stored : store.blockStates[root]? = some rootState)
    -- The chain of `root` has the checkpoint's block at the checkpoint's epoch.
    (read : store.getCheckpointBlock root checkpoint.epoch = .ok checkpoint.root)
    -- The state is `rootState`, or `rootState` with more slots processed.
    (reach : state = rootState ∨ ∃ slot, processSlots config checks rootState slot = .ok state)
    -- The state is at `start` or later.
    (later : start ≤ state.slot) :
    -- The checkpoint's state at `start` is `middle`, the lookahead of the checkpoint block's state.
    ∃ middle, lookaheadState config checks base start = .ok middle ∧
      -- The state is at the slot of `middle` or later, and a run reaches it before the next fork.
      RunsTo config checks middle state := by
  -- The lookahead exists: a block of the chain is at the start or later, or the slots reach it.
  obtain ⟨rootBlock, rootFound⟩ := forward.reachable.known_of_blockState stored
  have fromRoot : RunsTo config checks rootState state := RunsTo.ofReach reach
  by_cases far : start ≤ rootBlock.slot
  · obtain ⟨middle, lookOk, toRoot⟩ :=
      forward.relation_of_checkpointPrefix_with (RunsTo config checks) RunsTo.refl
        RunsTo.trans RunsTo.ofTransition RunsTo.ofPrefix (UInt64.le_of_eq anchorSlot) read
        rootFound startOk far baseFound stored
    exact ⟨middle, lookOk, toRoot.trans fromRoot⟩
  · -- A root before the epoch is the checkpoint block, and its state is processed past the start.
    have before := UInt64.not_le.mp far
    obtain rfl : root = checkpoint.root :=
      eq_of_getCheckpointBlock read startOk rootFound (UInt64.le_of_lt before)
    obtain rfl : base = rootState := Option.some.inj (baseFound.symm.trans stored)
    have baseBelow : base.slot < start :=
      (forward.reachable.blockState_slot_eq anchorSlot rootFound stored) ▸ before
    rcases reach with rfl | ⟨slot, processed⟩
    · exact absurd (UInt64.lt_of_lt_of_le baseBelow later) (UInt64.lt_irrefl _)
    · have reached := (processSlots_slot processed).2
      rcases UInt64.lt_or_eq_of_le (reached ▸ later) with lower | same
      · obtain ⟨middle, firstOk, restOk⟩ := processSlots_split baseBelow lower processed
        exact ⟨middle, lookaheadState_eq_ok_iff.mpr (.inl ⟨baseBelow, firstOk⟩),
          RunsTo.ofProcessSlots restOk⟩
      · subst same
        exact ⟨state, lookaheadState_eq_ok_iff.mpr (.inl ⟨baseBelow, processed⟩),
          RunsTo.refl _⟩

/-- The lookahead of a held state to the start of an epoch follows a boundary state there. -/
private theorem boundary_of_lookahead {g : ForkedBeaconState preset}
    -- The state `g` is a genesis state, and a run leads from it to the anchor state.
    (genesis : Genesis config checks g) (history : Run config checks g ⟨fork, anchorState⟩)
    -- The increment must be positive and at most the upward band, as on mainnet.
    (bands : preset.IncrementWithinUpwardBand)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The activation balance is at most the largest effective balance before Electra.
    (activation : ActivationWithinMaxEffective preset)
    {start : Slot} {base middle : BeaconState preset fork}
    -- The slot `start` is the first slot of an epoch.
    (atStart : start % preset.SLOTS_PER_EPOCH = 0)
    -- The slot `start` is before the first slot of the epoch of each next fork.
    (startBefore : (∀ next ∈ config.nextConsensusFork fork,
      start.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat))
    -- A run from the anchor reaches the held state.
    (baseRun : Run config checks ⟨fork, anchorState⟩ ⟨fork, base⟩)
    -- The held state is at the start or before it.
    (baseLe : base.slot ≤ start)
    -- The lookahead of the held state to the start is the state `middle`.
    (lookOk : lookaheadState config checks base start = .ok middle) :
    -- The lookahead state is at the start.
    middle.slot = start ∧
    -- There is a boundary state.
    ∃ boundary : BeaconState preset fork,
      -- The boundary state is at the start.
      boundary.slot = start ∧
      -- The bands of hysteresis hold at the boundary state.
      Hysteresis boundary ∧
      -- Genesis reaches the boundary state.
      Nonempty (Run config checks g ⟨fork, boundary⟩) ∧
      -- At most one block, the held state's own when it is at the start, lies between the two.
      ∃ edge : Run config checks ⟨fork, boundary⟩ ⟨fork, middle⟩, edge.blockCount ≤ 1 ∧
        -- The lookahead state holds the queue of partial withdrawals of the held state.
        ∀ electra : .pectra ≤ fork,
          middle.pendingPartialWithdrawals electra = base.pendingPartialWithdrawals electra := by
  rcases UInt64.lt_or_eq_of_le baseLe with below | same
  · -- Slots reach the start, and the last of them runs the epoch transition.
    have processed : processSlots config checks base start = .ok middle := by
      rcases lookaheadState_eq_ok_iff.mp lookOk with ⟨-, processed⟩ | ⟨late, -⟩
      · exact processed
      · exact absurd below (UInt64.not_lt.mpr late)
    have atSlot := (processSlots_slot processed).2
    obtain ⟨slotRun⟩ := run_of_processSlots processed startBefore
    exact ⟨atSlot, middle, atSlot, hysteresis_of_processSlots bands processed atStart,
      ⟨(history.append baseRun).append slotRun⟩, .nil, Nat.zero_le _,
      fun electra => processSlots_pendingPartialWithdrawals (Nat.le_trans (by decide) electra)
        processed electra⟩
  · -- The held state is at the start, after its own block; the boundary state is before it.
    rcases lookaheadState_eq_ok_iff.mp lookOk with ⟨early, -⟩ | ⟨-, kept⟩
    · exact absurd (same ▸ early) (UInt64.lt_irrefl _)
    subst middle
    obtain ⟨boundary, atSlot, banded, first, ⟨edge⟩⟩ :=
      run_boundaryState genesis bands caps activation (history.append baseRun)
        (show base.slot % preset.SLOTS_PER_EPOCH = 0 from same ▸ atStart)
    have counted := edge.blocks_le_slots (a := start.toNat) (b := start.toNat)
      (by rw [atSlot, same]) (by rw [same])
    exact ⟨same, boundary, atSlot.trans same, banded, first, edge, by omega, fun _ => rfl⟩

/-- A lookahead state is the state itself, or the state with slots processed. -/
private theorem reach_of_lookahead {base middle : BeaconState preset fork} {start : Slot}
    (lookOk : lookaheadState config checks base start = .ok middle) :
    middle = base ∨ ∃ slot, processSlots config checks base slot = .ok middle := by
  rcases lookaheadState_eq_ok_iff.mp lookOk with ⟨-, lookOk⟩ | ⟨-, rfl⟩
  · exact .inr ⟨start, lookOk⟩
  · exact .inl rfl

/-- A successful current-target read implies a slot duration above zero. -/
private theorem slotDuration_pos_of_target {store : Store preset fork} {head : Root}
    {target : Checkpoint} (targetOk : store.getCurrentTarget config head = .ok target) :
    0 < config.SLOT_DURATION_MS := by
  obtain ⟨epoch, checkpoint, epochOk, -, -⟩ := Store.getCurrentTarget_eq_ok_iff.mp targetOk
  simp only [Store.getCurrentStoreEpoch, bind_ok_iff] at epochOk
  obtain ⟨now, nowOk, -⟩ := epochOk
  exact Store.slotDuration_pos nowOk

/-- The target's lookahead reaches the pulled-up state before the next fork. -/
private theorem call_lookahead_run
    -- The stores check signatures with BLS, as the spec pulls the head state up with them.
    {e : Execution (honestForkChoice config .bls sources anchorState anchorBlock assignment
      genesisTimeMs) J}
    -- A time bound, an anchor store and an epoch horizon.
    {limit : ℕ} {anchor : Store preset fork} {horizon : Epoch}
    -- The anchor store is the store of the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The honest stores start from the anchor store.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The horizon is before the first epoch of the next fork, if there is one.
    (window : ∀ next ∈ config.nextConsensusFork fork, horizon.toNat < next.2.toNat)
    -- Up to `limit`, the current epoch of each honest store is at most the horizon.
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    -- The caller `u` is honest.
    {u : ValidatorIndex} (caller : u ∈ J) {n : ℕ}
    -- The call happens after `n` events, by the time `limit`.
    (callTime : (e.world n).time ≤ limit)
    {head : Root} {pulled anc : BeaconState preset fork} {target : Checkpoint}
    -- The caller's pulled-up state of `head` is `pulled`.
    (pulledOk : ((e.world n).state u).getPulledUpHeadState config head = .ok pulled)
    -- The caller's current target in the chain of `head` is `target`.
    (targetOk : ((e.world n).state u).getCurrentTarget config head = .ok target)
    -- The caller holds the state `anc` of the target's block.
    (held : ((e.world n).state u).blockStates[target.root]? = some anc) :
    -- The pulled-up state is in the target's epoch.
    getCurrentEpoch pulled = target.epoch ∧
      -- Each slot whose epoch is at most the target's epoch is before the next fork.
      (∀ slot : Slot, slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ target.epoch.toNat →
        (∀ next ∈ config.nextConsensusFork fork,
          slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)) ∧
      -- The first slot of the target's epoch is `start`.
      ∃ start : Slot, computeStartSlotAtEpoch preset target.epoch = .ok start ∧
      -- The state `anc` is at `start` or before.
      anc.slot ≤ start ∧
      -- The lookahead of `anc` to `start` is `middle`.
      ∃ middle, lookaheadState config .bls anc start = .ok middle ∧
        -- A run reaches `anc` from the anchor state.
        Nonempty (Run config .bls ⟨fork, anchorState⟩ ⟨fork, anc⟩) ∧
        -- A run reaches the pulled-up state from `middle`.
        Nonempty (Run config .bls ⟨fork, middle⟩ ⟨fork, pulled⟩) := by
  have forward := e.forwardReachableWith (anchorState := anchorState) (anchorBlock := anchorBlock)
    (fun a member => (start a member) ▸ Store.ForwardReachableWith.anchor anchored) n u caller
  obtain ⟨epoch, checkpoint, epochOk, checkpointOk, rfl⟩ :=
    Store.getCurrentTarget_eq_ok_iff.mp targetOk
  have slots := slotDuration_pos_of_target targetOk
  obtain ⟨epochBefore, heldBefore⟩ := held_beforeFork window positive slots anchorSlot
    forward.forwardReachable (fun epoch ok => bounded u caller n epoch callTime ok)
  dsimp only at held ⊢
  obtain ⟨boundary, aBlock, boundaryOk, aFound, aLe, -⟩ :=
    Store.isAncestor_of_getCheckpointBlock checkpointOk
  have boundaryNat := (computeStartSlotAtEpoch_ok_iff.mp boundaryOk).2
  have ancSlot : anc.slot = aBlock.slot :=
    forward.reachable.blockState_slot_eq anchorSlot aFound held
  have ancLe : anc.slot ≤ boundary := ancSlot ▸ aLe
  have pulledEpoch := forward.forwardReachable.pulledUpHeadState_epoch positive epochOk pulledOk
  simp only [Store.getPulledUpHeadState, bind_ok_iff] at pulledOk
  obtain ⟨headState, headOk, current, currentOk, pulledOk⟩ := pulledOk
  have headStored := Store.blockState_ok_iff.mp headOk
  obtain rfl : current = epoch := Except.ok.inj (currentOk.symm.trans epochOk)
  -- The pulled-up head state is the head state, or the target state processed to the start.
  obtain ⟨pulledReach, pulledLater⟩ :
      (pulled = headState ∨ ∃ slot, processSlots config .bls headState slot = .ok pulled) ∧
        boundary ≤ pulled.slot := by
    split at pulledOk
    · simp only [bind_ok_iff] at pulledOk
      obtain ⟨boundary', boundaryOk', processed⟩ := pulledOk
      obtain rfl : boundary = boundary' :=
        Except.ok.inj (boundaryOk.symm.trans (mapError_ok_iff.mp boundaryOk'))
      have processed := mapError_ok_iff.mp processed
      have atSlot := (processSlots_slot processed).2
      exact ⟨.inr ⟨boundary, processed⟩, UInt64.le_of_eq atSlot.symm⟩
    · rename_i notOlder
      simp only [pure, Except.pure, Except.ok.injEq] at pulledOk
      subst pulledOk
      have notOlderNat := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp notOlder)
      rw [getCurrentEpoch_toNat] at notOlderNat
      refine ⟨.inl rfl, ?_⟩
      rw [UInt64.le_iff_toNat_le, boundaryNat]
      exact (Nat.le_div_iff_mul_le positive).mp notOlderNat
  obtain ⟨middle, lookOk, toPulled⟩ := lookahead_runsTo anchorSlot forward
    (checkpoint := ⟨current, checkpoint⟩) boundaryOk held headStored checkpointOk pulledReach
    pulledLater
  have epochBoundaryOk : ∀ slot : Slot, slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤
      current.toNat → (∀ next ∈ config.nextConsensusFork fork,
      slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat) :=
    epochBefore current epochOk
  obtain ⟨tail⟩ := toPulled.2
    (epochBoundaryOk pulled.slot (by rw [← getCurrentEpoch_toNat, pulledEpoch]))
  exact ⟨pulledEpoch, epochBoundaryOk, boundary, boundaryOk, ancLe, middle, lookOk,
    run_of_held forward heldBefore held, ⟨tail⟩⟩

/-- A boundary state within the hysteresis bands reaches the pulled-up head state. -/
private theorem call_runs
    -- The stores check signatures with BLS, as the spec pulls the head state up with them.
    {e : Execution (honestForkChoice config .bls sources anchorState anchorBlock assignment
      genesisTimeMs) J}
    -- A time bound, an anchor store and an epoch horizon.
    {limit : ℕ} {anchor : Store preset fork} {horizon : Epoch}
    -- The anchor store is the store of the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The honest stores start from the anchor store.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The genesis state `g` is built from deposits.
    {g : ForkedBeaconState preset} (genesis : Genesis config .bls g)
    -- A run with BLS checks reaches the anchor state from `g`.
    (history : Run config .bls g ⟨fork, anchorState⟩)
    -- The horizon is before the first epoch of the next fork, if there is one.
    (window : ∀ next ∈ config.nextConsensusFork fork, horizon.toNat < next.2.toNat)
    -- Up to `limit`, the current epoch of each honest store is at most the horizon.
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    -- The increment is positive and at most the upward band of hysteresis.
    (bands : preset.IncrementWithinUpwardBand)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The activation balance is at most the largest effective balance before Electra.
    (activation : ActivationWithinMaxEffective preset)
    -- The caller `u` is honest.
    {u : ValidatorIndex} (caller : u ∈ J) {n : ℕ}
    -- The call happens after `n` events, by the time `limit`.
    (callTime : (e.world n).time ≤ limit)
    {head : Root} {pulled anc : BeaconState preset fork} {target : Checkpoint}
    -- The caller's pulled-up state of `head` is `pulled`.
    (pulledOk : ((e.world n).state u).getPulledUpHeadState config head = .ok pulled)
    -- The caller's current target in the chain of `head` is `target`.
    (targetOk : ((e.world n).state u).getCurrentTarget config head = .ok target)
    -- The caller holds the state `anc` of the target's block.
    (held : ((e.world n).state u).blockStates[target.root]? = some anc) :
    -- The pulled-up state is in the target's epoch.
    getCurrentEpoch pulled = target.epoch ∧
      -- Each slot whose epoch is at most the target's epoch is before the next fork.
      (∀ slot : Slot, slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ target.epoch.toNat →
        (∀ next ∈ config.nextConsensusFork fork,
          slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)) ∧
      -- The first slot of the target's epoch is `start`.
      ∃ start : Slot, computeStartSlotAtEpoch preset target.epoch = .ok start ∧
      -- The state `anc` is at `start` or before.
      anc.slot ≤ start ∧
      -- A boundary state and a middle state exist.
      ∃ boundary middle : BeaconState preset fork,
        -- The lookahead of `anc` to `start` is `middle`.
        lookaheadState config .bls anc start = .ok middle ∧
        -- The middle state is at `start`.
        middle.slot = start ∧
        -- The boundary state is at `start`.
        boundary.slot = start ∧
        -- Its effective balances lie within the bands of hysteresis.
        Hysteresis boundary ∧
        -- A run from genesis reaches the boundary state.
        Nonempty (Run config .bls g ⟨fork, boundary⟩) ∧
        -- From Electra, `middle` keeps the pending partial withdrawals of `anc`.
        (∀ electra : .pectra ≤ fork,
          middle.pendingPartialWithdrawals electra = anc.pendingPartialWithdrawals electra) ∧
        -- A run `edge` goes from `boundary` to `middle`, and a run `tail` on to `pulled`.
        ∃ (edge : Run config .bls ⟨fork, boundary⟩ ⟨fork, middle⟩)
          (tail : Run config .bls ⟨fork, middle⟩ ⟨fork, pulled⟩),
          -- The run `edge` has at most one block.
          edge.blockCount ≤ 1 ∧
          -- Together the runs have at most one block per slot from the epoch's start to `pulled`.
          edge.blockCount + tail.blockCount ≤
            pulled.slot.toNat - target.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat + 1 := by
  obtain ⟨pulledEpoch, epochBoundaryOk, boundary, boundaryOk, ancLe, middle, lookOk, ⟨ancRun⟩,
    ⟨tail⟩⟩ := call_lookahead_run anchored start anchorSlot positive window bounded
      caller callTime pulledOk targetOk held
  have boundaryNat := (computeStartSlotAtEpoch_ok_iff.mp boundaryOk).2
  have atStart : boundary % preset.SLOTS_PER_EPOCH = 0 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_mod, boundaryNat, Nat.mul_mod_left, UInt64.toNat_zero]
  have boundaryBefore :=
    epochBoundaryOk boundary (by rw [boundaryNat, Nat.mul_div_cancel _ positive])
  obtain ⟨middleBoundary, start, startSlot, banded, first, edge, single, queue⟩ :=
    boundary_of_lookahead genesis history bands caps activation atStart
      boundaryBefore ancRun ancLe lookOk
  have counted := (edge.append tail).blocks_le_slots (a := boundary.toNat)
    (b := pulled.slot.toNat) (by rw [startSlot]) (Nat.le_refl _)
  rw [Run.blockCount_append, boundaryNat] at counted
  exact ⟨pulledEpoch, epochBoundaryOk, boundary, boundaryOk, ancLe, start, middle, lookOk,
    middleBoundary, startSlot, banded, first, queue, edge, tail, single, counted⟩

/-- The runs of a call, from one state at the start of its target's epoch. -/
private theorem runs_of_call
    -- The spec pulls the head state up with BLS checks, so the stores check signatures with BLS.
    {e : Execution (honestForkChoice config .bls sources anchorState anchorBlock assignment
      genesisTimeMs) J}
    {limit : ℕ} {anchor : Store preset fork} {horizon : Epoch}
    -- The anchor store comes from a successful read of the fork-choice store of the anchor.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Every honest participant starts at the anchor store.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- Slots last a positive time.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The state `g` is a genesis state.
    {g : ForkedBeaconState preset} (genesis : Genesis config .bls g)
    -- A run leads from genesis to the anchor state.
    (history : Run config .bls g ⟨fork, anchorState⟩)
    -- The horizon is before the epoch of the next fork.
    (window : ∀ next ∈ config.nextConsensusFork fork, horizon.toNat < next.2.toNat)
    -- Through `limit`, honest stores have current epochs within the horizon.
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    -- Through `limit`, a root that two honest stores hold names the same block in both.
    (agree : ∀ a ∈ J, ∀ b ∈ J, ∀ i j, (e.world i).time ≤ limit → (e.world j).time ≤ limit →
      ∀ (r : Root) (left right : BeaconBlock preset fork),
      ((e.world i).state a).blocks[r]? = some left →
      ((e.world j).state b).blocks[r]? = some right → left = right)
    -- The increment must be positive and at most the upward band, as on mainnet.
    (bands : preset.IncrementWithinUpwardBand)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The activation balance is at most the largest effective balance before Electra.
    (activation : ActivationWithinMaxEffective preset)
    -- The caller `u` is honest.
    {u : ValidatorIndex} (caller : u ∈ J)
    -- The call's time is at most `limit`.
    {n : ℕ} (callTime : (e.world n).time ≤ limit)
    {head : Root} {pulled anc : BeaconState preset fork} {target : Checkpoint}
    -- The caller's pulled-up head state is `pulled`.
    (pulledOk : ((e.world n).state u).getPulledUpHeadState config head = .ok pulled)
    -- The caller's current target in the chain of the head is `target`.
    (targetOk : ((e.world n).state u).getCurrentTarget config head = .ok target)
    -- The caller holds the state `anc` of the target block.
    (held : ((e.world n).state u).blockStates[target.root]? = some anc)
    -- The receiver `w` is honest.
    {w : ValidatorIndex} (receiver : w ∈ J)
    -- The receiver's time is at most `limit`.
    {k : ℕ} (receiveTime : (e.world k).time ≤ limit)
    {root : Root} {rootState state : BeaconState preset fork}
    -- The receiver holds the state `rootState` of the block `root`.
    (stored : ((e.world k).state w).blockStates[root]? = some rootState)
    -- The checkpoint block of that chain for the target's epoch is the target.
    (read : ((e.world k).state w).getCheckpointBlock root target.epoch = .ok target.root)
    -- The receiver state is that block's state, or that state run through slots to a later slot.
    (reach : state = rootState ∨ ∃ slot, processSlots config .bls rootState slot = .ok state)
    -- The receiver state is at or after the target's epoch.
    (later : target.epoch ≤ getCurrentEpoch state)
    -- The receiver state's epoch is at most the horizon.
    (inside : getCurrentEpoch state ≤ horizon) :
    -- The pulled-up head state is in the target's epoch.
    getCurrentEpoch pulled = target.epoch ∧
      -- There are a boundary state and a middle state.
      ∃ boundary middle : BeaconState preset fork,
        -- The boundary state and the middle state are both in the target's epoch.
        getCurrentEpoch boundary = target.epoch ∧ getCurrentEpoch middle = target.epoch ∧
        -- The boundary state is right after the epoch transition, so the bands of hysteresis hold.
        Hysteresis boundary ∧
        -- Genesis reaches the boundary state.
        Nonempty (Run config .bls g ⟨fork, boundary⟩) ∧
        -- The middle state holds the queue of partial withdrawals of the target block's state.
        (∀ electra : .pectra ≤ fork,
          middle.pendingPartialWithdrawals electra = anc.pendingPartialWithdrawals electra) ∧
        -- Runs lead from the boundary state to the middle state and on to the pulled-up head state.
        ∃ (edge : Run config .bls ⟨fork, boundary⟩ ⟨fork, middle⟩)
          (tail : Run config .bls ⟨fork, middle⟩ ⟨fork, pulled⟩),
          -- At most one block lies in between: the target block, when it starts the epoch.
          edge.blockCount ≤ 1 ∧
          -- After the boundary state, at most one block per slot leads to the pulled-up head state.
          edge.blockCount + tail.blockCount ≤
            pulled.slot.toNat - target.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat + 1 ∧
          -- A run leads from the middle state to the receiver state.
          Nonempty (Run config .bls ⟨fork, middle⟩ ⟨fork, state⟩) ∧
          -- The anchor state runs on to the middle state.
          Nonempty (Run config .bls ⟨fork, anchorState⟩ ⟨fork, middle⟩) := by
  obtain ⟨pulledEpoch, epochBefore, start', startOk, -, boundary, middle, lookOk, middleSlot,
    boundarySlot, banded, first, queue, edge, tail, single, counted⟩ :=
    call_runs anchored start anchorSlot positive genesis history window bounded
      bands caps activation caller callTime pulledOk targetOk held
  have startNat := (computeStartSlotAtEpoch_ok_iff.mp startOk).2
  have epochAt {s : BeaconState preset fork} (atSlot : s.slot = start') :
      getCurrentEpoch s = target.epoch := by
    simp only [getCurrentEpoch, atSlot]
    exact computeEpochAtSlot_computeStartSlotAtEpoch (UInt64.lt_iff_toNat_lt.mpr positive) startOk
  -- The receiver holds the same target state, and its state runs on from the middle state.
  have forward := e.forwardReachableWith (anchorState := anchorState) (anchorBlock := anchorBlock)
    (fun a member => (start a member) ▸ Store.ForwardReachableWith.anchor anchored) k w receiver
  obtain ⟨-, aBlockW, -, aFoundW, -, -⟩ := Store.isAncestor_of_getCheckpointBlock read
  obtain ⟨ancW, heldW, -⟩ := forward.reachable.blockStatesFromParents aFoundW
  obtain rfl : anc = ancW := e.blockStates_eq anchored (start u caller)
    (start w receiver) (agree u caller w receiver n k callTime receiveTime) held heldW
  have stateLater : start' ≤ state.slot := by
    have := UInt64.le_iff_toNat_le.mp later
    rw [getCurrentEpoch_toNat] at this
    rw [UInt64.le_iff_toNat_le, startNat]
    exact (Nat.le_div_iff_mul_le positive).mp this
  obtain ⟨middle', lookOk', toState⟩ :=
    lookahead_runsTo anchorSlot forward startOk heldW stored read reach stateLater
  obtain rfl : middle = middle' := Except.ok.inj (lookOk.symm.trans lookOk')
  obtain ⟨toStateRun⟩ := toState.2 (beforeFork_of_epoch window positive
    (by rw [← getCurrentEpoch_toNat]; exact UInt64.le_iff_toNat_le.mp inside))
  -- The anchor state runs on to the target state, and on to the middle state by slots.
  obtain ⟨-, heldBeforeW⟩ := held_beforeFork window positive slots anchorSlot
    forward.forwardReachable (fun epoch ok => bounded w receiver k epoch receiveTime ok)
  obtain ⟨ancRun⟩ := run_of_held forward heldBeforeW heldW
  have middleBefore : (∀ next ∈ config.nextConsensusFork fork,
      middle.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat) :=
    epochBefore _ (by rw [middleSlot, startNat, Nat.mul_div_cancel _ positive])
  obtain ⟨ancToMiddle⟩ :=
    (RunsTo.ofReach (checks := .bls) (reach_of_lookahead lookOk)).2 middleBefore
  exact ⟨pulledEpoch, boundary, middle, epochAt boundarySlot, epochAt middleSlot, banded, first,
    queue, edge, tail, single, counted, ⟨toStateRun⟩, ⟨ancRun.append ancToMiddle⟩⟩

/-! ## Runs of the pin's window -/

/-- The runs and epochs that the pin's drift setting needs, for one call and one counting state. -/
theorem setting_runs_of_call
    -- The stores check signatures with BLS; no hypothesis bounds the fork from below.
    {e : Execution (honestForkChoice config .bls sources anchorState anchorBlock assignment
      genesisTimeMs) J}
    -- A time bound, an anchor store and an epoch horizon.
    {limit : ℕ} {anchor : Store preset fork} {horizon : Epoch}
    -- The anchor store is the store of the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The honest stores start from the anchor store.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The genesis state `g` is built from deposits.
    {g : ForkedBeaconState preset} (genesis : Genesis config .bls g)
    -- A run with BLS checks reaches the anchor state from `g`.
    (history : Run config .bls g ⟨fork, anchorState⟩)
    -- The horizon is before the first epoch of the next fork, if there is one.
    (window : ∀ next ∈ config.nextConsensusFork fork, horizon.toNat < next.2.toNat)
    -- Up to `limit`, the current epoch of each honest store is at most the horizon.
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    -- The caller `u` is honest.
    {u : ValidatorIndex} (caller : u ∈ J) {n : ℕ}
    -- The call happens after `n` events, by the time `limit`.
    (callTime : (e.world n).time ≤ limit)
    {head : Root} {pulled anc fin : BeaconState preset fork} {target : Checkpoint}
    -- The caller's pulled-up state of `head` is `pulled`.
    (pulledOk : ((e.world n).state u).getPulledUpHeadState config head = .ok pulled)
    -- The caller's current target in the chain of `head` is `target`.
    (targetOk : ((e.world n).state u).getCurrentTarget config head = .ok target)
    -- The caller holds the state `anc` of the target's block.
    (held : ((e.world n).state u).blockStates[target.root]? = some anc)
    -- If the finalized epoch of `anc` is after the anchor's, the caller holds `fin` at its root.
    (finHeld : getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch →
      ((e.world n).state u).blockStates[anc.finalizedCheckpoint.root]? = some fin)
    -- If the finalized epoch of `anc` is at most the anchor's, `fin` is the anchor state.
    (finAnchor : anc.finalizedCheckpoint.epoch ≤ getCurrentEpoch anchorState → fin = anchorState)
    -- If that epoch is after the anchor's, the caller's target chain has the finalized block.
    (ancRead : getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch →
      ((e.world n).state u).getCheckpointBlock target.root anc.finalizedCheckpoint.epoch =
        .ok anc.finalizedCheckpoint.root)
    -- The receiver `w` is honest.
    {w : ValidatorIndex} (receiver : w ∈ J) {k : ℕ}
    -- The receiver's store is read after `k` events, by the time `limit`.
    (receiveTime : (e.world k).time ≤ limit)
    -- The caller and the receiver hold the same block at each root that both hold.
    (agree : ∀ (r : Root) (left right : BeaconBlock preset fork),
      ((e.world n).state u).blocks[r]? = some left →
      ((e.world k).state w).blocks[r]? = some right → left = right)
    {root : Root} {rootState counted : BeaconState preset fork}
    -- The receiver holds `rootState` at `root`.
    (stored : ((e.world k).state w).blockStates[root]? = some rootState)
    -- The counting state is `rootState`, or `rootState` with more slots processed.
    (reach : counted = rootState ∨ ∃ slot, processSlots config .bls rootState slot = .ok counted)
    -- If the finalized epoch of `anc` is after the anchor's, the receiver's chain of `root` has it.
    (finRead : getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch →
      ((e.world k).state w).getCheckpointBlock root anc.finalizedCheckpoint.epoch =
        .ok anc.finalizedCheckpoint.root)
    -- The counting state is in the target's epoch or later.
    (later : target.epoch ≤ getCurrentEpoch counted)
    -- The epoch of the counting state is at most the horizon.
    (inside : getCurrentEpoch counted ≤ horizon) :
    -- The pulled-up state is in the target's epoch.
    getCurrentEpoch pulled = target.epoch ∧
      -- A run reaches the finalized block's state `fin` from the anchor state.
      Nonempty (Run config .bls ⟨fork, anchorState⟩ ⟨fork, fin⟩) ∧
      -- A split state exists.
      ∃ split : BeaconState preset fork,
        -- A run from genesis reaches `fin`, through the anchor state.
        Nonempty (Run config .bls g ⟨fork, fin⟩) ∧
        -- A run reaches the split state from `fin`.
        Nonempty (Run config .bls ⟨fork, fin⟩ ⟨fork, split⟩) ∧
        -- A run reaches the pulled-up head state from the split state.
        Nonempty (Run config .bls ⟨fork, split⟩ ⟨fork, pulled⟩) ∧
        -- A run reaches the counting state from the split state.
        Nonempty (Run config .bls ⟨fork, split⟩ ⟨fork, counted⟩) ∧
        -- The split state is at or after the finalized epoch of `anc`.
        anc.finalizedCheckpoint.epoch ≤ getCurrentEpoch split ∧
        -- The epoch of the pulled-up state is at most that of the counting state.
        getCurrentEpoch pulled ≤ getCurrentEpoch counted := by
  obtain ⟨sound, -, -⟩ := DirectSafety.run_justified_separated history genesis
  have slots := slotDuration_pos_of_target targetOk
  have forward (v : ValidatorIndex) (honest : v ∈ J) (i : ℕ) :=
    e.forwardReachableWith (anchorState := anchorState) (anchorBlock := anchorBlock)
      (fun a member => (start a member) ▸ Store.ForwardReachableWith.anchor anchored) i v honest
  obtain ⟨-, heldBefore⟩ := held_beforeFork window positive slots anchorSlot
    (forward u caller n).forwardReachable (fun epoch ok => bounded u caller n epoch callTime ok)
  obtain ⟨-, heldBeforeW⟩ := held_beforeFork window positive slots anchorSlot
    (forward w receiver k).forwardReachable
    (fun epoch ok => bounded w receiver k epoch receiveTime ok)
  -- The target's lookahead reaches the pulled-up state on the caller's branch.
  obtain ⟨pulledEpoch, epochBefore, startE, startEOk, ancLe, middleE, lookE, ⟨ancRun⟩, ⟨tailM⟩⟩ :=
    call_lookahead_run anchored start anchorSlot positive window bounded caller callTime
      pulledOk targetOk held
  have middleSlot := lookaheadState_slot ancLe lookE
  have startENat := (computeStartSlotAtEpoch_ok_iff.mp startEOk).2
  have epochAt {s : BeaconState preset fork} {epoch : Epoch} {slot : Slot}
      (startOk : computeStartSlotAtEpoch preset epoch = .ok slot) (atSlot : s.slot = slot) :
      getCurrentEpoch s = epoch := by
    simp only [getCurrentEpoch, atSlot]
    exact computeEpochAtSlot_computeStartSlotAtEpoch (UInt64.lt_iff_toNat_lt.mpr positive) startOk
  have middleBefore : (∀ next ∈ config.nextConsensusFork fork,
      middleE.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat) :=
    epochBefore _ (by rw [middleSlot, startENat, Nat.mul_div_cancel _ positive])
  have countedBefore : (∀ next ∈ config.nextConsensusFork fork,
      counted.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat) :=
    beforeFork_of_epoch window positive
      (by rw [← getCurrentEpoch_toNat]; exact UInt64.le_iff_toNat_le.mp inside)
  have countedLater := UInt64.le_iff_toNat_le.mp later
  rw [getCurrentEpoch_toNat] at countedLater
  have ancReach := reach_of_lookahead lookE
  refine ⟨pulledEpoch, ?_⟩
  -- The split state, with its runs from genesis through `fin` to the middle and counted states.
  --
  -- Once finality has passed the anchor, it is the lookahead of `fin` to its epoch's start.
  --
  -- The counting state's chain reads the same finalized checkpoint, so it has the same split.
  --
  -- Before finality has passed the anchor, the split state is the anchor state.
  --
  -- In both cases a run leads from the anchor state to `fin`.
  suffices runs : Nonempty (Run config .bls ⟨fork, anchorState⟩ ⟨fork, fin⟩) ∧
      ∃ split : BeaconState preset fork,
      Nonempty (Run config .bls g ⟨fork, fin⟩) ∧
      Nonempty (Run config .bls ⟨fork, fin⟩ ⟨fork, split⟩) ∧
      Nonempty (Run config .bls ⟨fork, split⟩ ⟨fork, middleE⟩) ∧
      Nonempty (Run config .bls ⟨fork, split⟩ ⟨fork, counted⟩) ∧
      anc.finalizedCheckpoint.epoch ≤ getCurrentEpoch split by
    obtain ⟨anchorToFin, split, toFin, fromFin, ⟨toMiddle⟩, toCounted, finalizedLe⟩ := runs
    exact ⟨anchorToFin, split, toFin, fromFin, ⟨toMiddle.append tailM⟩, toCounted, finalizedLe,
      pulledEpoch ▸ later⟩
  by_cases guard : getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch
  · -- After the anchor: the split is the finalized block's state at the start of its epoch.
    have finStored := finHeld guard
    obtain ⟨startF, fBlock, startFOk, fFound, fLe, -⟩ :=
      Store.isAncestor_of_getCheckpointBlock (ancRead guard)
    have startFNat := (computeStartSlotAtEpoch_ok_iff.mp startFOk).2
    have finSlot : fin.slot = fBlock.slot :=
      (forward u caller n).reachable.blockState_slot_eq anchorSlot fFound finStored
    -- The finalized epoch is at most the target's: the target block's state settled it.
    have ancHolds := ((forward u caller n).reachable.ordered sound).2 held
    have settled := UInt64.le_iff_toNat_le.mp (UInt64.le_trans
      (Store.finalized_le_currentJustified ancHolds.ordered)
      (UInt64.le_trans ancHolds.settled (getPreviousEpoch_le _)))
    have ancEpoch : (getCurrentEpoch anc).toNat ≤ target.epoch.toNat := by
      rw [getCurrentEpoch_toNat]
      have := UInt64.le_iff_toNat_le.mp ancLe
      rw [startENat] at this
      exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact this)
    have finalizedLe : startF.toNat ≤ startE.toNat := by
      rw [startFNat, startENat]
      exact Nat.mul_le_mul_right _ (by omega)
    obtain ⟨split, lookF, toMiddleE⟩ := lookahead_runsTo anchorSlot (forward u caller n)
      startFOk finStored held (ancRead guard) ancReach
      (by rw [middleSlot, UInt64.le_iff_toNat_le]; exact finalizedLe)
    -- The receiver holds the same finalized block's state, and so the same split state.
    obtain ⟨-, fBlockW, -, fFoundW, -, -⟩ := Store.isAncestor_of_getCheckpointBlock
      (finRead guard)
    obtain ⟨finW, finStoredW, -⟩ :=
      (forward w receiver k).reachable.blockStatesFromParents fFoundW
    obtain rfl : fin = finW := e.blockStates_eq anchored (start u caller)
      (start w receiver) agree finStored finStoredW
    obtain ⟨split', lookF', toCounted⟩ := lookahead_runsTo anchorSlot (forward w receiver k)
      startFOk finStoredW stored (finRead guard) reach
      (by
        rw [UInt64.le_iff_toNat_le, startFNat]
        exact (Nat.le_div_iff_mul_le positive).mp (by omega))
    obtain rfl : split = split' := Except.ok.inj (lookF.symm.trans lookF')
    -- The split state is at the start of the finalized epoch.
    have splitSlot := lookaheadState_slot (finSlot ▸ fLe) lookF
    have startFBefore :=
      epochBefore startF (by rw [startFNat, Nat.mul_div_cancel _ positive]; omega)
    obtain ⟨finRun⟩ := run_of_held (forward u caller n) heldBefore finStored
    obtain ⟨fromFin⟩ := (RunsTo.ofReach (checks := .bls) (reach_of_lookahead lookF)).2
      (splitSlot ▸ startFBefore)
    obtain ⟨toMiddle⟩ := toMiddleE.2 middleBefore
    obtain ⟨tailS⟩ := toCounted.2 countedBefore
    exact ⟨⟨finRun⟩, split, ⟨history.append finRun⟩, ⟨fromFin⟩, ⟨toMiddle⟩, ⟨tailS⟩,
      UInt64.le_of_eq (epochAt startFOk splitSlot).symm⟩
  · -- Before finality passes the anchor: the split is the anchor state itself.
    obtain rfl := finAnchor (UInt64.not_lt.mp guard)
    obtain ⟨ancToMiddle⟩ := (RunsTo.ofReach (checks := .bls) ancReach).2 middleBefore
    obtain ⟨rootRun⟩ := run_of_held (forward w receiver k) heldBeforeW stored
    obtain ⟨rootToCounted⟩ := (RunsTo.ofReach (checks := .bls) reach).2 countedBefore
    exact ⟨⟨.nil⟩, fin, ⟨history⟩, ⟨.nil⟩, ⟨ancRun.append ancToMiddle⟩,
      ⟨rootRun.append rootToCounted⟩, UInt64.not_lt.mp guard⟩

/-- The quorum of each call of an honest store drifts by at most its reserve, at every receiver. -/
theorem Execution.quorumDriftWithin
    -- The bound needs BLS checks, because the spec pulls the head state up with them.
    {e : Execution (honestForkChoice config .bls sources anchorState anchorBlock assignment
      genesisTimeMs) J}
    {anchor : Store preset fork} {g : ForkedBeaconState preset} {horizon : Epoch} {limit : ℕ}
    -- The anchor store comes from a successful read of the fork-choice store of the anchor.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Every honest participant starts at the anchor store.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- Slots last a positive time.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The state `g` is a genesis built from deposits.
    (genesis : Genesis config .bls g)
    -- The anchor state is reached from genesis by a run with BLS checks.
    (history : Run config .bls g ⟨fork, anchorState⟩)
    -- From Gloas, an assumption on the anchor and the horizon; before Gloas it says nothing.
    (room : .glamsterdam ≤ fork →
      -- Up to the horizon, the anchor's registry has room for each epoch's pending deposits.
      AnchorRegistryRoom preset anchorState horizon)
    -- The least inclusion delay is positive, as on mainnet and minimal.
    (delay : preset.InclusionDelayPositive)
    -- An assumption on the run: the stores stay before the next fork through the horizon.
    (forkWindow : ∀ next ∈ config.nextConsensusFork fork,
      -- This keeps every run inside one fork, and says nothing about a run that crosses a fork.
      horizon.toNat < next.2.toNat)
    -- An assumption on the run: by the time bound, honest store epochs stay within the horizon.
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    -- The seed lookahead is at least one epoch, so next-epoch activity is fixed in the current one.
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The increment must be positive and at most the upward band, as on mainnet.
    (bands : preset.IncrementWithinUpwardBand)
    -- The withdrawal delay is at least one epoch.
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The activation balance is at most the largest effective balance before Electra.
    (activation : ActivationWithinMaxEffective preset) :
    -- For each call, the bound holds or two honest stores collide on a root by the time bound.
    QuorumDriftWithin (e := e) horizon limit := by
  intro u caller n head pulled anc target callTime pulledOk targetOk held w receiver k root
    rootState state receiveTime stored read reach later near inside voters total pulledTotal
    voting totalOk pulledTotalOk
  rcases e.blocksAgree_or_collision limit with agree | collision
  swap
  · exact .inr collision
  left
  obtain ⟨pulledEpoch, boundary, middle, boundaryEpoch, middleEpoch, banded, ⟨toBoundary⟩,
    queue, edge, tail, single, counted, ⟨toState⟩, ⟨toMiddle⟩⟩ :=
    runs_of_call anchored start anchorSlot slots positive genesis history
      forkWindow bounded agree bands caps activation caller callTime pulledOk targetOk held
      receiver receiveTime stored read reach later inside
  -- The counting state ends a run from the anchor within the horizon, so its registry fits.
  have within := Run.registryWithinLimit_of_room (toMiddle.append toState) inside room
  rw [← pulledEpoch] at counted later near
  exact quorumDrift_le_quorumReserve genesis toBoundary edge tail toState within delay.delay bands
    withdrawDelay caps maxLookahead banded single counted queue
    (middleEpoch.trans boundaryEpoch.symm) (pulledEpoch.trans boundaryEpoch.symm) later near
    voting totalOk pulledTotalOk

/-! ## The run from a call's source to a near receiver's justified state -/

/-- A block at or above a call's parent reads the call's source block, or honest stores collide. -/
theorem Execution.getCheckpointBlock_of_aboveParent {anchor : Store preset fork}
    -- The anchor store comes from a successful read of the fork-choice store of the anchor.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Every honest participant starts at the anchor store.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    {last : ℕ}
    -- The caller `u` is honest.
    {u w : ValidatorIndex} (caller : u ∈ J)
    -- The receiver `w` is honest.
    (receiver : w ∈ J) {n k : ℕ}
    -- The call's time is at most `last`.
    (callTime : (e.world n).time ≤ last)
    -- The receiver's time is at most `last`.
    (receiveTime : (e.world k).time ≤ last)
    {checkpoint : Checkpoint} {parentRoot top : Root} {parent : BeaconBlock preset fork}
    -- The call's source is a checkpoint on the parent's chain in the caller's store.
    (onChain : SourceOnParentChain ((e.world n).state u) checkpoint parentRoot parent)
    -- The receiver holds the parent.
    (receiverParent : ((e.world k).state w).blocks[parentRoot]? = some parent)
    -- In the receiver's store, the block is the parent or descends from it, or is the source's.
    (placed : ((e.world k).state w).isAncestor ⟨top, .pending⟩ ⟨parentRoot, .pending⟩ =
      .ok true ∨ top = checkpoint.root) :
    -- In the receiver's store, the block's chain reads the source's block at the source's epoch.
    ((e.world k).state w).getCheckpointBlock top checkpoint.epoch = .ok checkpoint.root ∨
      -- Or two honest stores collide on one root by `last`.
      HonestCollision (e := e) last := by
  rcases e.blocksAgree_or_collision last with agree | collision
  swap
  · exact .inr collision
  left
  have same := agree u caller w receiver n k callTime receiveTime
  have reached (a : ValidatorIndex) (honest : a ∈ J) (i : ℕ) :=
    e.reachable (fun a ha => (start a ha) ▸ Store.Reachable.anchor anchored) i a honest
  obtain ⟨parentLow, -, callerRead⟩ := onChain
  -- The caller's checkpoint block, at or before the first slot of the source's epoch.
  obtain ⟨boundary, checkpointBlock, boundaryOk, checkpointFound, checkpointLe, -⟩ :=
    Store.isAncestor_of_getCheckpointBlock callerRead
  -- The receiver's parent reads the source's block as the caller's does.
  have aboveAnchor : anchorBlock.slot ≤ boundary :=
    UInt64.le_trans ((reached u caller n).anchorSlot_le (UInt64.le_of_eq anchorSlot)
      checkpointFound) checkpointLe
  have receiverRead := Store.getCheckpointBlock_of_same_blocks (reached w receiver k) same
    boundaryOk aboveAnchor ⟨parent, receiverParent⟩ callerRead
  rcases placed with above | rfl
  · -- A block above the parent walks through the parent's node at the source's boundary.
    exact Store.getCheckpointBlock_of_isAncestor receiverParent above boundaryOk
      (computeStartSlotAtEpoch_le_of_epoch_le boundaryOk parentLow) receiverRead
  · -- The source's block is the last block of its own chain by the boundary.
    obtain ⟨-, -, -, self⟩ := Store.getCheckpointBlock_self positive receiverRead
    exact self

/-- A call's current target reads its source block in a receiver, or honest stores collide. -/
theorem Execution.getCheckpointBlock_of_currentTarget {anchor : Store preset fork}
    -- The anchor store comes from a successful read of the fork-choice store of the anchor.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Every honest participant starts at the anchor store.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    {last : ℕ}
    -- The caller `u` is honest.
    {u w : ValidatorIndex} (caller : u ∈ J)
    -- The receiver `w` is honest.
    (receiver : w ∈ J) {n k : ℕ}
    -- The call's time is at most `last`.
    (callTime : (e.world n).time ≤ last)
    -- The receiver's time is at most `last`.
    (receiveTime : (e.world k).time ≤ last)
    {checkpoint : Checkpoint} {parentRoot head : Root} {parent : BeaconBlock preset fork}
    -- The call's source is a checkpoint on the parent's chain in the caller's store.
    (onChain : SourceOnParentChain ((e.world n).state u) checkpoint parentRoot parent)
    -- The caller holds the parent.
    (callerParent : ((e.world n).state u).blocks[parentRoot]? = some parent)
    -- The call's head descends from the parent, whose chain reads the source's block.
    (descends : ((e.world n).state u).isAncestor ⟨head, .pending⟩ ⟨parentRoot, .pending⟩ =
      .ok true)
    {target : Checkpoint}
    -- The call's current target is the head's block at the current epoch.
    (targetOk : ((e.world n).state u).getCurrentTarget config head = .ok target)
    -- The current target's epoch is at or after the source's epoch.
    (ordered : checkpoint.epoch ≤ target.epoch)
    {block : BeaconBlock preset fork}
    -- The receiver holds the target's block.
    (held : ((e.world k).state w).blocks[target.root]? = some block) :
    -- In the receiver's store, the target's chain reads the source's block at the source's epoch.
    ((e.world k).state w).getCheckpointBlock target.root checkpoint.epoch = .ok checkpoint.root ∨
      -- Or two honest stores collide on one root by `last`.
      HonestCollision (e := e) last := by
  rcases e.blocksAgree_or_collision last with agree | collision
  swap
  · exact .inr collision
  left
  have same := agree u caller w receiver n k callTime receiveTime
  have reached (a : ValidatorIndex) (honest : a ∈ J) (i : ℕ) :=
    e.reachable (fun a ha => (start a ha) ▸ Store.Reachable.anchor anchored) i a honest
  obtain ⟨parentLow, -, callerRead⟩ := onChain
  -- The caller's checkpoint block, at or before the first slot of the source's epoch.
  obtain ⟨boundary, checkpointBlock, boundaryOk, checkpointFound, checkpointLe, -⟩ :=
    Store.isAncestor_of_getCheckpointBlock callerRead
  have aboveAnchor : anchorBlock.slot ≤ boundary :=
    UInt64.le_trans ((reached u caller n).anchorSlot_le (UInt64.le_of_eq anchorSlot)
      checkpointFound) checkpointLe
  -- The head walks through the parent's node at the source's boundary.
  have headRead := Store.getCheckpointBlock_of_isAncestor callerParent descends boundaryOk
    (computeStartSlotAtEpoch_le_of_epoch_le boundaryOk parentLow) callerRead
  -- The target is the head's block at its epoch, which is at or after the source's.
  obtain ⟨epoch, targetRoot, -, targetRead, rfl⟩ := Store.getCurrentTarget_eq_ok_iff.mp targetOk
  have targetCallerRead :
      ((e.world n).state u).getCheckpointBlock targetRoot checkpoint.epoch =
        .ok checkpoint.root := by
    rw [← Store.getCheckpointBlock_trans targetRead ordered]
    exact headRead
  exact Store.getCheckpointBlock_of_same_blocks (reached w receiver k) same boundaryOk aboveAnchor
    ⟨block, held⟩ targetCallerRead

/-- A near receiver's justified state follows a call's source, or two honest stores collide. -/
theorem Execution.justifiedRun_of_sourceOnParentChain {anchor : Store preset fork}
    -- The anchor store comes from a successful read of the fork-choice store of the anchor.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Every honest participant starts at the anchor store.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The anchor state keeps the invariant of the state transition.
    (sound : Invariant anchorState)
    -- Slots last a positive time.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The buffer of block roots covers two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- Through `last`, honest stores hold only blocks with nonzero state roots.
    {last : ℕ} (nonzero : HeldBlockStateRootsNonzero (e := e) last)
    -- The caller `u` is honest.
    {u w : ValidatorIndex} (caller : u ∈ J)
    -- The receiver `w` is honest.
    (receiver : w ∈ J) {n k : ℕ}
    -- The call's time is at most `last`.
    (callTime : (e.world n).time ≤ last)
    -- The receiver's time is at most `last`.
    (receiveTime : (e.world k).time ≤ last)
    {checkpoint : Checkpoint} {source : BeaconState preset fork} {parentRoot : Root}
    {parent : BeaconBlock preset fork}
    -- The caller's state of the source checkpoint is `source`.
    (sourceOk : ((e.world n).state u).checkpointState checkpoint = .ok source)
    -- The call's source is a checkpoint on the parent's chain, recent for the parent.
    (onChain : SourceOnParentChain ((e.world n).state u) checkpoint parentRoot parent)
    {state : BeaconState preset fork} {epoch : Epoch}
    -- The receiver's state of its justified checkpoint is `state`.
    (stateOk : ((e.world k).state w).checkpointState
      ((e.world k).state w).justifiedCheckpoint = .ok state)
    -- An assumption on the receiver's store: its justified block's chain reads the source's block.
    (justifiedRead : ((e.world k).state w).getCheckpointBlock
      -- Without it, an earlier ancestor justified on another branch has no run from the source.
      ((e.world k).state w).justifiedCheckpoint.root checkpoint.epoch = .ok checkpoint.root)
    -- The receiver's justified epoch is at or after the source's epoch.
    (ordered : checkpoint.epoch ≤ ((e.world k).state w).justifiedCheckpoint.epoch)
    -- The receiver's current epoch is `epoch`.
    (epochOk : ((e.world k).state w).getCurrentStoreEpoch config = .ok epoch)
    -- The receiver's epoch is at most two epochs after the parent's.
    (near : epoch.toNat ≤ (computeEpochAtSlot preset parent.slot).toNat + 2)
    -- The justified epoch is before the next fork.
    (forkWindow : ∀ next ∈ config.nextConsensusFork fork,
      ((e.world k).state w).justifiedCheckpoint.epoch.toNat < next.2.toNat) :
    -- The source state is in the source's epoch.
    (getCurrentEpoch source = checkpoint.epoch ∧
      -- The justified state is in the receiver's justified epoch.
      getCurrentEpoch state = ((e.world k).state w).justifiedCheckpoint.epoch ∧
      -- The justified state is at most four epochs after the source state.
      (getCurrentEpoch state).toNat ≤ (getCurrentEpoch source).toNat + 4 ∧
      -- A run leads from the source state to the justified state.
      Nonempty (Run config checks ⟨fork, source⟩ ⟨fork, state⟩)) ∨
    -- Or two honest stores collide on one root by `last`.
    HonestCollision (e := e) last := by
  rcases e.blocksAgree_or_collision last with agree | collision
  swap
  · exact .inr collision
  left
  have same := agree u caller w receiver n k callTime receiveTime
  have reached (a : ValidatorIndex) (honest : a ∈ J) (i : ℕ) :=
    e.reachable (fun a ha => (start a ha) ▸ Store.Reachable.anchor anchored) i a honest
  have forward := e.forwardReachableWith
    (fun a ha => (start a ha) ▸ Store.ForwardReachableWith.anchor anchored) k w receiver
  obtain ⟨-, parentHigh, callerRead⟩ := onChain
  -- The caller's checkpoint block, at or before the first slot of the source's epoch.
  obtain ⟨boundary, checkpointBlock, boundaryOk, checkpointFound, checkpointLe, -⟩ :=
    Store.isAncestor_of_getCheckpointBlock callerRead
  have aboveAnchor : anchorBlock.slot ≤ boundary :=
    UInt64.le_trans ((reached u caller n).anchorSlot_le (UInt64.le_of_eq anchorSlot)
      checkpointFound) checkpointLe
  -- The receiver's states of the source's checkpoint block and of its justified block.
  obtain ⟨-, receiverCheckpoint, -, receiverCheckpointFound, -, -⟩ :=
    Store.isAncestor_of_getCheckpointBlock justifiedRead
  obtain ⟨base, baseFound, -, -⟩ :=
    (reached w receiver k).blockStatesFromParents receiverCheckpointFound
  obtain ⟨justifiedBase, late, justifiedBaseFound, lateOk, stateComputed⟩ :=
    e.checkpointStates_fixedChecks anchored start receiver (Store.checkpointState_ok_iff.mp stateOk)
  have boundaryNat := (computeStartSlotAtEpoch_ok_iff.mp boundaryOk).2
  have lateNat := (computeStartSlotAtEpoch_ok_iff.mp lateOk).2
  have orderedNat := UInt64.le_iff_toNat_le.mp ordered
  have boundaryLeLate : boundary ≤ late := by
    rw [UInt64.le_iff_toNat_le, boundaryNat, lateNat]
    exact Nat.mul_le_mul_right _ orderedNat
  -- The justified block is at or before the first slot of the justified epoch.
  obtain ⟨justifiedBlock, justifiedFound, justifiedLe⟩ :
      ∃ block, ((e.world k).state w).blocks[((e.world k).state w).justifiedCheckpoint.root]? =
        some block ∧ block.slot ≤ late := by
    have notZero := anchorState_hash_nonzero anchored start nonzero receiver receiveTime
    have fromRead {root : Root}
        (read : ((e.world k).state w).getCheckpointBlock root
          ((e.world k).state w).justifiedCheckpoint.epoch =
            .ok ((e.world k).state w).justifiedCheckpoint.root) :
        ∃ block, ((e.world k).state w).blocks[((e.world k).state w).justifiedCheckpoint.root]? =
          some block ∧ block.slot ≤ late := by
      obtain ⟨late', block, lateOk', found, le, -⟩ := Store.isAncestor_of_getCheckpointBlock read
      rw [lateOk, Except.ok.injEq] at lateOk'
      exact ⟨block, found, lateOk' ▸ le⟩
    rcases (reached w receiver k).checkpoints_known sound (UInt64.le_of_eq anchorSlot) positive
        window (checkpoint := ((e.world k).state w).justifiedCheckpoint) (by simp) with
      ⟨-, hashed, -⟩ | ⟨later, -⟩ | zero
    · -- The anchor block is at or before the source's boundary, so before the justified one.
      obtain ⟨anchorRoot, anchorHashed, held⟩ := (reached w receiver k).anchor_known
      rw [Except.ok.inj (hashed.symm.trans anchorHashed)]
      exact ⟨anchorBlock, held, UInt64.le_trans aboveAnchor boundaryLeLate⟩
    · rcases (reached w receiver k).justified_origins _ (.inl rfl) with
        ⟨_, _, same⟩ | ⟨root, held, stored, same⟩ | ⟨root, held, pulled, stored, run, same⟩
      · rw [same] at later
        exact (UInt64.lt_irrefl _ later).elim
      · exact fromRead (((reached w receiver k).getCheckpointBlock_of_blockState sound
          (UInt64.le_of_eq anchorSlot) positive window stored (.inl (by simp [same]))
          later).resolve_right notZero).1
      · exact fromRead (((reached w receiver k).getCheckpointBlock_of_blockState sound
          (UInt64.le_of_eq anchorSlot) positive window stored
          (.inr ⟨pulled, run, by simp [same]⟩) later).resolve_right notZero).1
    · exact (notZero zero).elim
  have justifiedBaseSlot := (reached w receiver k).blockState_slot_eq anchorSlot justifiedFound
    justifiedBaseFound
  have stateSlot := lookaheadState_slot (justifiedBaseSlot ▸ justifiedLe) stateComputed
  have boundaryLate : boundary ≤ state.slot := stateSlot ▸ boundaryLeLate
  -- The lookahead of the source's block runs on to the justified state.
  obtain ⟨middle, middleOk, runs⟩ := lookahead_runsTo anchorSlot forward boundaryOk baseFound
    justifiedBaseFound justifiedRead (reach_of_lookahead stateComputed) boundaryLate
  -- In the caller's store, the source is the same lookahead with the same checks.
  obtain ⟨callerBase, callerSlot, callerBaseFound, callerSlotOk, sourceComputed⟩ :=
    e.checkpointStates_fixedChecks anchored start caller (Store.checkpointState_ok_iff.mp sourceOk)
  rw [boundaryOk, Except.ok.injEq] at callerSlotOk
  subst callerSlot
  have sameBase : callerBase = base :=
    e.blockStates_eq anchored (start u caller) (start w receiver) same callerBaseFound baseFound
  subst sameBase
  have sameSource : middle = source := Except.ok.inj (middleOk.symm.trans sourceComputed)
  subst sameSource
  -- The source is at the first slot of its epoch, and so is the justified state.
  have baseSlot := (reached u caller n).blockState_slot_eq anchorSlot checkpointFound
    callerBaseFound
  have sourceSlot := lookaheadState_slot (baseSlot ▸ checkpointLe) sourceComputed
  have epochOf {s : BeaconState preset fork} {atEpoch : Epoch} {startSlot : Slot}
      (startOk : computeStartSlotAtEpoch preset atEpoch = .ok startSlot)
      (atSlot : s.slot = startSlot) :
      getCurrentEpoch s = atEpoch := by
    rw [getCurrentEpoch, atSlot]
    exact computeEpochAtSlot_computeStartSlotAtEpoch (UInt64.lt_iff_toNat_lt.mpr positive) startOk
  have sourceEpoch := epochOf boundaryOk sourceSlot
  have stateEpoch := epochOf lateOk stateSlot
  -- The justified epoch is at most the receiver's, which is at most four after the source's.
  have justifiedLeCurrent := UInt64.le_iff_toNat_le.mp
    (forward.forwardReachable.justified_epoch_le_current sound slots
      (UInt64.le_of_eq anchorSlot) epochOk).1
  refine ⟨sourceEpoch, stateEpoch, by rw [sourceEpoch, stateEpoch]; omega, runs.2 ?_⟩
  -- The justified state's slot starts an epoch before the next fork.
  intro next member
  rw [stateSlot, lateNat]
  exact Nat.mul_lt_mul_of_pos_right (forkWindow next member) positive

end EthLib.Consensus.Models.Network
