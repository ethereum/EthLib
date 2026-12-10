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
    (genesis : Genesis config checks g) (bands : preset.IncrementWithinUpwardBand)
    (caps : CapOrder preset) (activation : ActivationWithinMaxEffective preset) :
    ∀ {x : ForkedBeaconState preset}, Run config checks g x →
      -- The boundary state is genesis, or is after the epoch transition of the epoch's first slot.
      --
      -- It is then also after the upgrades of that slot.
      ∃ boundary : BeaconState preset x.fork,
        -- A last state at the first slot of an epoch has the boundary state at its own slot.
        (x.state.slot % preset.SLOTS_PER_EPOCH = 0 → boundary.slot = x.state.slot) ∧
        -- The bands of hysteresis hold at the boundary state.
        getCurrentEpoch boundary = getCurrentEpoch x.state ∧ Hysteresis boundary ∧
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
    (genesis : Genesis config checks g) (bands : preset.IncrementWithinUpwardBand)
    (caps : CapOrder preset) (activation : ActivationWithinMaxEffective preset) :
    ∀ {x : ForkedBeaconState preset}, Run config checks g x →
      x.state.slot % preset.SLOTS_PER_EPOCH = 0 →
      -- The boundary state is at the same slot.
      --
      -- It is after the epoch transition and the upgrades of the slot.
      ∃ boundary : BeaconState preset x.fork, boundary.slot = x.state.slot ∧
        -- The bands of hysteresis hold at the boundary state.
        Hysteresis boundary ∧ Nonempty (Run config checks g ⟨x.fork, boundary⟩) ∧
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
    ((∀ next ∈ config.nextFork fork,
      second.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat) →
      Nonempty (Run config checks ⟨fork, first⟩ ⟨fork, second⟩))

private theorem RunsTo.refl (state : BeaconState preset fork) : RunsTo config checks state state :=
  ⟨UInt64.le_refl _, fun _ => ⟨.nil⟩⟩

private theorem RunsTo.trans {first second third : BeaconState preset fork}
    (one : RunsTo config checks first second) (two : RunsTo config checks second third) :
    RunsTo config checks first third := by
  refine ⟨UInt64.le_trans one.1 two.1, fun before => ?_⟩
  have middle : (∀ next ∈ config.nextFork fork,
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

variable {store : Store preset}

/-- A slot of an epoch within the horizon is before the next fork. -/
private theorem beforeFork_of_epoch {horizon : Epoch}
    (window : ∀ next ∈ config.nextFork fork, horizon.toNat < next.2.toNat)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) {slot : Slot}
    (inside : slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ horizon.toNat) :
    (∀ next ∈ config.nextFork fork,
      slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat) := fun next member =>
  (Nat.div_lt_iff_lt_mul positive).mp (Nat.lt_of_le_of_lt inside (window next member))

/-- A store whose epoch is within the horizon holds states before the next fork.

Its current slot is at or after each held state, and in an epoch within the horizon. -/
private theorem held_beforeFork {horizon : Epoch}
    (window : ∀ next ∈ config.nextFork fork, horizon.toNat < next.2.toNat)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) (slots : 0 < config.SLOT_DURATION_MS)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (forward : Store.ForwardReachable config anchorState anchorBlock store)
    (bounded : ∀ epoch, store.getCurrentStoreEpoch config = .ok epoch → epoch ≤ horizon) :
    (∀ epoch, store.getCurrentStoreEpoch config = .ok epoch →
      ∀ slot : Slot, slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ epoch.toNat →
        (∀ next ∈ config.nextFork fork,
      slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)) ∧
    ∀ (root : Root) (state : BeaconState preset fork),
      store.blockStates[root]? = some ⟨fork, state⟩ →
        (∀ next ∈ config.nextFork fork,
      state.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat) := by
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

/-- Honest stores whose epochs stay within a horizon before the next fork hold states before it.

It discharges the premise that every held honest state is before the next fork. -/
theorem Execution.heldStatesBeforeUpgrade_of_bounded {anchor : Store preset}
    {horizon : Epoch} {limit : ℕ}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (start : ∀ w ∈ J, e.start w = anchor) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (slots : 0 < config.SLOT_DURATION_MS) (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (forkWindow : ∀ next ∈ config.nextFork fork, horizon.toNat < next.2.toNat)
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit) :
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
private theorem run_of_held (forward : Store.ForwardReachableWith config checks anchorState
      anchorBlock store)
    (before : ∀ (root : Root) (state : BeaconState preset fork),
      store.blockStates[root]? = some ⟨fork, state⟩ → (∀ next ∈ config.nextFork fork,
        state.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat))
    {root : Root} {state : BeaconState preset fork}
    (stored : store.blockStates[root]? = some ⟨fork, state⟩) :
    Nonempty (Run config checks ⟨fork, anchorState⟩ ⟨fork, state⟩) :=
  forward.reachable.nonempty_run_of_blockState forward.blockStatesFromParents
    (fun next member root state stored => before root state stored next member) stored

/-- A checkpoint read whose block is at or before the start of the epoch names that block. -/
private theorem eq_of_getCheckpointBlock {root checkpoint : Root} {epoch : Epoch} {start : Slot}
    {block : ForkedBeaconBlock preset}
    (read : store.getCheckpointBlock fork root epoch = .ok checkpoint)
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

/-- A held state whose chain reads a checkpoint runs on from the checkpoint's state at its start.

The state may also have more slots processed, up to the start or later.

The checkpoint's state at the start of its epoch is the lookahead of the checkpoint block's state.

The lookahead exists: a block of the chain is at the start or later, or the slots reach it. -/
private theorem lookahead_runsTo (anchorSlot : anchorBlock.slot = anchorState.slot)
    (forward : Store.ForwardReachableWith config checks anchorState anchorBlock store)
    {checkpoint : Checkpoint} {start : Slot} {base : BeaconState preset fork}
    (startOk : computeStartSlotAtEpoch preset checkpoint.epoch = .ok start)
    (baseFound : store.blockStates[checkpoint.root]? = some ⟨fork, base⟩)
    {root : Root} {rootState state : BeaconState preset fork}
    (stored : store.blockStates[root]? = some ⟨fork, rootState⟩)
    (read : store.getCheckpointBlock fork root checkpoint.epoch = .ok checkpoint.root)
    (reach : state = rootState ∨ ∃ slot, processSlots config checks rootState slot = .ok state)
    (later : start ≤ state.slot) :
    ∃ middle, lookaheadState config checks base start = .ok middle ∧
      RunsTo config checks middle state := by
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
    obtain rfl : base = rootState := by simpa using baseFound.symm.trans stored
    have baseBelow : base.slot < start :=
      (forward.reachable.blockState_slot_eq anchorSlot rootFound stored) ▸ before
    rcases reach with rfl | ⟨slot, processed⟩
    · exact absurd (UInt64.lt_of_lt_of_le baseBelow later) (UInt64.lt_irrefl _)
    · have reached := (processSlots_slot processed).2
      rcases UInt64.lt_or_eq_of_le (reached ▸ later) with lower | same
      · obtain ⟨middle, firstOk, restOk⟩ := processSlots_split baseBelow lower processed
        exact ⟨middle, by simp [lookaheadState, baseBelow, firstOk, Except.mapError],
          RunsTo.ofProcessSlots restOk⟩
      · subst same
        exact ⟨state, by simp [lookaheadState, baseBelow, processed, Except.mapError],
          RunsTo.refl _⟩

/-- The lookahead of a held state to the start of an epoch follows a boundary state there. -/
private theorem boundary_of_lookahead {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g ⟨fork, anchorState⟩)
    (bands : preset.IncrementWithinUpwardBand)
    (caps : CapOrder preset) (activation : ActivationWithinMaxEffective preset)
    {start : Slot} {base middle : BeaconState preset fork}
    (atStart : start % preset.SLOTS_PER_EPOCH = 0)
    (startBefore : (∀ next ∈ config.nextFork fork,
      start.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat))
    -- The held state is at the start or before it, and a run from the anchor reaches it.
    (baseRun : Run config checks ⟨fork, anchorState⟩ ⟨fork, base⟩) (baseLe : base.slot ≤ start)
    (lookOk : lookaheadState config checks base start = .ok middle) :
    middle.slot = start ∧ ∃ boundary : BeaconState preset fork,
      -- The boundary state is at the start, within the bands of hysteresis, and genesis reaches it.
      boundary.slot = start ∧ Hysteresis boundary ∧
      Nonempty (Run config checks g ⟨fork, boundary⟩) ∧
      -- At most one block, the held state's own when it is at the start, lies between the two.
      ∃ edge : Run config checks ⟨fork, boundary⟩ ⟨fork, middle⟩, edge.blockCount ≤ 1 ∧
        -- The lookahead state holds the queue of partial withdrawals of the held state.
        ∀ electra : .pectra ≤ fork,
          middle.pendingPartialWithdrawals electra = base.pendingPartialWithdrawals electra := by
  rcases UInt64.lt_or_eq_of_le baseLe with below | same
  · -- Slots reach the start, and the last of them runs the epoch transition.
    have processed : processSlots config checks base start = .ok middle := by
      simp only [lookaheadState, below, ↓reduceIte] at lookOk
      exact mapError_ok_iff.mp lookOk
    have atSlot := (processSlots_slot processed).2
    obtain ⟨slotRun⟩ := run_of_processSlots processed startBefore
    exact ⟨atSlot, middle, atSlot, hysteresis_of_processSlots bands processed atStart,
      ⟨(history.append baseRun).append slotRun⟩, .nil, Nat.zero_le _,
      fun electra => processSlots_pendingPartialWithdrawals (Nat.le_trans (by decide) electra)
        processed electra⟩
  · -- The held state is at the start, after its own block; the boundary state is before it.
    obtain rfl : base = middle := by
      simpa [lookaheadState, same, UInt64.lt_irrefl, pure, Except.pure] using lookOk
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
  unfold lookaheadState at lookOk
  split at lookOk
  · exact .inr ⟨start, mapError_ok_iff.mp lookOk⟩
  · simp only [pure, Except.pure, Except.ok.injEq] at lookOk
    exact .inl lookOk.symm

/-- A successful current-target read implies a slot duration above zero. -/
private theorem slotDuration_pos_of_target {store : Store preset} {head : Root}
    {target : Checkpoint} (targetOk : store.getCurrentTarget config fork head = .ok target) :
    0 < config.SLOT_DURATION_MS := by
  obtain ⟨epoch, checkpoint, epochOk, -, -⟩ := Store.getCurrentTarget_eq_ok_iff.mp targetOk
  simp only [Store.getCurrentStoreEpoch, bind_ok_iff] at epochOk
  obtain ⟨now, nowOk, -⟩ := epochOk
  exact Store.slotDuration_pos nowOk

/-- The target's lookahead reaches the pulled-up state before the next fork. -/
private theorem call_lookahead_run
    {e : Execution (honestForkChoice config .bls sources anchorState anchorBlock assignment
      genesisTimeMs) J}
    {limit : ℕ} {anchor : Store preset} {horizon : Epoch}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (start : ∀ w ∈ J, e.start w = anchor) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (window : ∀ next ∈ config.nextFork fork, horizon.toNat < next.2.toNat)
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    {u : ValidatorIndex} (caller : u ∈ J) {n : ℕ} (callTime : (e.world n).time ≤ limit)
    {head : Root} {pulled anc : BeaconState preset fork} {target : Checkpoint}
    (pulledOk : ((e.world n).state u).getPulledUpHeadState config head = .ok ⟨fork, pulled⟩)
    (targetOk : ((e.world n).state u).getCurrentTarget config fork head = .ok target)
    (held : ((e.world n).state u).blockStates[target.root]? = some ⟨fork, anc⟩) :
    getCurrentEpoch pulled = target.epoch ∧
      (∀ slot : Slot, slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ target.epoch.toNat →
        (∀ next ∈ config.nextFork fork,
          slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)) ∧
      ∃ start : Slot, computeStartSlotAtEpoch preset target.epoch = .ok start ∧ anc.slot ≤ start ∧
      ∃ middle, lookaheadState config .bls anc start = .ok middle ∧
        Nonempty (Run config .bls ⟨fork, anchorState⟩ ⟨fork, anc⟩) ∧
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
  obtain ⟨⟨headFork, headState⟩, headOk, current, currentOk, pulledOk⟩ := pulledOk
  have headStored := Store.forkedBlockState_ok_iff.mp headOk
  have sameFork : headFork = fork := forward.reachable.fork_of_blockState headStored
  subst headFork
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
      have processed := processSlotsAcross_same (mapError_ok_iff.mp processed)
      have atSlot := (processSlots_slot processed).2
      exact ⟨.inr ⟨boundary, processed⟩, UInt64.le_of_eq atSlot.symm⟩
    · rename_i notOlder
      simp only [pure, Except.pure, Except.ok.injEq, ForkedBeaconState.mk.injEq, heq_eq_eq,
        true_and] at pulledOk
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
      current.toNat → (∀ next ∈ config.nextFork fork,
      slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat) :=
    epochBefore current epochOk
  obtain ⟨tail⟩ := toPulled.2
    (epochBoundaryOk pulled.slot (by rw [← getCurrentEpoch_toNat, pulledEpoch]))
  exact ⟨pulledEpoch, epochBoundaryOk, boundary, boundaryOk, ancLe, middle, lookOk,
    run_of_held forward heldBefore held, ⟨tail⟩⟩

/-- A boundary state within the hysteresis bands reaches the pulled-up head state. -/
private theorem call_runs
    {e : Execution (honestForkChoice config .bls sources anchorState anchorBlock assignment
      genesisTimeMs) J}
    {limit : ℕ} {anchor : Store preset} {horizon : Epoch}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (start : ∀ w ∈ J, e.start w = anchor) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    {g : ForkedBeaconState preset} (genesis : Genesis config .bls g)
    (history : Run config .bls g ⟨fork, anchorState⟩)
    (window : ∀ next ∈ config.nextFork fork, horizon.toNat < next.2.toNat)
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    (bands : preset.IncrementWithinUpwardBand)
    (caps : CapOrder preset) (activation : ActivationWithinMaxEffective preset)
    {u : ValidatorIndex} (caller : u ∈ J) {n : ℕ} (callTime : (e.world n).time ≤ limit)
    {head : Root} {pulled anc : BeaconState preset fork} {target : Checkpoint}
    (pulledOk : ((e.world n).state u).getPulledUpHeadState config head = .ok ⟨fork, pulled⟩)
    (targetOk : ((e.world n).state u).getCurrentTarget config fork head = .ok target)
    (held : ((e.world n).state u).blockStates[target.root]? = some ⟨fork, anc⟩) :
    getCurrentEpoch pulled = target.epoch ∧
      (∀ slot : Slot, slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ target.epoch.toNat →
        (∀ next ∈ config.nextFork fork,
          slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)) ∧
      ∃ start : Slot, computeStartSlotAtEpoch preset target.epoch = .ok start ∧ anc.slot ≤ start ∧
      ∃ boundary middle : BeaconState preset fork,
        lookaheadState config .bls anc start = .ok middle ∧ middle.slot = start ∧
        boundary.slot = start ∧ Hysteresis boundary ∧
        Nonempty (Run config .bls g ⟨fork, boundary⟩) ∧
        (∀ electra : .pectra ≤ fork,
          middle.pendingPartialWithdrawals electra = anc.pendingPartialWithdrawals electra) ∧
        ∃ (edge : Run config .bls ⟨fork, boundary⟩ ⟨fork, middle⟩)
          (tail : Run config .bls ⟨fork, middle⟩ ⟨fork, pulled⟩),
          edge.blockCount ≤ 1 ∧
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
    {limit : ℕ} {anchor : Store preset} {horizon : Epoch}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (start : ∀ w ∈ J, e.start w = anchor) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (slots : 0 < config.SLOT_DURATION_MS) (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    {g : ForkedBeaconState preset} (genesis : Genesis config .bls g)
    (history : Run config .bls g ⟨fork, anchorState⟩)
    (window : ∀ next ∈ config.nextFork fork, horizon.toNat < next.2.toNat)
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    (agree : ∀ a ∈ J, ∀ b ∈ J, ∀ i j, (e.world i).time ≤ limit → (e.world j).time ≤ limit →
      ∀ (r : Root) (left right : ForkedBeaconBlock preset),
      ((e.world i).state a).blocks[r]? = some left →
      ((e.world j).state b).blocks[r]? = some right → left = right)
    (bands : preset.IncrementWithinUpwardBand)
    (caps : CapOrder preset) (activation : ActivationWithinMaxEffective preset)
    {u : ValidatorIndex} (caller : u ∈ J) {n : ℕ} (callTime : (e.world n).time ≤ limit)
    {head : Root} {pulled anc : BeaconState preset fork} {target : Checkpoint}
    -- The call is the pulled-up head state and the current target of an honest store.
    (pulledOk : ((e.world n).state u).getPulledUpHeadState config head = .ok ⟨fork, pulled⟩)
    (targetOk : ((e.world n).state u).getCurrentTarget config fork head = .ok target)
    (held : ((e.world n).state u).blockStates[target.root]? = some ⟨fork, anc⟩)
    {w : ValidatorIndex} (receiver : w ∈ J) {k : ℕ} (receiveTime : (e.world k).time ≤ limit)
    -- The receiver state is on the chain of a block of another honest store.
    {root : Root} {rootState state : BeaconState preset fork}
    (stored : ((e.world k).state w).blockStates[root]? = some ⟨fork, rootState⟩)
    -- The checkpoint block of that chain for the target's epoch is the target.
    (read : ((e.world k).state w).getCheckpointBlock fork root target.epoch = .ok target.root)
    (reach : state = rootState ∨ ∃ slot, processSlots config .bls rootState slot = .ok state)
    (later : target.epoch ≤ getCurrentEpoch state) (inside : getCurrentEpoch state ≤ horizon) :
    getCurrentEpoch pulled = target.epoch ∧
      -- The boundary state is at the start of the target's epoch, and genesis reaches it.
      ∃ boundary middle : BeaconState preset fork,
        getCurrentEpoch boundary = target.epoch ∧ getCurrentEpoch middle = target.epoch ∧
        -- The boundary state is right after the epoch transition.
        --
        -- So the bands of hysteresis hold there.
        Hysteresis boundary ∧ Nonempty (Run config .bls g ⟨fork, boundary⟩) ∧
        -- A middle state at the same slot holds the queue of partial withdrawals.
        --
        -- That queue is the one of the target block.
        (∀ electra : .pectra ≤ fork,
          middle.pendingPartialWithdrawals electra = anc.pendingPartialWithdrawals electra) ∧
        -- From the middle state, runs reach the pulled-up head state and the receiver state.
        ∃ (edge : Run config .bls ⟨fork, boundary⟩ ⟨fork, middle⟩)
          (tail : Run config .bls ⟨fork, middle⟩ ⟨fork, pulled⟩),
          -- At most one block lies between the boundary state and the middle state.
          --
          -- It is the target block itself, when that block is at the start of the epoch.
          edge.blockCount ≤ 1 ∧
          -- After the boundary state, at most one block per slot leads to the pulled-up head state.
          edge.blockCount + tail.blockCount ≤
            pulled.slot.toNat - target.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat + 1 ∧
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
  obtain ⟨_, atFork⟩ := forward.reachable.block_of_fork aFoundW
  obtain ⟨ancW, heldW, -⟩ := forward.reachable.blockStatesFromParents (atFork ▸ aFoundW)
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
  have middleBefore : (∀ next ∈ config.nextFork fork,
      middle.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat) :=
    epochBefore _ (by rw [middleSlot, startNat, Nat.mul_div_cancel _ positive])
  obtain ⟨ancToMiddle⟩ :=
    (RunsTo.ofReach (checks := .bls) (reach_of_lookahead lookOk)).2 middleBefore
  exact ⟨pulledEpoch, boundary, middle, epochAt boundarySlot, epochAt middleSlot, banded, first,
    queue, edge, tail, single, counted, ⟨toStateRun⟩, ⟨ancRun.append ancToMiddle⟩⟩

/-! ## Runs of the pin's window -/

/-- The runs and epochs of the pin's `Setting`, for one call and one counting state.

It requires no lower bound on the fork.

The finalized block's state `fin` is reached from genesis through the anchor state.

The split state is reached from `fin`.

From the split state, runs reach the pulled-up head state and the counting state.

The split state is at or after the finalized epoch. -/
theorem setting_runs_of_call
    {e : Execution (honestForkChoice config .bls sources anchorState anchorBlock assignment
      genesisTimeMs) J}
    {limit : ℕ} {anchor : Store preset} {horizon : Epoch}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (start : ∀ w ∈ J, e.start w = anchor) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    {g : ForkedBeaconState preset} (genesis : Genesis config .bls g)
    (history : Run config .bls g ⟨fork, anchorState⟩)
    (window : ∀ next ∈ config.nextFork fork, horizon.toNat < next.2.toNat)
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    {u : ValidatorIndex} (caller : u ∈ J) {n : ℕ} (callTime : (e.world n).time ≤ limit)
    {head : Root} {pulled anc fin : BeaconState preset fork} {target : Checkpoint}
    (pulledOk : ((e.world n).state u).getPulledUpHeadState config head = .ok ⟨fork, pulled⟩)
    (targetOk : ((e.world n).state u).getCurrentTarget config fork head = .ok target)
    (held : ((e.world n).state u).blockStates[target.root]? = some ⟨fork, anc⟩)
    (finHeld : getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch →
      ((e.world n).state u).blockStates[anc.finalizedCheckpoint.root]? = some ⟨fork, fin⟩)
    (finAnchor : anc.finalizedCheckpoint.epoch ≤ getCurrentEpoch anchorState → fin = anchorState)
    (ancRead : getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch →
      ((e.world n).state u).getCheckpointBlock fork target.root anc.finalizedCheckpoint.epoch =
        .ok anc.finalizedCheckpoint.root)
    {w : ValidatorIndex} (receiver : w ∈ J) {k : ℕ} (receiveTime : (e.world k).time ≤ limit)
    (agree : ∀ (r : Root) (left right : ForkedBeaconBlock preset),
      ((e.world n).state u).blocks[r]? = some left →
      ((e.world k).state w).blocks[r]? = some right → left = right)
    {root : Root} {rootState counted : BeaconState preset fork}
    (stored : ((e.world k).state w).blockStates[root]? = some ⟨fork, rootState⟩)
    (reach : counted = rootState ∨ ∃ slot, processSlots config .bls rootState slot = .ok counted)
    (finRead : getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch →
      ((e.world k).state w).getCheckpointBlock fork root anc.finalizedCheckpoint.epoch =
        .ok anc.finalizedCheckpoint.root)
    (later : target.epoch ≤ getCurrentEpoch counted) (inside : getCurrentEpoch counted ≤ horizon) :
    getCurrentEpoch pulled = target.epoch ∧
      Nonempty (Run config .bls ⟨fork, anchorState⟩ ⟨fork, fin⟩) ∧
      ∃ split : BeaconState preset fork,
        Nonempty (Run config .bls g ⟨fork, fin⟩) ∧
        Nonempty (Run config .bls ⟨fork, fin⟩ ⟨fork, split⟩) ∧
        Nonempty (Run config .bls ⟨fork, split⟩ ⟨fork, pulled⟩) ∧
        Nonempty (Run config .bls ⟨fork, split⟩ ⟨fork, counted⟩) ∧
        anc.finalizedCheckpoint.epoch ≤ getCurrentEpoch split ∧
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
  have middleBefore : (∀ next ∈ config.nextFork fork,
      middleE.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat) :=
    epochBefore _ (by rw [middleSlot, startENat, Nat.mul_div_cancel _ positive])
  have countedBefore : (∀ next ∈ config.nextFork fork,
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
    obtain ⟨_, atFork⟩ := (forward w receiver k).reachable.block_of_fork fFoundW
    obtain ⟨finW, finStoredW, -⟩ :=
      (forward w receiver k).reachable.blockStatesFromParents (atFork ▸ fFoundW)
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

/-- The quorum of each call of an honest store drifts by at most its reserve, at every receiver.

For each call, the bound holds or two honest stores collide on a root by the time bound. -/
theorem Execution.quorumDriftWithin
    -- The bound needs BLS checks, because the spec pulls the head state up with them.
    {e : Execution (honestForkChoice config .bls sources anchorState anchorBlock assignment
      genesisTimeMs) J}
    {anchor : Store preset} {g : ForkedBeaconState preset} {horizon : Epoch} {limit : ℕ}
    -- The anchor store comes from a successful read of the fork-choice store of the anchor.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Every honest participant starts at the anchor store.
    --
    -- The anchor block is at the anchor state's slot.
    (start : ∀ w ∈ J, e.start w = anchor) (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- Slots last a positive time.
    --
    -- An epoch has at least one slot.
    (slots : 0 < config.SLOT_DURATION_MS) (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The anchor state is reached by a run with BLS checks from a genesis built from deposits.
    (genesis : Genesis config .bls g) (history : Run config .bls g ⟨fork, anchorState⟩)
    -- From Gloas, an assumption on the anchor and the horizon.
    --
    -- Up to the horizon, the anchor's registry has room for an epoch of pending deposits per epoch.
    --
    -- Before Gloas it says nothing.
    (room : .glamsterdam ≤ fork → AnchorRegistryRoom preset anchorState horizon)
    -- The fork is before PQ: the bounds read the pending deposits before PQ.
    (early : fork < .pq)
    -- The least inclusion delay is positive, as on mainnet and minimal.
    (delay : preset.InclusionDelayPositive)
    -- An assumption on the run: the stores stay before the next fork through the horizon.
    --
    -- It keeps every run inside one fork, and says nothing about a run that crosses a fork.
    (forkWindow : ∀ next ∈ config.nextFork fork, horizon.toNat < next.2.toNat)
    -- An assumption on the run: every honest store's current epoch stays within the horizon.
    --
    -- It ties the horizon to the time bound, and says nothing about stores past it.
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    -- The seed lookahead covers at least one epoch.
    --
    -- So activity in the next epoch is fixed in the current.
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The preset keeps the bands of hysteresis.
    (bands : preset.IncrementWithinUpwardBand)
    -- The withdrawal delay is at least one epoch.
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The caps are ordered, and the activation balance is at most the largest before Electra.
    (caps : CapOrder preset) (activation : ActivationWithinMaxEffective preset) :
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
  exact quorumDrift_le_quorumReserve genesis toBoundary edge tail toState within early delay.delay
    bands withdrawDelay caps maxLookahead banded single counted queue
    (middleEpoch.trans boundaryEpoch.symm) (pulledEpoch.trans boundaryEpoch.symm) later near
    voting totalOk pulledTotalOk

/-! ## The run from a call's source to a near receiver's justified state -/

/-- A block at or above a call's parent reads the call's source block, or honest stores collide.

So does the source's block itself, in a receiver that holds the parent. -/
theorem Execution.getCheckpointBlock_of_aboveParent {anchor : Store preset}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (start : ∀ w ∈ J, e.start w = anchor) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    {last : ℕ} {u w : ValidatorIndex} (caller : u ∈ J) (receiver : w ∈ J) {n k : ℕ}
    (callTime : (e.world n).time ≤ last) (receiveTime : (e.world k).time ≤ last)
    -- The call's source is a checkpoint on the parent's chain, and the receiver holds the parent.
    {checkpoint : Checkpoint} {parentRoot top : Root} {parent : ForkedBeaconBlock preset}
    (onChain : SourceOnParentChain ((e.world n).state u) fork checkpoint parentRoot parent)
    (receiverParent : ((e.world k).state w).blocks[parentRoot]? = some parent)
    -- In the receiver's store, the block is the parent or descends from it, or is the source's.
    (placed : ((e.world k).state w).isAncestor fork ⟨top, .pending⟩ ⟨parentRoot, .pending⟩ =
      .ok true ∨ top = checkpoint.root) :
    ((e.world k).state w).getCheckpointBlock fork top checkpoint.epoch = .ok checkpoint.root ∨
      HonestCollision (e := e) last := by
  rcases e.blocksAgree_or_collision last with agree | collision
  swap
  · exact .inr collision
  left
  have same := agree u caller w receiver n k callTime receiveTime
  have reached (a : ValidatorIndex) (honest : a ∈ J) (i : ℕ) :=
    e.reachable (fun a ha => (start a ha) ▸ Store.ReachableAt.anchor anchored) i a honest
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

/-- A call's current target reads the call's source block in a receiver, or honest stores collide.

The call's head descends from the parent, whose chain reads the source's block.

The target is the head's block at an epoch not before the source's, so it reads that block too. -/
theorem Execution.getCheckpointBlock_of_currentTarget {anchor : Store preset}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (start : ∀ w ∈ J, e.start w = anchor) (anchorSlot : anchorBlock.slot = anchorState.slot)
    {last : ℕ} {u w : ValidatorIndex} (caller : u ∈ J) (receiver : w ∈ J) {n k : ℕ}
    (callTime : (e.world n).time ≤ last) (receiveTime : (e.world k).time ≤ last)
    -- The call's source is a checkpoint on the parent's chain, and the caller holds the parent.
    {checkpoint : Checkpoint} {parentRoot head : Root} {parent : ForkedBeaconBlock preset}
    (onChain : SourceOnParentChain ((e.world n).state u) fork checkpoint parentRoot parent)
    (callerParent : ((e.world n).state u).blocks[parentRoot]? = some parent)
    -- The call's head descends from the parent, and its current target is not before the source.
    (descends : ((e.world n).state u).isAncestor fork ⟨head, .pending⟩ ⟨parentRoot, .pending⟩ =
      .ok true)
    {target : Checkpoint}
    (targetOk : ((e.world n).state u).getCurrentTarget config fork head = .ok target)
    (ordered : checkpoint.epoch ≤ target.epoch)
    -- The receiver holds the target's block.
    {block : ForkedBeaconBlock preset}
    (held : ((e.world k).state w).blocks[target.root]? = some block) :
    ((e.world k).state w).getCheckpointBlock fork target.root checkpoint.epoch =
      .ok checkpoint.root ∨
      HonestCollision (e := e) last := by
  rcases e.blocksAgree_or_collision last with agree | collision
  swap
  · exact .inr collision
  left
  have same := agree u caller w receiver n k callTime receiveTime
  have reached (a : ValidatorIndex) (honest : a ∈ J) (i : ℕ) :=
    e.reachable (fun a ha => (start a ha) ▸ Store.ReachableAt.anchor anchored) i a honest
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
      ((e.world n).state u).getCheckpointBlock fork targetRoot checkpoint.epoch =
        .ok checkpoint.root := by
    rw [← Store.getCheckpointBlock_trans targetRead ordered]
    exact headRead
  exact Store.getCheckpointBlock_of_same_blocks (reached w receiver k) same boundaryOk aboveAnchor
    ⟨block, held⟩ targetCallerRead

/-- A near receiver's justified state follows a call's source, or two honest stores collide.

It assumes that the receiver's justified block reads the source's block on its chain. -/
theorem Execution.justifiedRun_of_sourceOnParentChain {anchor : Store preset}
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (start : ∀ w ∈ J, e.start w = anchor) (anchorSlot : anchorBlock.slot = anchorState.slot)
    (sound : Invariant anchorState) (slots : 0 < config.SLOT_DURATION_MS)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    {last : ℕ} (nonzero : HeldBlockStateRootsNonzero (e := e) last)
    {u w : ValidatorIndex} (caller : u ∈ J) (receiver : w ∈ J) {n k : ℕ}
    (callTime : (e.world n).time ≤ last) (receiveTime : (e.world k).time ≤ last)
    -- The call's source is a checkpoint on the parent's chain, recent for the parent.
    {checkpoint : Checkpoint} {source : BeaconState preset fork} {parentRoot : Root}
    {parent : ForkedBeaconBlock preset}
    (sourceOk : ((e.world n).state u).checkpointState checkpoint = .ok ⟨fork, source⟩)
    (onChain : SourceOnParentChain ((e.world n).state u) fork checkpoint parentRoot parent)
    {state : BeaconState preset fork} {epoch : Epoch}
    (stateOk : ((e.world k).state w).checkpointState
      ((e.world k).state w).justifiedCheckpoint = .ok ⟨fork, state⟩)
    -- An assumption on the receiver's store: its justified block's chain reads the source's block.
    --
    -- Without it, the justified block can be an earlier ancestor of the source's block.
    --
    -- Justified on another branch, its state then follows no run from the source.
    (justifiedRead : ((e.world k).state w).getCheckpointBlock fork
      ((e.world k).state w).justifiedCheckpoint.root checkpoint.epoch = .ok checkpoint.root)
    (ordered : checkpoint.epoch ≤ ((e.world k).state w).justifiedCheckpoint.epoch)
    -- The receiver's epoch is at most two epochs after the parent's.
    (epochOk : ((e.world k).state w).getCurrentStoreEpoch config = .ok epoch)
    (near : epoch.toNat ≤ (computeEpochAtSlot preset parent.slot).toNat + 2)
    -- The justified epoch is before the next fork.
    (forkWindow : ∀ next ∈ config.nextFork fork,
      ((e.world k).state w).justifiedCheckpoint.epoch.toNat < next.2.toNat) :
    -- Both states start their epochs, at most four epochs apart, and a run joins them.
    (getCurrentEpoch source = checkpoint.epoch ∧
      getCurrentEpoch state = ((e.world k).state w).justifiedCheckpoint.epoch ∧
      (getCurrentEpoch state).toNat ≤ (getCurrentEpoch source).toNat + 4 ∧
      Nonempty (Run config checks ⟨fork, source⟩ ⟨fork, state⟩)) ∨
    HonestCollision (e := e) last := by
  rcases e.blocksAgree_or_collision last with agree | collision
  swap
  · exact .inr collision
  left
  have same := agree u caller w receiver n k callTime receiveTime
  have reached (a : ValidatorIndex) (honest : a ∈ J) (i : ℕ) :=
    e.reachable (fun a ha => (start a ha) ▸ Store.ReachableAt.anchor anchored) i a honest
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
  obtain ⟨_, atFork⟩ := (reached w receiver k).block_of_fork receiverCheckpointFound
  obtain ⟨base, baseFound, -, -⟩ :=
    (reached w receiver k).blockStatesFromParents (atFork ▸ receiverCheckpointFound)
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
        (read : ((e.world k).state w).getCheckpointBlock fork root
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
      exact ⟨⟨fork, anchorBlock⟩, held, UInt64.le_trans aboveAnchor boundaryLeLate⟩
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
