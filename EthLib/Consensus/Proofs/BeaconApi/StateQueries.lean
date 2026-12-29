module

public import EthLib.Consensus.BeaconApi.Identifiers
public import EthLib.Consensus.BeaconApi.StateQueries
public import EthLib.Consensus.Proofs.ForkChoice.BlockStates
public import EthLib.Consensus.Proofs.ForkChoice.InvalidPayloadRuns
public import EthLib.Consensus.Proofs.Transition.Chain
public import EthLib.Consensus.Proofs.Transition.Genesis
public import EthLib.Consensus.Proofs.Transition.StateTransition
import EthLib.Consensus.Proofs.BeaconApi.Identifiers

/-!
# Proofs: the answers of the Beacon API that read one field of a state

In a store that the handlers reach, each state that it keeps has the state root of its block.

So the root that the API reports for a state named by its root is that same root.

The genesis state from deposits has its three finality checkpoints at epoch 0 with the zero root.

From epoch 2, justification copies checkpoints or justifies an epoch after 0; other steps keep them.

So along a chain from that state, each checkpoint at epoch 0 keeps the zero root.

So does each state that a store keeps, when such a chain reaches its anchor state.

Such a state before finalization then reports epoch 0 and the zero root.

A justified checkpoint at epoch 0 is reported with the zero root too.

A field that a fork adds gives the error with code 400 exactly for a state before that fork.
-/

@[expose] public section

namespace EthLib.Consensus.BeaconApi

open Base Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {store : Store preset fork}

/-- A store built from an anchor has an anchor state with the state root of the anchor block. -/
private theorem anchor_stateRoot
    (made : getForkchoiceStore config anchorState anchorBlock = .ok store) :
    stateRoot anchorState = .ok anchorBlock.stateRoot := by
  obtain ⟨_, _, hashed, -⟩ := reads_of_getForkchoiceStore made
  simp [stateRoot, hashed]

/-- In a reachable store, the anchor state has the state root of the anchor block. -/
private theorem reachable_anchor_stateRoot
    (reachable : Store.Reachable config anchorState anchorBlock store) :
    stateRoot anchorState = .ok anchorBlock.stateRoot := by
  induction reachable with
  | anchor made => exact anchor_stateRoot made
  | _ => assumption

/-- In a reachable store, the state after a known block has the state root of the block. -/
theorem stateRoot_blockStates (reachable : Store.Reachable config anchorState anchorBlock store)
    {root : Root} {state : BeaconState preset fork} {block : BeaconBlock preset fork}
    (stateFound : store.blockStates[root]? = some state)
    (blockFound : store.blocks[root]? = some block) :
    stateRoot state = .ok block.stateRoot := by
  obtain ⟨kept, keptFound, isAnchor, notAnchor⟩ := reachable.blockStatesFromParents blockFound
  rw [stateFound, Option.some.injEq] at keptFound
  subst keptFound
  by_cases same : block = anchorBlock
  · rw [isAnchor same, same]
    exact reachable_anchor_stateRoot reachable
  · obtain ⟨_, _, _, _, -, message, -, transition⟩ := notAnchor same
    obtain ⟨run, rfl⟩ := stateTransition_steps transition
    have hashed := run.block.rootOk
    rw [message] at hashed
    exact hashed rfl

/-- With invalid payloads removed, a state named by its root has that root. -/
theorem stateRoot_resolveStateId_root_of_reachableWithInvalidPayloads
    -- The handlers build the store from the anchor, with invalid payloads removed.
    (reachable : Store.ReachableWithInvalidPayloads config anchorState anchorBlock store)
    {root blockRoot : Root} {state : BeaconState preset fork}
    -- The query by state root `root` gives the state after the block at `blockRoot`.
    (resolved : resolveStateId config checks store (.root root) = some (blockRoot, state)) :
    -- The state hashes to `root`.
    stateRoot state = .ok root := by
  simp only [resolveStateId, blockOfStateRoot, stateAfterBlock, Option.bind_eq_some_iff,
    Option.map_eq_some_iff] at resolved
  obtain ⟨found, ⟨⟨key, block⟩, hfind, rfl⟩, stateFound, eq⟩ := resolved
  have mem := List.mem_of_find?_eq_some hfind
  have hroot := List.find?_some hfind
  simp only [Std.TreeMap.mem_toList_iff_getElem?_eq_some] at mem
  obtain ⟨hst, pair⟩ := eq
  simp only [Prod.mk.injEq] at pair
  obtain ⟨rfl, rfl⟩ := pair
  obtain ⟨kept, keptStored, -, stated⟩ := reachable.exists_blockState mem
  rw [hst, Option.some.injEq] at keptStored
  subst keptStored
  have hr : block.stateRoot = root := of_decide_eq_true hroot
  simp [stateRoot, stated, hr]

/-- In a reachable store, a state named by its root has that root. -/
theorem stateRoot_resolveStateId_root
    -- The handlers build the store from an anchor block and the state after it.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    {root blockRoot : Root} {state : BeaconState preset fork}
    -- The query by state root `root` gives the state after the block at `blockRoot`.
    (resolved : resolveStateId config checks store (.root root) = some (blockRoot, state)) :
    -- The state hashes to `root`.
    stateRoot state = .ok root :=
  (stateRoot_resolveStateId_root_of_reachableWithInvalidPayloads
    reachable.reachableWithInvalidPayloads resolved)

/-- With invalid payloads removed, a query by state root misses iff no kept block names it. -/
theorem resolveStateId_root_eq_none_iff_of_reachableWithInvalidPayloads
    -- The handlers build the store from the anchor, with invalid payloads removed.
    (reachable : Store.ReachableWithInvalidPayloads config anchorState anchorBlock store)
    -- The state root queried at the Beacon API.
    (root : Root) :
    -- The query finds no state exactly when no kept block names `root` as its state root.
    resolveStateId config checks store (.root root) = none ↔
      ∀ (key : Root) (block : BeaconBlock preset fork), store.blocks[key]? = some block →
        block.stateRoot ≠ root := by
  simp only [resolveStateId, blockOfStateRoot, stateAfterBlock, Option.bind_eq_none_iff,
    Option.map_eq_some_iff, Option.map_eq_none_iff]
  constructor
  · intro absent key block found named
    cases hfind : List.find? (fun x => decide (x.2.stateRoot = root)) store.blocks.toList with
    | none =>
      have := List.find?_eq_none.mp hfind (key, block)
        (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found)
      simp [named] at this
    | some pair =>
      have mem := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_of_find?_eq_some hfind)
      obtain ⟨state, stored, -⟩ := reachable.exists_blockState mem
      rw [absent pair.1 ⟨pair, hfind, rfl⟩] at stored
      cases stored
  · rintro absent - ⟨⟨key, block⟩, hfind, rfl⟩
    have mem := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_of_find?_eq_some hfind)
    have named := List.find?_some hfind
    simp only [decide_eq_true_eq] at named
    exact (absent key block mem named).elim

/-- In a reachable store, a slot that names a block names the state after that block. -/
theorem resolveStateId_slot_of_resolveBlockId
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot) {slot : Slot} {root : Root}
    -- The slot names the block at `root` on the chain of the head.
    (named : resolveBlockId config store (.slot slot) = some root) :
    -- The slot names the state after that block, when the store keeps one.
    resolveStateId config checks store (.slot slot) = stateAfterBlock store root := by
  obtain ⟨head, node, block, headOk, walk, rfl, found, atSlot⟩ := resolveBlockId_slot named
  obtain ⟨headBlock, headFound, stopsOrAbove⟩ := Store.getAncestor_ok_cases walk
  have headFound : store.blocks[head.root]? = some headBlock := headFound
  -- The head block is at or after the slot: the walk stops at once or starts above the slot.
  have early : slot ≤ headBlock.slot := by
    rcases stopsOrAbove with stops | ⟨above, -⟩
    · rw [Store.getAncestor_of_le (node := { root := head.root }) headFound stops,
        Except.ok.injEq] at walk
      subst walk
      rw [headFound, Option.some.injEq] at found
      rw [found, atSlot]
      exact UInt64.le_refl _
    · exact UInt64.le_of_lt (UInt64.not_le.mp above)
  simp only [resolveStateId, headRoot, stateAtSlotOnChain, stateAfterBlock, headOk,
    Except.toOption, Option.map_some, Option.bind_eq_bind, Option.bind_some, headFound,
    UInt64.not_lt.mpr early, ↓reduceIte, walk]
  cases kept : store.blockStates[node.root]? with
  | none => simp
  | some state =>
    -- The state kept after the block is at the slot of the block.
    have keptSlot : state.slot = slot := atSlot ▸ reachable.blockState_slot_eq anchorSlot found kept
    simp [keptSlot, advanceToSlot]

/-- The genesis state from deposits has each finality checkpoint at epoch 0 with the zero root. -/
theorem finalityCheckpoints_genesis {eth1BlockHash : Hash32} {eth1Timestamp : UInt64}
    {deposits : Array Deposit} {state : BeaconState preset fork}
    -- The fork of the state is Phase 0.
    {phase0 : fork = .phase0}
    -- The state is the genesis state that the deposits build, which only Phase 0 has.
    (computed :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok state) :
    -- Its finality checkpoints are the three below.
    finalityCheckpoints state =
      -- The previous justified checkpoint is at epoch 0, with the zero root.
      { previousJustified := { epoch := 0, root := Vector.replicate 32 0 }
        -- The current justified checkpoint is at epoch 0, with the zero root.
        currentJustified := { epoch := 0, root := Vector.replicate 32 0 }
        -- The finalized checkpoint is at epoch 0, with the zero root.
        finalized := { epoch := 0, root := Vector.replicate 32 0 } } := by
  obtain ⟨-, previous, current⟩ := initializeBeaconStateFromEth1_checkpoints computed
  obtain ⟨-, finalized⟩ := initializeBeaconStateFromEth1_finality computed
  simp only [finalityCheckpoints, previous, current, finalized]
  rfl

/-- Each of the three finality checkpoints of the state has the zero root when its epoch is 0. -/
def GenesisCheckpointsZero (state : BeaconState preset fork) : Prop :=
  ∀ checkpoint ∈ [state.previousJustifiedCheckpoint, state.currentJustifiedCheckpoint,
      state.finalizedCheckpoint],
    checkpoint.epoch = 0 → checkpoint.root = Vector.replicate 32 0

/-- A new state has the zero root at epoch 0 when an old state has it.

Each checkpoint of the new state must be one of the old state, or be after epoch 0. -/
private theorem GenesisCheckpointsZero.of_mem {post : Fork} {state : BeaconState preset fork}
    {after : BeaconState preset post} (holds : GenesisCheckpointsZero state)
    (among : ∀ checkpoint ∈ [after.previousJustifiedCheckpoint, after.currentJustifiedCheckpoint,
        after.finalizedCheckpoint],
      checkpoint ∈ [state.previousJustifiedCheckpoint, state.currentJustifiedCheckpoint,
          state.finalizedCheckpoint] ∨ checkpoint.epoch ≠ 0) :
    GenesisCheckpointsZero after := fun checkpoint member zero =>
  (among checkpoint member).elim (fun old => holds checkpoint old zero) (absurd zero)

/-- A state with the three checkpoints of another state keeps the zero root at epoch 0. -/
private theorem GenesisCheckpointsZero.of_eq {post : Fork} {state : BeaconState preset fork}
    {after : BeaconState preset post} (holds : GenesisCheckpointsZero state)
    (previous : after.previousJustifiedCheckpoint = state.previousJustifiedCheckpoint)
    (current : after.currentJustifiedCheckpoint = state.currentJustifiedCheckpoint)
    (finalized : after.finalizedCheckpoint = state.finalizedCheckpoint) :
    GenesisCheckpointsZero after :=
  holds.of_mem fun _ member => .inl (by rwa [previous, current, finalized] at member)

/-- Justification and finalization keep the zero root at epoch 0.

From the third epoch on, they may justify the previous or the current epoch, both after epoch 0.

Each other checkpoint that they write is one of the state before. -/
private theorem GenesisCheckpointsZero.of_processJustificationAndFinalization
    {state after : BeaconState preset fork} (holds : GenesisCheckpointsZero state)
    (computed : processJustificationAndFinalization state = .ok after) :
    GenesisCheckpointsZero after := by
  rcases processJustificationAndFinalization_reads computed with ⟨-, rfl⟩ |
    ⟨late, _, _, _, _, _, -, -, -, -, -, weighed⟩
  · exact holds
  obtain ⟨previous, current, finalized, -⟩ := weighJustificationAndFinalization_checkpoints weighed
  have lateNat : 1 < (getCurrentEpoch state).toNat := by
    simpa [GENESIS_EPOCH] using UInt64.lt_iff_toNat_lt.mp late
  have previousNat := getPreviousEpoch_toNat state
  refine holds.of_mem fun checkpoint member => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member ⊢
  rcases member with rfl | rfl | rfl
  · exact .inl (.inr (.inl previous))
  · rcases current with same | same | same
    · exact .inl (.inr (.inl same))
    · refine .inr fun zero => ?_
      rw [same] at zero
      rw [zero, UInt64.toNat_zero] at previousNat
      omega
    · refine .inr fun zero => ?_
      rw [same] at zero
      rw [zero, UInt64.toNat_zero] at lateNat
      omega
  · rcases finalized with same | same | same
    · exact .inl (.inr (.inr same))
    · exact .inl (.inl same)
    · exact .inl (.inr (.inl same))

/-- One slot keeps the zero root at epoch 0.

It caches the roots, may run the epoch transition, then moves the slot on. -/
private theorem GenesisCheckpointsZero.of_advanceSlot {state after : BeaconState preset fork}
    (holds : GenesisCheckpointsZero state)
    (computed : advanceSlot config checks state = .ok after) : GenesisCheckpointsZero after := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  have frame := frame_processSlot run.cachedOk
  have cachedHolds := holds.of_eq frame.previousJustified frame.currentJustified frame.finalized
  obtain ⟨_, epochedOk⟩ | ⟨_, same⟩ := processEpochIfLastSlot_cases run.epochedOk
  · obtain ⟨justified, justifiedOk, epochFrame⟩ := processEpoch_frame epochedOk
    exact (cachedHolds.of_processJustificationAndFinalization justifiedOk).of_eq
      epochFrame.previousJustified epochFrame.currentJustified epochFrame.finalized
  · rw [AdvanceSlotRun.result, same]
    exact cachedHolds

/-- One step of a chain keeps the zero root at epoch 0.

A slot keeps it, and the upgrades and the blocks copy the checkpoints. -/
private theorem GenesisCheckpointsZero.of_chainStep {forked after : ForkedBeaconState preset}
    (holds : GenesisCheckpointsZero forked.state) (step : ChainStep config checks forked after) :
    GenesisCheckpointsZero after.state := by
  cases step with
  | slot computed =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
    have advancedHolds : GenesisCheckpointsZero advanced := holds.of_advanceSlot advancedOk
    exact processUpgrades_induction (property := fun next => GenesisCheckpointsZero next.state)
      (fun kept stepOk =>
        have frame := upgradeFrame_upgradeNext stepOk
        GenesisCheckpointsZero.of_eq kept frame.previousJustified frame.currentJustified
          frame.finalized)
      (forked := ⟨forked.fork, advanced⟩) advancedHolds upgraded
  | block engine signed validateResult computed =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps computed
    have blockOk := blockRun.processedOk
    have frame := frame_processBlock blockOk
    exact holds.of_eq frame.previousJustified frame.currentJustified frame.finalized

/-- Along a run of steps of a chain, each checkpoint at epoch 0 keeps the zero root.

It needs each checkpoint of the first state at epoch 0 to have the zero root. -/
theorem GenesisCheckpointsZero.of_chainSteps {first last : ForkedBeaconState preset}
    (holds : GenesisCheckpointsZero first.state)
    (steps : Relation.ReflTransGen (ChainStep config checks) first last) :
    GenesisCheckpointsZero last.state := by
  induction steps with
  | refl => exact holds
  | tail _ step more => exact more.of_chainStep step

/-- In the genesis state from deposits, each checkpoint at epoch 0 has the zero root. -/
theorem GenesisCheckpointsZero.of_initializeBeaconStateFromEth1 {eth1BlockHash : Hash32}
    {eth1Timestamp : UInt64} {deposits : Array Deposit} {state : BeaconState preset fork}
    {phase0 : fork = .phase0}
    (computed :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok state) :
    GenesisCheckpointsZero state := by
  have reported := finalityCheckpoints_genesis computed
  simp only [finalityCheckpoints, FinalityCheckpoints.mk.injEq] at reported
  obtain ⟨previous, current, finalized⟩ := reported
  intro checkpoint member _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · rw [previous]
  · rw [current]
  · rw [finalized]

/-- In a state whose checkpoints at epoch 0 have the zero root, each one reports that root. -/
private theorem GenesisCheckpointsZero.finalityCheckpoints {state : BeaconState preset fork}
    -- In the state, every checkpoint at epoch 0 has the zero root.
    (holds : GenesisCheckpointsZero state) :
    -- A finalized checkpoint at epoch 0 is reported with the zero root.
    (state.finalizedCheckpoint.epoch = 0 →
        (finalityCheckpoints state).finalized =
            { epoch := 0, root := Vector.replicate 32 0 }) ∧
      -- A previous justified checkpoint at epoch 0 is reported with the zero root.
      (state.previousJustifiedCheckpoint.epoch = 0 →
        (finalityCheckpoints state).previousJustified =
            { epoch := 0, root := Vector.replicate 32 0 }) ∧
      -- A current justified checkpoint at epoch 0 is reported with the zero root.
      (state.currentJustifiedCheckpoint.epoch = 0 →
        (finalityCheckpoints state).currentJustified =
            { epoch := 0, root := Vector.replicate 32 0 }) := by
  -- A checkpoint at epoch 0 with the zero root is the zero checkpoint.
  have zero : ∀ checkpoint ∈ [state.previousJustifiedCheckpoint,
      state.currentJustifiedCheckpoint, state.finalizedCheckpoint],
      checkpoint.epoch = 0 → checkpoint = { epoch := 0, root := Vector.replicate 32 0 } := by
    rintro ⟨epoch, root⟩ member early
    obtain rfl : epoch = 0 := early
    obtain rfl : root = Vector.replicate 32 0 := holds _ member rfl
    rfl
  exact ⟨zero _ (by simp), zero _ (by simp), zero _ (by simp)⟩

/-- Along a chain from genesis, a state before finalization reports epoch 0 and the zero root. -/
theorem finalityCheckpoints_of_genesis_chainSteps {eth1BlockHash : Hash32}
    {eth1Timestamp : UInt64} {deposits : Array Deposit} {genesis : BeaconState preset fork}
    {last : ForkedBeaconState preset}
    -- The fork of the genesis state is Phase 0.
    {phase0 : fork = .phase0}
    -- The genesis state is the one that the deposits build, in Phase 0.
    (computed :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok genesis)
    -- A chain of slots, upgrades and blocks leads from the genesis state to the state `last`.
    (steps : Relation.ReflTransGen (ChainStep config checks) ⟨fork, genesis⟩ last) :
    -- A finalized checkpoint at epoch 0 is reported with the zero root.
    (last.state.finalizedCheckpoint.epoch = 0 →
        (finalityCheckpoints last.state).finalized =
            { epoch := 0, root := Vector.replicate 32 0 }) ∧
      -- A previous justified checkpoint at epoch 0 is reported with the zero root.
      (last.state.previousJustifiedCheckpoint.epoch = 0 →
        (finalityCheckpoints last.state).previousJustified =
            { epoch := 0, root := Vector.replicate 32 0 }) ∧
      -- A current justified checkpoint at epoch 0 is reported with the zero root.
      (last.state.currentJustifiedCheckpoint.epoch = 0 →
        (finalityCheckpoints last.state).currentJustified =
            { epoch := 0, root := Vector.replicate 32 0 }) := by
  have start : GenesisCheckpointsZero (⟨fork, genesis⟩ : ForkedBeaconState preset).state :=
    GenesisCheckpointsZero.of_initializeBeaconStateFromEth1 computed
  exact (start.of_chainSteps steps).finalityCheckpoints

/-- A state transition within one fork keeps the zero root at each checkpoint at epoch 0. -/
private theorem GenesisCheckpointsZero.of_stateTransition {engine : ExecutionEngine preset fork}
    {state after : BeaconState preset fork} {signed : SignedBeaconBlock preset fork}
    {validateResult : Bool} (holds : GenesisCheckpointsZero state)
    (computed : stateTransition config checks engine state signed validateResult = .ok after) :
    GenesisCheckpointsZero after :=
  relation_of_stateTransition (fun s t => GenesisCheckpointsZero s → GenesisCheckpointsZero t)
    (fun _ => id) (fun one two => two ∘ one) (fun ok kept => kept.of_advanceSlot ok)
    (fun ok kept =>
      have frame := frame_processBlock ok
      kept.of_eq frame.previousJustified frame.currentJustified frame.finalized)
    computed holds

/-- In a reachable store, each kept state has the zero root at epoch 0 if the anchor has it. -/
theorem GenesisCheckpointsZero.of_reachable
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- In the anchor state, every checkpoint at epoch 0 has the zero root.
    (holds : GenesisCheckpointsZero anchorState) {root : Root}
    {state : BeaconState preset fork}
    -- The store keeps the state `state` after the block of root `root`.
    (stored : store.blockStates[root]? = some state) :
    -- Every checkpoint of `state` at epoch 0 has the zero root.
    GenesisCheckpointsZero state := by
  refine reachable.blockState_induction reachable.blockStatesFromParents
    (fun _ kept => GenesisCheckpointsZero kept) (fun _ _ => holds) ?_ stored
  -- The transition from the state of the parent keeps the property.
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ transitioned parentHolds
  exact parentHolds.of_stateTransition transitioned

/-- In a store over a chain from genesis, a named state before finalization has the zero root. -/
theorem finalityCheckpoints_of_resolveStateId {eth1BlockHash : Hash32}
    {eth1Timestamp : UInt64} {deposits : Array Deposit} {genesisFork : Fork}
    {genesis : BeaconState preset genesisFork}
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The fork of the genesis state is Phase 0.
    {phase0 : genesisFork = .phase0}
    -- The genesis state is the Phase 0 state that the deposits build from an Eth1 block.
    (initialized :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok genesis)
    -- A chain of slots, upgrades and blocks leads from the genesis state to the anchor state.
    (steps : Relation.ReflTransGen (ChainStep config checks) ⟨genesisFork, genesis⟩
      ⟨fork, anchorState⟩)
    {slotChecks : SignatureChecks} {stateId : StateId} {root : Root}
    {state : BeaconState preset fork}
    -- The identifier names the state `state` in the store, after the block of root `root`.
    (resolved : resolveStateId config slotChecks store stateId = some (root, state)) :
    -- A finalized checkpoint at epoch 0 is reported with the zero root.
    (state.finalizedCheckpoint.epoch = 0 →
        (finalityCheckpoints state).finalized =
            { epoch := 0, root := Vector.replicate 32 0 }) ∧
      -- A previous justified checkpoint at epoch 0 is reported with the zero root.
      (state.previousJustifiedCheckpoint.epoch = 0 →
        (finalityCheckpoints state).previousJustified =
            { epoch := 0, root := Vector.replicate 32 0 }) ∧
      -- A current justified checkpoint at epoch 0 is reported with the zero root.
      (state.currentJustifiedCheckpoint.epoch = 0 →
        (finalityCheckpoints state).currentJustified =
            { epoch := 0, root := Vector.replicate 32 0 }) := by
  obtain ⟨kept, stored, same | advanced⟩ := exists_blockState_of_resolveStateId resolved
  all_goals have keptHolds := ((GenesisCheckpointsZero.of_initializeBeaconStateFromEth1
    initialized).of_chainSteps steps).of_reachable reachable stored
  · exact (same ▸ keptHolds).finalityCheckpoints
  -- Each slot keeps the zero root at epoch 0, so the advanced state keeps it too.
  · exact (invariant_of_processSlots GenesisCheckpointsZero
      (fun holds computed => holds.of_advanceSlot computed) keptHolds advanced).finalityCheckpoints

/-- A field that a fork adds is the error with code 400 exactly when the state is before it. -/
theorem sinceFork_error_iff {α : Type} {query : String} {first : Fork}
    (field : Since first fork α) :
    sinceFork query first field = .error (beforeForkError query first) ↔ ¬first ≤ fork := by
  unfold sinceFork
  by_cases since : first ≤ fork <;> simp [since]

/-- A field that a fork adds is the field itself from that fork. -/
theorem sinceFork_ok {α : Type} {query : String} {first : Fork} (field : Since first fork α)
    (since : first ≤ fork) : sinceFork query first field = .ok (field since) := by
  simp [sinceFork, since]

/-- The pending deposits are the error with code 400 exactly when the state is before Electra. -/
theorem pendingDeposits_error_iff (state : BeaconState preset fork) :
    pendingDeposits state = .error (beforeForkError "pending_deposits" .pectra) ↔
      ¬.pectra ≤ fork :=
  sinceFork_error_iff _

/-- The pending partial withdrawals are the error with code 400 exactly before Electra. -/
theorem pendingPartialWithdrawals_error_iff (state : BeaconState preset fork) :
    pendingPartialWithdrawals state =
        .error (beforeForkError "pending_partial_withdrawals" .pectra) ↔
      ¬.pectra ≤ fork :=
  sinceFork_error_iff _

/-- The pending consolidations are the error with code 400 exactly before Electra. -/
theorem pendingConsolidations_error_iff (state : BeaconState preset fork) :
    pendingConsolidations state = .error (beforeForkError "pending_consolidations" .pectra) ↔
      ¬.pectra ≤ fork :=
  sinceFork_error_iff _

/-- The proposer lookahead is the error with code 400 exactly when the state is before Fulu. -/
theorem proposerLookahead_error_iff (state : BeaconState preset fork) :
    proposerLookahead state = .error (beforeForkError "proposer_lookahead" .fusaka) ↔
      ¬.fusaka ≤ fork :=
  sinceFork_error_iff _

/-- The pending payments of builders are the error with code 400 exactly before Gloas. -/
theorem builderPendingPayments_error_iff (state : BeaconState preset fork) :
    builderPendingPayments state = .error
        (beforeForkError "builder_pending_payments" .glamsterdam) ↔
      ¬.glamsterdam ≤ fork :=
  sinceFork_error_iff _

/-- The pending withdrawals of builders are the error with code 400 exactly before Gloas. -/
theorem builderPendingWithdrawals_error_iff (state : BeaconState preset fork) :
    builderPendingWithdrawals state =
        .error (beforeForkError "builder_pending_withdrawals" .glamsterdam) ↔
      ¬.glamsterdam ≤ fork :=
  sinceFork_error_iff _

/-! ## The RANDAO mix of an epoch -/

/-- An answer to the RANDAO query reads the buffer at an epoch whose mix the state holds. -/
theorem stateRandao_eq_ok {state : BeaconState preset fork} {epoch : Option Epoch}
    {mix : Bytes32} (answered : stateRandao state epoch = .ok mix) :
    holdsRandaoMix state (epoch.getD (getCurrentEpoch state)) = true ∧
      getRandaoMix state (epoch.getD (getCurrentEpoch state)) = .ok mix := by
  unfold stateRandao at answered
  cases held : holdsRandaoMix state (epoch.getD (getCurrentEpoch state)) <;>
    cases read : getRandaoMix state (epoch.getD (getCurrentEpoch state)) <;>
    simp_all [bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
      Except.mapError]

/-- An epoch whose mix the state does not hold gets the error with code 400. -/
theorem stateRandao_of_holdsRandaoMix_eq_false {state : BeaconState preset fork}
    {epoch : Epoch} (absent : holdsRandaoMix state epoch = false) :
    stateRandao state (some epoch) = .error randaoOutOfRange := by
  simp [stateRandao, absent, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- Two epochs whose mixes a state holds have different entries in its buffer.

So no other held epoch reads the entry that an answer reads. -/
theorem eq_of_holdsRandaoMix {state : BeaconState preset fork} {first second : Epoch}
    (heldFirst : holdsRandaoMix state first = true)
    (heldSecond : holdsRandaoMix state second = true)
    (same : first % preset.EPOCHS_PER_HISTORICAL_VECTOR =
      second % preset.EPOCHS_PER_HISTORICAL_VECTOR) :
    first = second := by
  simp only [holdsRandaoMix, Bool.and_eq_true, decide_eq_true_eq] at heldFirst heldSecond
  have entries := congrArg UInt64.toNat same
  simp only [UInt64.toNat_mod] at entries
  apply UInt64.toNat_inj.mp
  -- Two numbers less than the length apart, with one remainder, have one quotient.
  have a := Nat.div_add_mod first.toNat preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat
  have b := Nat.div_add_mod second.toNat preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat
  rcases Nat.lt_trichotomy (first.toNat / preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (second.toNat / preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) with lt | eq | gt
  · have := Nat.mul_le_mul_left preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat lt
    rw [Nat.mul_succ] at this
    omega
  · rw [← a, ← b, eq, entries]
  · have := Nat.mul_le_mul_left preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat gt
    rw [Nat.mul_succ] at this
    omega

end EthLib.Consensus.BeaconApi
