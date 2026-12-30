module

public import EthLib.Consensus.Proofs.ForkChoice.AncestorRoots
public import EthLib.Consensus.Proofs.ForkChoice.BlockStates
public import EthLib.Consensus.Proofs.ForkChoice.Checkpoints
public import EthLib.Consensus.Proofs.ForkChoice.InvalidPayloadRuns
public import EthLib.Consensus.Proofs.Transition.RunKept
public import EthLib.Consensus.Proofs.Transition.NewlySlashed
public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.Transition.Totality.EpochBounds
import EthLib.Consensus.Proofs.Transition.ForkBoundary
import EthLib.Consensus.Proofs.Transition.Totality.RegistryLoadBlock
import EthLib.Consensus.Proofs.Transition.ValidatorRoom
import EthLib.Consensus.Proofs.Containers.State
import Batteries.Data.UInt

/-!
# Proofs: the states of a store run on along its chains of blocks

In a reachable store, each block state is at or after the anchor state.

The walk back from a block to an earlier slot passes through blocks whose states form a run.

With one setting of the signature checks, the state of a checkpoint also runs on.

During the EIP-8560 pause, the proposer slashings of such a walk name each new slashed flag once.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork} {config : Config}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {store : Store preset fork}

/-- A property of a root and state passes from an ancestor to a node along signed transitions. -/
theorem Store.Reachable.getAncestor_induction {allowed : SignatureChecks → Prop}
    -- A property of the root and the state of a block.
    (P : Root → BeaconState preset fork → Prop)
    -- It passes to a non-anchor held child under allowed checks, from the state held at its parent.
    (step : ∀ {root : Root} {parent : BeaconBlock preset fork} {s t : BeaconState preset fork}
      {checks : SignatureChecks} {engine : ExecutionEngine preset fork}
      {signed : SignedBeaconBlock preset fork},
      store.blocks[root]? = some signed.message →
      store.blocks[signed.message.parentRoot]? = some parent →
      store.blockStates[signed.message.parentRoot]? = some s →
      signed.message ≠ anchorBlock → allowed checks →
      stateTransition config checks engine s signed true = .ok t →
      P signed.message.parentRoot s → P root t)
    -- The slot of the anchor block is at most the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The store is reachable from the anchor state and block.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- Each known block has a state: the anchor state, or the one after it with an allowed setting.
    (imported : store.BlockStatesFromParents config allowed anchorState anchorBlock)
    -- A node, the ancestor that the walk reaches, and their states.
    {node ancestor : ForkChoiceNode} {slot : Slot} {state ancestorState : BeaconState preset fork}
    -- The walk back from `node` to `slot` reaches `ancestor`.
    (walk : store.getAncestor node slot = .ok ancestor)
    -- The store holds `state` at the root of `node`.
    (stateFound : store.blockStates[node.root]? = some state)
    -- The store holds `ancestorState` at the root of `ancestor`.
    (ancestorFound : store.blockStates[ancestor.root]? = some ancestorState)
    -- The property holds at the ancestor.
    (start : P ancestor.root ancestorState) :
    -- It holds at the node.
    P node.root state := by
  induction walk using Store.getAncestor_ok_induction generalizing state with
  | stop node block blockFound le =>
    rw [stateFound, Option.some.injEq] at ancestorFound
    exact ancestorFound ▸ start
  | step node ancestor block parent blockFound above parentFound lower walk ih =>
    obtain ⟨kept, keptFound, -, notAnchor⟩ := imported blockFound
    rw [stateFound, Option.some.injEq] at keptFound
    subst keptFound
    have notAnchorBlock : block ≠ anchorBlock := by
      rintro rfl
      exact absurd (reachable.anchorSlot_le anchorSlot parentFound) (UInt64.not_le.mpr lower)
    obtain ⟨parentState, checks, engine, signed, ok, message, parentStateFound, transition⟩ :=
      notAnchor notAnchorBlock
    subst block
    exact step blockFound parentFound parentStateFound notAnchorBlock ok transition
      (ih parentStateFound ancestorFound start)

/-- The ancestor traversal composes a relation along the block transitions of the store. -/
private theorem Store.Reachable.relation_of_getAncestor_with {allowed : SignatureChecks → Prop}
    -- A relation between two states.
    (R : BeaconState preset fork → BeaconState preset fork → Prop)
    -- The relation is reflexive.
    (refl : ∀ s, R s s)
    -- The relation is transitive.
    (trans : ∀ {s m t}, R s m → R m t → R s t)
    -- It relates each state to the state after a block, run with an allowed setting of the checks.
    (edge : ∀ {s t : BeaconState preset fork} {checks : SignatureChecks}
      {engine : ExecutionEngine preset fork} {signed : SignedBeaconBlock preset fork},
      allowed checks → stateTransition config checks engine s signed true = .ok t → R s t)
    -- The slot of the anchor block is at most the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The store is reachable from the anchor state and block.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- Each known block has a state: the anchor state, or the one after it with an allowed setting.
    (imported : store.BlockStatesFromParents config allowed anchorState anchorBlock)
    -- A node, the ancestor that the walk reaches, and their states.
    {node ancestor : ForkChoiceNode} {slot : Slot} {state ancestorState : BeaconState preset fork}
    -- The walk back from `node` to `slot` reaches `ancestor`.
    (walk : store.getAncestor node slot = .ok ancestor)
    -- The store holds `state` at the root of `node`.
    (stateFound : store.blockStates[node.root]? = some state)
    -- The store holds `ancestorState` at the root of `ancestor`.
    (ancestorFound : store.blockStates[ancestor.root]? = some ancestorState) :
    -- The relation holds from `ancestorState` to `state`.
    R ancestorState state :=
  reachable.getAncestor_induction (fun _ => R ancestorState)
    (fun _ _ _ _ ok transition prior => trans prior (edge ok transition))
    anchorSlot imported walk stateFound ancestorFound (refl _)

/-- The existing ancestor traversal composes a relation along actual block transitions. -/
theorem Store.Reachable.relation_of_getAncestor
    -- A relation between two states.
    (R : BeaconState preset fork → BeaconState preset fork → Prop)
    -- The relation is reflexive.
    (refl : ∀ s, R s s)
    -- The relation is transitive.
    (trans : ∀ {s m t}, R s m → R m t → R s t)
    -- It relates each state to the state after a block, run with any setting of the checks.
    (edge : ∀ {s t : BeaconState preset fork} {checks : SignatureChecks}
      {engine : ExecutionEngine preset fork} {signed : SignedBeaconBlock preset fork},
      stateTransition config checks engine s signed true = .ok t → R s t)
    -- The slot of the anchor block is at most the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The store is reachable from the anchor state and block.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- A node, the ancestor that the walk reaches, and their states.
    {node ancestor : ForkChoiceNode} {slot : Slot} {state ancestorState : BeaconState preset fork}
    -- The walk back from `node` to `slot` reaches `ancestor`.
    (walk : store.getAncestor node slot = .ok ancestor)
    -- The store holds `state` at the root of `node`.
    (stateFound : store.blockStates[node.root]? = some state)
    -- The store holds `ancestorState` at the root of `ancestor`.
    (ancestorFound : store.blockStates[ancestor.root]? = some ancestorState) :
    -- The relation holds from `ancestorState` to `state`.
    R ancestorState state :=
  reachable.relation_of_getAncestor_with R refl trans (fun _ ok => edge ok) anchorSlot
    reachable.blockStatesFromParents walk stateFound ancestorFound

/-- In a reachable store, a walk back from a block gives a run to its state. -/
theorem Store.Reachable.runKept_of_getAncestor
    -- The slot of the anchor block is at most the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The store is reachable from the anchor state and block.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- A node, the ancestor that the walk reaches, and their states.
    {node ancestor : ForkChoiceNode} {slot : Slot} {state ancestorState : BeaconState preset fork}
    -- The walk back from `node` to `slot` reaches `ancestor`.
    (walk : store.getAncestor node slot = .ok ancestor)
    -- The store holds `state` at the root of `node`.
    (stateFound : store.blockStates[node.root]? = some state)
    -- The store holds `ancestorState` at the root of `ancestor`.
    (ancestorFound : store.blockStates[ancestor.root]? = some ancestorState) :
    -- The state `state` can follow `ancestorState` by slots and blocks.
    RunKept ancestorState state :=
  reachable.relation_of_getAncestor RunKept RunKept.refl (fun one two => one.trans two)
    (fun ok => runKept_stateTransition ok) anchorSlot walk stateFound ancestorFound

/-- A walk back stays at a block at or below the slot, or ends at the parent of one above it. -/
private theorem Store.getAncestor_last {node ancestor : ForkChoiceNode} {slot : Slot}
    -- The store holds `block` at the root of `node`.
    {block : BeaconBlock preset fork} (found : store.blocks[node.root]? = some block)
    -- The walk back from `node` to `slot` reaches `ancestor`.
    (walk : store.getAncestor node slot = .ok ancestor) :
    -- The block is at or below `slot`, and the walk stays at `node`.
    (block.slot ≤ slot ∧ ancestor = node) ∨
      -- Or the store holds a block `childBlock` at the root of a node `child`.
      ∃ child childBlock, store.blocks[child.root]? = some childBlock ∧
        -- That block is at or below the slot of `block`.
        childBlock.slot ≤ block.slot ∧
        -- It is above `slot`.
        slot < childBlock.slot ∧
        -- Its parent is the root of `ancestor`.
        childBlock.parentRoot = ancestor.root ∧
        -- The walk back from `node` to the slot of that block reaches `child`.
        store.getAncestor node childBlock.slot = .ok child := by
  induction walk using Store.getAncestor_ok_induction generalizing block with
  | stop node block' blockFound le =>
    rw [found, Option.some.injEq] at blockFound
    subst blockFound
    exact .inl ⟨le, rfl⟩
  | step node ancestor block' parent blockFound above parentFound lower walk ih =>
    rw [found, Option.some.injEq] at blockFound
    subst blockFound
    right
    rcases ih parentFound with ⟨-, rfl⟩ | ⟨child, childBlock, childFound, atMost, below,
        parentRoot, childWalk⟩
    · exact ⟨node, block, found, UInt64.le_refl _, UInt64.not_le.mp above, rfl,
        Store.getAncestor_of_le found (UInt64.le_refl _)⟩
    · have childLower := UInt64.lt_of_le_of_lt atMost lower
      refine ⟨child, childBlock, childFound, UInt64.le_of_lt childLower, below, parentRoot, ?_⟩
      rw [Store.getAncestor_step found (UInt64.not_le.mpr childLower) parentFound lower]
      exact childWalk

/-- Construct the slot prefix after a walk's block and compose a relation through its descendants.

The walk goes back to the slot `last`, and each slot strictly after it is at or after `start`. -/
private theorem Store.ForwardReachableWith.relation_of_walkPrefix {checks : SignatureChecks}
    -- A relation between two states.
    (R : BeaconState preset fork → BeaconState preset fork → Prop)
    -- The relation is reflexive.
    (refl : ∀ s, R s s)
    -- The relation is transitive.
    (trans : ∀ {s m t}, R s m → R m t → R s t)
    -- It relates each state to the state after a block, run with the setting `checks`.
    (edge : ∀ {s t : BeaconState preset fork}
      {engine : ExecutionEngine preset fork} {signed : SignedBeaconBlock preset fork},
      stateTransition config checks engine s signed true = .ok t → R s t)
    -- It relates `s` processed to a slot `middle` to the state after a block at or after `middle`.
    (fromPrefix : ∀ {s mid t : BeaconState preset fork} {middle : Slot}
      {engine : ExecutionEngine preset fork} {signed : SignedBeaconBlock preset fork},
      processSlots config checks s middle = .ok mid → middle ≤ signed.message.slot →
      stateTransition config checks engine s signed true = .ok t → R mid t)
    -- The slot of the anchor block is at most the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The store is built from the anchor with one setting `checks` of the signature checks.
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock store)
    {node ancestor : ForkChoiceNode} {block : BeaconBlock preset fork} {last start : Slot}
    {base state : BeaconState preset fork}
    -- The walk back from `node` to the slot `last` reaches `ancestor`.
    (walk : store.getAncestor node last = .ok ancestor)
    -- Each slot after `last` is at or after `start`.
    (adjacent : ∀ slot, last < slot → start ≤ slot)
    -- The store holds `block` at the root of `node`.
    (found : store.blocks[node.root]? = some block)
    -- The block is at or after `start`.
    (atOrAfter : start ≤ block.slot)
    -- The store holds the state `base` at the root of `ancestor`.
    (baseFound : store.blockStates[ancestor.root]? = some base)
    -- The store holds `state` at the root of `node`.
    (stateFound : store.blockStates[node.root]? = some state) :
    -- The lookahead of `base` to `start` gives a state `boundary`.
    ∃ boundary, lookaheadState config checks base start = .ok boundary ∧
      -- The relation holds from `boundary` to `state`.
      R boundary state := by
  have reachable := reached.reachable
  have edge' : ∀ {s t : BeaconState preset fork} {checks' : SignatureChecks}
      {engine : ExecutionEngine preset fork} {signed : SignedBeaconBlock preset fork},
      checks' = checks → stateTransition config checks' engine s signed true = .ok t → R s t := by
    rintro _ _ _ _ _ rfl transition
    exact edge transition
  by_cases below : base.slot < start
  swap
  · refine ⟨base, ?_, reachable.relation_of_getAncestor_with R refl trans edge'
      anchorSlot reached.blockStatesFromParents walk stateFound baseFound⟩
    exact lookaheadState_eq_ok_iff.mpr (.inr ⟨UInt64.not_lt.mp below, rfl⟩)
  rcases Store.getAncestor_last found walk with ⟨le, rfl⟩ | ⟨child, childBlock, childFound,
      -, above, parentRoot, childWalk⟩
  · have := reachable.slot_le_of_blockState anchorSlot found baseFound
    exact absurd (UInt64.le_trans atOrAfter this) (UInt64.not_le.mpr below)
  -- The child of the ancestor is after the slot `last`, so at or after `start`.
  have late := adjacent _ above
  obtain ⟨childState, childStateFound, -, notAnchor⟩ :=
    reached.blockStatesFromParents childFound
  have notAnchorBlock : childBlock ≠ anchorBlock := by
    rintro rfl
    have := UInt64.le_trans anchorSlot (reachable.anchorSlot_le_of_blockState baseFound)
    exact absurd (UInt64.le_trans late this) (UInt64.not_le.mpr below)
  obtain ⟨parentState, checks', engine, signed, rfl, message, parentFound, transition⟩ :=
    notAnchor notAnchorBlock
  rw [parentRoot, baseFound, Option.some.injEq] at parentFound
  subst parentFound
  obtain ⟨run, -⟩ := stateTransition_steps transition
  obtain ⟨boundary, prefixOk⟩ :
      ∃ boundary, processSlots config checks' base start = .ok boundary := by
    rcases UInt64.lt_or_eq_of_le (message ▸ late) with before | same
    · obtain ⟨boundary, prefixOk, -⟩ := processSlots_split below before run.advancedOk
      exact ⟨boundary, prefixOk⟩
    · exact ⟨_, same ▸ run.advancedOk⟩
  refine ⟨boundary, ?_, trans (fromPrefix prefixOk (message ▸ late) transition)
    (reachable.relation_of_getAncestor_with R refl trans edge' anchorSlot
      reached.blockStatesFromParents childWalk stateFound childStateFound)⟩
  exact lookaheadState_eq_ok_iff.mpr (.inl ⟨below, prefixOk⟩)

/-- Construct the actual checkpoint prefix and compose a relation through its descendants. -/
theorem Store.ForwardReachableWith.relation_of_checkpointPrefix_with {checks : SignatureChecks}
    -- A relation between two states.
    (R : BeaconState preset fork → BeaconState preset fork → Prop)
    -- The relation is reflexive.
    (refl : ∀ s, R s s)
    -- The relation is transitive.
    (trans : ∀ {s m t}, R s m → R m t → R s t)
    -- It relates each state to the state after a block, run with the setting `checks`.
    (edge : ∀ {s t : BeaconState preset fork}
      {engine : ExecutionEngine preset fork} {signed : SignedBeaconBlock preset fork},
      stateTransition config checks engine s signed true = .ok t → R s t)
    -- It relates `s` processed to a slot `middle` to the state after a block at or after `middle`.
    (fromPrefix : ∀ {s mid t : BeaconState preset fork} {middle : Slot}
      {engine : ExecutionEngine preset fork} {signed : SignedBeaconBlock preset fork},
      processSlots config checks s middle = .ok mid → middle ≤ signed.message.slot →
      stateTransition config checks engine s signed true = .ok t → R mid t)
    -- The slot of the anchor block is at most the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The store is built from the anchor with one setting `checks` of the signature checks.
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock store)
    {checkpoint : Checkpoint} {root : Root} {block : BeaconBlock preset fork} {start : Slot}
    {base state : BeaconState preset fork}
    -- The checkpoint block of `root` at the epoch of `checkpoint` is the root of `checkpoint`.
    (target : store.getCheckpointBlock root checkpoint.epoch = .ok checkpoint.root)
    -- The store holds `block` at `root`.
    (found : store.blocks[root]? = some block)
    -- The start slot of the epoch of `checkpoint` is `start`.
    (startOk : computeStartSlotAtEpoch preset checkpoint.epoch = .ok start)
    -- The block is at or after `start`.
    (atOrAfter : start ≤ block.slot)
    -- The store holds the state `base` at the root of `checkpoint`.
    (baseFound : store.blockStates[checkpoint.root]? = some base)
    -- The store holds `state` at `root`.
    (stateFound : store.blockStates[root]? = some state) :
    -- The lookahead of `base` to `start` gives a state `boundary`.
    ∃ boundary, lookaheadState config checks base start = .ok boundary ∧
      -- The relation holds from `boundary` to `state`.
      R boundary state := by
  simp only [Store.getCheckpointBlock, bind_ok_iff, mapError_ok_iff, pure, Except.pure,
    Except.ok.injEq] at target
  obtain ⟨start', startOk', node, walk, rooted⟩ := target
  rw [startOk, Except.ok.injEq] at startOk'
  subst startOk'
  exact reached.relation_of_walkPrefix R refl trans edge fromPrefix anchorSlot walk
    (fun _ after => UInt64.le_of_lt after) found atOrAfter (rooted ▸ baseFound) stateFound

/-- Construct the actual checkpoint prefix and compose a relation through its descendants. -/
theorem Store.ForwardReachableWith.relation_of_checkpointPrefix {checks : SignatureChecks}
    -- A relation between two states.
    (R : BeaconState preset fork → BeaconState preset fork → Prop)
    -- The relation is reflexive.
    (refl : ∀ s, R s s)
    -- The relation is transitive.
    (trans : ∀ {s m t}, R s m → R m t → R s t)
    -- It relates each state to the state after a block, run with any setting of the checks.
    (edge : ∀ {s t : BeaconState preset fork} {checks' : SignatureChecks}
      {engine : ExecutionEngine preset fork} {signed : SignedBeaconBlock preset fork},
      stateTransition config checks' engine s signed true = .ok t → R s t)
    -- It relates `s` processed to a slot `middle` to the state after a block at or after `middle`.
    (fromPrefix : ∀ {s mid t : BeaconState preset fork} {middle : Slot}
      {engine : ExecutionEngine preset fork} {signed : SignedBeaconBlock preset fork},
      processSlots config checks s middle = .ok mid → middle ≤ signed.message.slot →
      stateTransition config checks engine s signed true = .ok t → R mid t)
    -- The slot of the anchor block is at most the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The store is built from the anchor with one setting `checks` of the signature checks.
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock store)
    {checkpoint : Checkpoint} {root : Root} {block : BeaconBlock preset fork} {start : Slot}
    {base state : BeaconState preset fork}
    -- The checkpoint block of `root` at the epoch of `checkpoint` is the root of `checkpoint`.
    (target : store.getCheckpointBlock root checkpoint.epoch = .ok checkpoint.root)
    -- The store holds `block` at `root`.
    (found : store.blocks[root]? = some block)
    -- The start slot of the epoch of `checkpoint` is `start`.
    (startOk : computeStartSlotAtEpoch preset checkpoint.epoch = .ok start)
    -- The block is at or after `start`.
    (atOrAfter : start ≤ block.slot)
    -- The store holds the state `base` at the root of `checkpoint`.
    (baseFound : store.blockStates[checkpoint.root]? = some base)
    -- The store holds `state` at `root`.
    (stateFound : store.blockStates[root]? = some state) :
    -- The lookahead of `base` to `start` gives a state `boundary`.
    ∃ boundary, lookaheadState config checks base start = .ok boundary ∧
      -- The relation holds from `boundary` to `state`.
      R boundary state :=
  reached.relation_of_checkpointPrefix_with R refl trans (fun ok => edge ok) fromPrefix
    anchorSlot target found startOk atOrAfter baseFound stateFound

/-- A held block's state, perhaps after empty slots, runs on from the state of its dependent root.

The boundary is the state of the dependent block, advanced to the lookahead start if it is earlier.

So two blocks with one dependent root run on from one state. -/
theorem Store.ForwardReachableWith.relation_of_dependentRoot {checks : SignatureChecks}
    -- A relation between two states.
    (R : BeaconState preset fork → BeaconState preset fork → Prop)
    -- The relation is reflexive.
    (refl : ∀ s, R s s)
    -- The relation is transitive.
    (trans : ∀ {s m t}, R s m → R m t → R s t)
    -- It holds across the processing of slots up to any slot.
    (slots : ∀ {s t : BeaconState preset fork} {slot : Slot},
      processSlots config checks s slot = .ok t → R s t)
    -- It holds across the processing of any block.
    (blocks : ∀ {s t : BeaconState preset fork} {engine : ExecutionEngine preset fork}
      {b : BeaconBlock preset fork}, processBlock config checks engine s b = .ok t → R s t)
    -- The slot of the anchor block is at most the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The store is built from the anchor with one setting `checks` of the signature checks.
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock store)
    {root dependent : Root} {epoch : Epoch} {start slot : Slot}
    {base held state : BeaconState preset fork}
    -- The chain of the block `root` has the dependent root `dependent` for the epoch.
    (dependentOk : store.getShufflingDependentRoot root epoch = .ok dependent)
    -- The lookahead of the epoch starts at the slot `start`.
    (startOk : computeShufflingLookaheadStartSlot preset epoch = .ok start)
    -- The store holds the state `base` at the root `dependent`.
    (baseFound : store.blockStates[dependent]? = some base)
    -- The store holds the state `held` at the root `root`.
    (found : store.blockStates[root]? = some held)
    -- The lookahead of `held` to the slot `slot` gives `state`.
    (run : lookaheadState config checks held slot = .ok state)
    -- That state is at or after `start`.
    (late : start ≤ state.slot) :
    -- The lookahead of `base` to `start` gives a state `boundary`.
    ∃ boundary, lookaheadState config checks base start = .ok boundary ∧
      -- The relation holds from `boundary` to `state`.
      R boundary state := by
  have onward : R held state := by
    rcases lookaheadState_eq_ok_iff.mp run with ⟨-, slotsOk⟩ | ⟨-, rfl⟩
    · exact slots slotsOk
    · exact refl _
  simp only [Store.getShufflingDependentRoot, computeShufflingDependentSlot, startOk, bind,
    Except.bind, pure, Except.pure, Except.mapError] at dependentOk
  obtain ⟨node, walk, rooted⟩ := map_ok_iff.mp dependentOk
  subst rooted
  -- The dependent slot is the slot before `start`, or 0 when `start` is 0.
  have lastNat := Uint64.toNat_saturatingSub start 1
  rw [UInt64.toNat_one] at lastNat
  have adjacent : ∀ s, Uint64.saturatingSub start 1 < s → start ≤ s := fun s after => by
    have := UInt64.lt_iff_toNat_lt.mp after
    exact UInt64.le_iff_toNat_le.mpr (by omega)
  obtain ⟨block, blockFound⟩ := reached.reachable.known_of_blockState found
  by_cases atOrAfter : start ≤ block.slot
  · obtain ⟨boundary, boundaryOk, related⟩ := reached.relation_of_walkPrefix R refl trans
      (fun ok => by
        obtain ⟨steps, rfl⟩ := stateTransition_steps ok
        exact trans (slots steps.advancedOk) (blocks steps.block.processedOk))
      (fun midOk atOrAfter ok => relation_of_processSlots_of_stateTransition R trans slots blocks
        midOk atOrAfter ok)
      anchorSlot walk adjacent blockFound atOrAfter baseFound found
    exact ⟨boundary, boundaryOk, trans related onward⟩
  -- A block before `start` is its own dependent block, and empty slots lead on from it.
  have early : block.slot ≤ Uint64.saturatingSub start 1 :=
    UInt64.not_lt.mp fun after => atOrAfter (adjacent _ after)
  rw [Store.getAncestor_of_le (node := { root }) blockFound early, Except.ok.injEq] at walk
  subst walk
  rw [found, Option.some.injEq] at baseFound
  subst baseFound
  by_cases below : held.slot < start
  swap
  · exact ⟨held, lookaheadState_eq_ok_iff.mpr (.inr ⟨UInt64.not_lt.mp below, rfl⟩), onward⟩
  rcases lookaheadState_eq_ok_iff.mp run with ⟨-, slotsOk⟩ | ⟨-, rfl⟩
  swap
  · exact absurd late (UInt64.not_le.mpr below)
  rw [(processSlots_slot slotsOk).2] at late
  rcases UInt64.lt_or_eq_of_le late with before | same
  · obtain ⟨boundary, prefixOk, restOk⟩ := processSlots_split below before slotsOk
    exact ⟨boundary, lookaheadState_eq_ok_iff.mpr (.inl ⟨below, prefixOk⟩), slots restOk⟩
  · subst same
    exact ⟨state, lookaheadState_eq_ok_iff.mpr (.inl ⟨below, slotsOk⟩), refl _⟩

/-- Compose a relation from a checkpoint's actual slot prefix through its descendant blocks. -/
theorem Store.ForwardReachableWith.relation_of_checkpointState {checks : SignatureChecks}
    -- A relation between two states.
    (R : BeaconState preset fork → BeaconState preset fork → Prop)
    -- The relation is reflexive.
    (refl : ∀ s, R s s)
    -- The relation is transitive.
    (trans : ∀ {s m t}, R s m → R m t → R s t)
    -- It relates each state to the state after a block, run with any setting of the checks.
    (edge : ∀ {s t : BeaconState preset fork} {checks' : SignatureChecks}
      {engine : ExecutionEngine preset fork} {signed : SignedBeaconBlock preset fork},
      stateTransition config checks' engine s signed true = .ok t → R s t)
    -- It relates `s` processed to a slot `middle` to the state after a block at or after `middle`.
    (fromPrefix : ∀ {s mid t : BeaconState preset fork} {middle : Slot}
      {engine : ExecutionEngine preset fork} {signed : SignedBeaconBlock preset fork},
      processSlots config checks s middle = .ok mid → middle ≤ signed.message.slot →
      stateTransition config checks engine s signed true = .ok t → R mid t)
    -- The slot of the anchor block is at most the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The store is built from the anchor with one setting `checks` of the signature checks.
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock store)
    {checkpoint : Checkpoint} {root : Root} {block : BeaconBlock preset fork} {start : Slot}
    {checkpointState state : BeaconState preset fork}
    -- The checkpoint block of `root` at the epoch of `checkpoint` is the root of `checkpoint`.
    (target : store.getCheckpointBlock root checkpoint.epoch = .ok checkpoint.root)
    -- The store holds `block` at `root`.
    (found : store.blocks[root]? = some block)
    -- The start slot of the epoch of `checkpoint` is `start`.
    (startOk : computeStartSlotAtEpoch preset checkpoint.epoch = .ok start)
    -- The block is at or after `start`.
    (atOrAfter : start ≤ block.slot)
    -- The store caches `checkpointState` as the state of `checkpoint`.
    (checkpointFound : store.checkpointStates[checkpoint]? = some checkpointState)
    -- The store holds `state` at `root`.
    (stateFound : store.blockStates[root]? = some state) :
    -- The relation holds from `checkpointState` to `state`.
    R checkpointState state := by
  obtain ⟨base, start', baseFound, startOk', fromBlock⟩ :=
    reached.checkpointStatesFromBlocks checkpointFound
  rw [startOk, Except.ok.injEq] at startOk'
  subst startOk'
  obtain ⟨boundary, prefixOk, related⟩ := reached.relation_of_checkpointPrefix R refl trans edge
    fromPrefix anchorSlot target found startOk atOrAfter baseFound stateFound
  have cached : lookaheadState config checks base start = .ok checkpointState := by
    rcases fromBlock with ⟨le, rfl⟩ | ⟨below, checks', rfl, slotsOk⟩
    · exact lookaheadState_eq_ok_iff.mpr (.inr ⟨le, rfl⟩)
    · exact lookaheadState_eq_ok_iff.mpr (.inl ⟨below, slotsOk⟩)
  exact (Except.ok.inj (prefixOk.symm.trans cached)) ▸ related

/-- In a store built with one setting of the checks, a checkpoint state runs on to a block state. -/
theorem Store.ForwardReachableWith.runKept_of_checkpointState {checks : SignatureChecks}
    -- The slot of the anchor block is at most the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The store is built from the anchor with one setting `checks` of the signature checks.
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock store)
    {checkpoint : Checkpoint} {root : Root} {block : BeaconBlock preset fork} {start : Slot}
    {checkpointState state : BeaconState preset fork}
    -- The checkpoint block of `root` at the epoch of `checkpoint` is the root of `checkpoint`.
    (target : store.getCheckpointBlock root checkpoint.epoch = .ok checkpoint.root)
    -- The store holds `block` at `root`.
    (found : store.blocks[root]? = some block)
    -- The start slot of the epoch of `checkpoint` is `start`.
    (startOk : computeStartSlotAtEpoch preset checkpoint.epoch = .ok start)
    -- The block is at or after `start`.
    (atOrAfter : start ≤ block.slot)
    -- The store caches `checkpointState` as the state of `checkpoint`.
    (checkpointFound : store.checkpointStates[checkpoint]? = some checkpointState)
    -- The store holds `state` at `root`.
    (stateFound : store.blockStates[root]? = some state) :
    -- The state `state` can follow `checkpointState` by slots and blocks.
    RunKept checkpointState state :=
  reached.relation_of_checkpointState RunKept RunKept.refl (fun one two => one.trans two)
    (fun ok => runKept_stateTransition ok)
    (fun slots bound ok => runKept_of_processSlots_of_stateTransition slots bound ok)
    anchorSlot target found startOk atOrAfter checkpointFound stateFound

/-- Two growth bounds in a row, each over a span of epochs, give one over the whole span. -/
private theorem growth_trans {a b c ea eb ec perEpoch : ℕ} (first : ea ≤ eb) (second : eb ≤ ec)
    (one : b ≤ a + perEpoch * (eb - ea)) (two : c ≤ b + (ec - eb) * perEpoch) :
    c ≤ a + perEpoch * (ec - ea) := by
  have split : perEpoch * (ec - ea) = perEpoch * (eb - ea) + (ec - eb) * perEpoch := by
    rw [Nat.mul_comm (ec - eb), ← Nat.mul_add]
    congr 1
    omega
  omega

/-- A relation kept by slots and blocks links the boundary state to the advanced block state. -/
theorem Store.ForwardReachableWith.relation_of_checkpointLookahead {checks : SignatureChecks}
    -- A relation `R` between two beacon states.
    (R : BeaconState preset fork → BeaconState preset fork → Prop)
    -- The relation `R` is reflexive.
    (refl : ∀ s, R s s)
    -- The relation `R` is transitive.
    (trans : ∀ {s m t}, R s m → R m t → R s t)
    -- Each state transition that checks the state root relates its input to its output.
    (edge : ∀ {s t : BeaconState preset fork} {checks' : SignatureChecks}
      {engine : ExecutionEngine preset fork} {signed : SignedBeaconBlock preset fork},
      stateTransition config checks' engine s signed true = .ok t → R s t)
    -- Slots processed to at most the block's slot give a state related to the transition's output.
    (fromPrefix : ∀ {s mid t : BeaconState preset fork} {middle : Slot}
      {engine : ExecutionEngine preset fork} {signed : SignedBeaconBlock preset fork},
      processSlots config checks s middle = .ok mid → middle ≤ signed.message.slot →
      stateTransition config checks engine s signed true = .ok t → R mid t)
    -- Each run of slot processing relates its input to its output.
    (slots : ∀ {s t : BeaconState preset fork} {slot : Slot},
      processSlots config checks s slot = .ok t → R s t)
    -- The anchor block is at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The handlers build the store from the anchor with one setting of the signature checks.
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock store)
    {checkpoint : Checkpoint} {root : Root} {block : BeaconBlock preset fork}
    {start target : Slot} {base source after : BeaconState preset fork}
    -- In the chain of `root`, the checkpoint block of the checkpoint epoch is the checkpoint root.
    (walk : store.getCheckpointBlock root checkpoint.epoch = .ok checkpoint.root)
    -- The store holds the block `block` at `root`.
    (found : store.blocks[root]? = some block)
    -- The checkpoint epoch starts at the slot `start`.
    (startOk : computeStartSlotAtEpoch preset checkpoint.epoch = .ok start)
    -- That start is at most the later of the block's slot and `target`.
    (bound : start ≤ max block.slot target)
    -- The store holds the state `base` at the checkpoint root.
    (baseFound : store.blockStates[checkpoint.root]? = some base)
    -- The store holds the state `source` at `root`.
    (sourceFound : store.blockStates[root]? = some source)
    -- The lookahead of `source` at `target` is the state `after`.
    (advanced : lookaheadState config checks source target = .ok after) :
    -- The lookahead of `base` at the start is a state `boundary`.
    ∃ boundary, lookaheadState config checks base start = .ok boundary ∧
      -- The relation `R` holds from `boundary` to `after`.
      R boundary after := by
  -- Either the first later block or the lookahead itself supplies the slots up to the boundary.
  by_cases atBlock : start ≤ block.slot
  · obtain ⟨boundary, boundaryOk, related⟩ := reached.relation_of_checkpointPrefix R refl trans
      edge fromPrefix anchorSlot walk found startOk atBlock baseFound sourceFound
    refine ⟨boundary, boundaryOk, trans related ?_⟩
    rcases lookaheadState_eq_ok_iff.mp advanced with ⟨-, advanced⟩ | ⟨-, rfl⟩
    · exact slots advanced
    · exact refl _
  have below : block.slot < start := UInt64.not_le.mp atBlock
  have rootEq : root = checkpoint.root := by
    simpa [Store.getCheckpointBlock, startOk, Except.mapError,
      Store.getAncestor_of_le (node := ⟨root, .pending⟩) found (UInt64.le_of_lt below),
      bind, Except.bind,
      pure, Except.pure] using walk
  rw [rootEq, baseFound, Option.some.injEq] at sourceFound
  subst source
  have targetBound : start ≤ target := by
    have := UInt64.le_iff_toNat_le.mp bound
    have := UInt64.lt_iff_toNat_lt.mp below
    simp only [UInt64.toNat_max] at *
    exact UInt64.le_iff_toNat_le.mpr (by omega)
  by_cases before : base.slot < start
  · have advancing : base.slot < target := UInt64.lt_of_lt_of_le before targetBound
    have slotsOk : processSlots config checks base target = .ok after := by
      rcases lookaheadState_eq_ok_iff.mp advanced with ⟨-, slotsOk⟩ | ⟨late, -⟩
      · exact slotsOk
      · exact absurd advancing (UInt64.not_lt.mpr late)
    rcases UInt64.lt_or_eq_of_le targetBound with strict | rfl
    · obtain ⟨boundary, boundaryOk, rest⟩ := processSlots_split before strict slotsOk
      exact ⟨boundary, lookaheadState_eq_ok_iff.mpr (.inl ⟨before, boundaryOk⟩), slots rest⟩
    · exact ⟨after, advanced, refl _⟩
  · refine ⟨base, lookaheadState_eq_ok_iff.mpr (.inr ⟨UInt64.not_lt.mp before, rfl⟩), ?_⟩
    rcases lookaheadState_eq_ok_iff.mp advanced with ⟨-, advanced⟩ | ⟨-, rfl⟩
    · exact slots advanced
    · exact refl _

/-- From Gloas, the registry of a reachable store grows only by its epochs of pending deposits. -/
theorem Store.Reachable.validators_size_le_of_gloas
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The store is reachable from the anchor state and block.
    (reachable : Store.Reachable config anchorState anchorBlock store) :
    -- Each block state that the store holds is bounded as below.
    (∀ (root : Root) (state : BeaconState preset fork), store.blockStates[root]? = some state →
      -- Its registry exceeds the anchor's by at most one epoch of pending deposits per epoch since.
      state.validators.data.size ≤ anchorState.validators.data.size +
        preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat *
          ((getCurrentEpoch state).toNat - (getCurrentEpoch anchorState).toNat)) ∧
    -- Each checkpoint state that the store caches is bounded as below.
    (∀ (checkpoint : Checkpoint) (state : BeaconState preset fork),
      store.checkpointStates[checkpoint]? = some state →
      -- Its registry exceeds the anchor's by at most one epoch of pending deposits per epoch since.
      state.validators.data.size ≤ anchorState.validators.data.size +
        preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat *
          ((getCurrentEpoch state).toNat - (getCurrentEpoch anchorState).toNat)) := by
  -- Each held state is at or after the anchor's epoch, and the bound passes along each block.
  have blocks : ∀ (root : Root) (state : BeaconState preset fork),
      store.blockStates[root]? = some state →
      (getCurrentEpoch anchorState).toNat ≤ (getCurrentEpoch state).toNat ∧
        state.validators.data.size ≤ anchorState.validators.data.size +
          preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat *
            ((getCurrentEpoch state).toNat - (getCurrentEpoch anchorState).toNat) := by
    intro root state held
    refine reachable.blockState_induction reachable.blockStatesFromParents
      (fun _ state => (getCurrentEpoch anchorState).toNat ≤ (getCurrentEpoch state).toNat ∧
        state.validators.data.size ≤ anchorState.validators.data.size +
          preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat *
            ((getCurrentEpoch state).toNat - (getCurrentEpoch anchorState).toNat))
      (fun _ _ => ⟨Nat.le_refl _, by simp⟩) ?_ held
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ transitioned ⟨first, one⟩
    obtain ⟨second, two⟩ := stateTransition_validators_size_le gloas transitioned
    exact ⟨first.trans second, growth_trans first second one two⟩
  refine ⟨fun root state held => (blocks root state held).2, ?_⟩
  -- A checkpoint state is a held block state, or that state with its slots processed.
  intro checkpoint state found
  obtain ⟨base, start, baseHeld, -, kept⟩ := reachable.checkpointStatesFromBlocks found
  obtain ⟨first, one⟩ := blocks _ base baseHeld
  rcases kept with ⟨-, rfl⟩ | ⟨-, checks, -, slots⟩
  · exact one
  · obtain ⟨second, two⟩ := processSlots_validators_size_le slots
    exact growth_trans first second one two

/-- An assumption on the anchor and the horizon: the anchor's registry leaves room in the limit.

The room covers one epoch of pending deposits for each epoch from the anchor to the horizon.

From Gloas the type of the registry does not bound it.

With it, each held registry fits within the limit through the horizon. -/
def AnchorRegistryRoom (preset : Preset) (anchorState : BeaconState preset fork)
    (horizon : Epoch) : Prop :=
  anchorState.validators.data.size + preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat *
      (horizon.toNat - (getCurrentEpoch anchorState).toNat) ≤
    preset.VALIDATOR_REGISTRY_LIMIT.toNat

/-- An assumption on a state and a horizon: its validators leave room under the registry limit.

The state is meant as the first state of a run, but any state fits.

The room covers one epoch of pending deposits for each epoch up to the horizon.

It also covers `MAX_DEPOSITS` for each slot from slot zero to the end of the horizon's epoch. -/
def GenesisRegistryRoom {first : Fork} (preset : Preset) (genesis : BeaconState preset first)
    (horizon : ℕ) : Prop :=
  genesis.validators.data.size + preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat * horizon +
      preset.MAX_DEPOSITS.toNat * ((horizon + 1) * preset.SLOTS_PER_EPOCH.toNat) ≤
    preset.VALIDATOR_REGISTRY_LIMIT.toNat

/-- The anchor's registry room follows from the room of the first state of a run to the anchor. -/
theorem anchorRegistryRoom_of_run {checks : SignatureChecks} {g : ForkedBeaconState preset}
    -- A run with the setting `checks` goes from the state of `g` to the anchor state.
    {anchorState : BeaconState preset fork} (pre : Run config checks g ⟨fork, anchorState⟩)
    -- An epoch has at least one slot, and the horizon is a natural number.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) {horizon : ℕ}
    -- The anchor's epoch is at most the horizon.
    (anchorInHorizon : (getCurrentEpoch anchorState).toNat ≤ horizon)
    -- The first state of the run leaves room under the registry limit through the horizon.
    (room : GenesisRegistryRoom preset g.state horizon) :
    -- The anchor's registry plus the pending deposit cap per epoch to the horizon fits the limit.
    anchorState.validators.data.size + preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat *
        (horizon - (getCurrentEpoch anchorState).toNat) ≤
      preset.VALIDATOR_REGISTRY_LIMIT.toNat := by
  have grown := validators_le_of_chainSteps pre.chainSteps
  dsimp only at grown
  -- The anchor's slot is before the end of the horizon's epoch.
  have slot : anchorState.slot.toNat < ((getCurrentEpoch anchorState).toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat := by
    rw [getCurrentEpoch_toNat]
    exact Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) positive
  have slots := Nat.mul_le_mul_left preset.MAX_DEPOSITS.toNat
    (Nat.le_trans (Nat.sub_le anchorState.slot.toNat g.state.latestBlockHeader.slot.toNat)
      (Nat.le_trans (Nat.le_of_lt slot)
        (Nat.mul_le_mul_right _ (Nat.add_le_add_right anchorInHorizon 1))))
  have pending : ((getCurrentEpoch anchorState).toNat - (getCurrentEpoch g.state).toNat) *
        preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat +
      preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat *
        (horizon - (getCurrentEpoch anchorState).toNat) ≤
      preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat * horizon := by
    rw [Nat.mul_comm, ← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  unfold GenesisRegistryRoom at room
  rw [Nat.mul_comm (anchorState.slot.toNat - _)] at grown
  omega

/-- On mainnet, the room of a run's first state reads only its registry and the horizon.

An epoch adds at most 16 validators of pending deposits and 32 blocks of 16 deposits each.

The extra 512 is the blocks of the horizon's own epoch.

The Phase 0 beacon chain specification sets 32 slots, §Presets, Time parameters.

It sets 16 deposits a block, §Presets, Max operations per block.

The Electra beacon chain specification sets 16 pending deposits an epoch.

It does so in §Presets, Pending deposits processing. -/
theorem genesisRegistryRoom_mainnet_iff {first : Fork}
    {genesis : BeaconState Preset.mainnet first} {horizon : ℕ} :
    GenesisRegistryRoom Preset.mainnet genesis horizon ↔
      genesis.validators.data.size + 528 * horizon + 512 ≤ 2 ^ 40 := by
  unfold GenesisRegistryRoom
  have pending : Preset.mainnet.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat = 16 := by decide
  have deposits : Preset.mainnet.MAX_DEPOSITS.toNat = 16 := by decide
  have slots : Preset.mainnet.SLOTS_PER_EPOCH.toNat = 32 := by decide
  have limit : Preset.mainnet.VALIDATOR_REGISTRY_LIMIT.toNat = 2 ^ 40 := by decide
  simp only [pending, deposits, slots, limit]
  omega

/-- On mainnet, a state with at most `2^20` validators leaves room for horizons up to 2082406399.

That is about 25,000 years at 12-second slots.

The Phase 0 beacon chain specification sets 32 slots an epoch, §Presets, Time parameters.

It sets slots of 12000 ms, §Configs, Time parameters. -/
theorem genesisRegistryRoom_mainnet {first : Fork} {genesis : BeaconState Preset.mainnet first}
    (small : genesis.validators.data.size ≤ 2 ^ 20) {horizon : ℕ}
    (inHorizon : horizon ≤ 2082406399) : GenesisRegistryRoom Preset.mainnet genesis horizon :=
  genesisRegistryRoom_mainnet_iff.mpr (by omega)

/-- Every held block state of a store has its registry within the limit of the preset. -/
def HeldRegistriesWithinLimit (store : Store preset fork) : Prop :=
  ∀ (root : Root) (state : BeaconState preset fork),
    store.blockStates[root]? = some state → state.RegistryWithinLimit

/-- A registry fits within the limit when the anchor's room covers its growth.

Its state is at an epoch within the horizon.

Its size is at most the anchor's plus a growth term.

That term allows the preset's most pending deposits per epoch, for each epoch since the anchor. -/
theorem registryWithinLimit_of_anchorRoom {anchor state : BeaconState preset fork}
    {horizon : Epoch}
    (size : state.validators.data.size ≤ anchor.validators.data.size +
      preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat *
        ((getCurrentEpoch state).toNat - (getCurrentEpoch anchor).toNat))
    (inHorizon : getCurrentEpoch state ≤ horizon)
    (room : AnchorRegistryRoom preset anchor horizon) : state.RegistryWithinLimit := by
  have epochs := UInt64.le_iff_toNat_le.mp inHorizon
  have more : preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat *
      ((getCurrentEpoch state).toNat - (getCurrentEpoch anchor).toNat) ≤
      preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat *
        (horizon.toNat - (getCurrentEpoch anchor).toNat) :=
    Nat.mul_le_mul_left _ (by omega)
  unfold AnchorRegistryRoom at room
  show state.validators.data.size ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat
  omega

/-- From Gloas, a step that keeps the fork adds at most one epoch of pending deposits per epoch.

Such a step is a chain step, whose bound applies. -/
private theorem step_validators_size_le_of_gloas {checks : SignatureChecks}
    {m y : ForkedBeaconState preset}
    (step : Step config checks m y) (gloas : .glamsterdam ≤ m.fork) (same : y.fork ≤ m.fork) :
    (getCurrentEpoch m.state).toNat ≤ (getCurrentEpoch y.state).toNat ∧
      y.state.validators.data.size ≤ m.state.validators.data.size +
        ((getCurrentEpoch y.state).toNat - (getCurrentEpoch m.state).toNat) *
          preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat := by
  have chain := step.chainStep
  obtain ⟨_, _⟩ := m
  obtain ⟨_, _⟩ := y
  -- The fork never moves back, so both ends are at the same fork.
  obtain rfl := Fork.ctorIdx_injective (Nat.le_antisymm same chain.fork_le)
  exact ChainStep.validators_size_le_of_gloas gloas chain

/-- From Gloas, a run that keeps its fork adds at most one epoch of pending deposits per epoch. -/
theorem run_validators_size_le_of_gloas {checks : SignatureChecks}
    {x : ForkedBeaconState preset} (gloas : .glamsterdam ≤ x.fork) :
    ∀ {y : ForkedBeaconState preset}, Run config checks x y → y.fork ≤ x.fork →
      (getCurrentEpoch x.state).toNat ≤ (getCurrentEpoch y.state).toNat ∧
        y.state.validators.data.size ≤ x.state.validators.data.size +
          preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat *
            ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat) := by
  intro y run same
  induction run with
  | nil => simp
  | snoc pre step more =>
    -- The fork never moves back, so the middle state is at the fork of both ends.
    have low := fork_le_of_chainSteps pre.chainSteps
    have high := step.chainStep.fork_le
    obtain ⟨first, one⟩ := more (Nat.le_trans high same)
    obtain ⟨second, two⟩ :=
      step_validators_size_le_of_gloas step (Nat.le_trans gloas low) (Nat.le_trans same low)
    exact ⟨first.trans second, growth_trans first second one two⟩

/-- From Gloas, a run from the anchor that ends within the horizon ends within the limit.

The run keeps the anchor's fork.

The anchor's registry must leave room for the pending deposits of each epoch up to the horizon.

Before Gloas the type of the registry bounds it. -/
theorem Run.registryWithinLimit_of_room {checks : SignatureChecks}
    {last : BeaconState preset fork}
    (tail : Run config checks ⟨fork, anchorState⟩ ⟨fork, last⟩) {horizon : Epoch}
    (inHorizon : getCurrentEpoch last ≤ horizon)
    (room : .glamsterdam ≤ fork → AnchorRegistryRoom preset anchorState horizon) :
    last.RegistryWithinLimit := by
  by_cases gloas : .glamsterdam ≤ fork
  · have size := (run_validators_size_le_of_gloas (x := ⟨fork, anchorState⟩) gloas tail
      (Nat.le_refl _)).2
    exact registryWithinLimit_of_anchorRoom size inHorizon (room gloas)
  · exact BeaconState.registryWithinLimit_of_lt (Nat.lt_of_not_le gloas) last

/-! ## Proposer slashings during the attester slashing pause

EIP-8560 at ac34b0a5761332f33805f910d6aab52ccc495954, §Activation and End, §Blocks.

The pause leaves proposer slashings in place (§Other Operations).
-/

/-- A held block other than the anchor passed the slashing check when it entered the store. -/
theorem Store.Reachable.attesterSlashingsAllowed_of_ne_anchor
    (reachable : Store.Reachable config anchorState anchorBlock store)
    {root : Root} {block : BeaconBlock preset fork}
    (found : store.blocks[root]? = some block) (other : block ≠ anchorBlock) :
    attesterSlashingsAllowed config block = true := by
  refine (Store.ReachableRules.of_maps (P := fun s : Store preset fork => ∀ {root : Root}
    {block : BeaconBlock preset fork}, s.blocks[root]? = some block → block ≠ anchorBlock →
      attesterSlashingsAllowed config block = true) ?_ ?_ ?_).reachable reachable found other
  · intro _ made root block found other
    obtain ⟨r, -, blocks, -⟩ := getForkchoiceStore_maps made
    rw [blocks, getElem?_insert_root] at found
    split at found
    · exact absurd (Option.some.inj found).symm other
    · simp at found
  · intro _ _ _ _ signed _ _ ih added root block found other
    -- A known root bypasses validation but leaves every stored block unchanged.
    rcases Store.onBlock_cases added with rfl | ⟨_, -, -, -, ⟨run⟩⟩
    · exact ih found other
    rw [run.blocks, getElem?_insert_root] at found
    split at found
    · cases Option.some.inj found
      exact Store.validateOnBlock_attesterSlashingsAllowed run.validOk
    · exact ih found other
  · exact fun ih blocks _ _ _ found => ih (blocks ▸ found)

/-- The root walk lists the traversed blocks in forward order and omits the ancestor. -/
private theorem Store.ReachableWithInvalidPayloads.newlySlashed_walk
    -- The anchor block is no later than its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The handlers may remove invalid payloads between imports.
    (reachable : Store.ReachableWithInvalidPayloads config anchorState anchorBlock store)
    -- The fork is Fulu or later.
    (fulu : .fusaka ≤ fork)
    {node ancestor : ForkChoiceNode} {slot : Slot} {s t : BeaconState preset fork}
    -- Each slot strictly above the cutoff lies in the pause.
    (paused : ∀ k, slot < k →
      config.ATTESTER_SLASHINGS_DISABLED_EPOCH ≤ computeEpochAtSlot preset k)
    -- The walk back to the cutoff reaches this ancestor.
    (walk : store.getAncestor node slot = .ok ancestor)
    -- The store holds the state of the node.
    (tip : store.blockStates[node.root]? = some t)
    -- The store holds the state of the ancestor.
    (start : store.blockStates[ancestor.root]? = some s) :
    -- The root walk carries its accumulator only when it takes a step.
    ∃ roots blocks, (∀ acc, store.getAncestorRoots node.root ancestor.root acc =
        .ok (roots ++ if node.root = ancestor.root then [] else acc)) ∧
      -- Each root reads its stored block.
      roots.mapM store.block = .ok blocks ∧
      -- Admission excluded every attester slashing on the walk.
      (∀ b ∈ blocks, b.body.attesterSlashings.data.isEmpty = true) ∧
      -- The proposer slashings account for all new flags.
      NewlySlashed s t (blocks.flatMap BeaconBlock.proposerSlashingIndices) := by
  induction walk using Store.getAncestor_ok_induction generalizing t with
  | stop node block found le =>
    rw [tip, Option.some.injEq] at start
    subst t
    refine ⟨[], [], ?_, rfl, by simp, .refl _⟩
    intro acc
    simp [Store.getAncestorRoots_self found]
  | step node ancestor block parent found above parentFound lower walk ih =>
    have different : block ≠ anchorBlock := by
      rintro rfl
      have le := (reachable.anchor_of_known anchorSlot parentFound).1
      exact absurd le (UInt64.not_le.mpr lower)
    obtain ⟨allowed, pre, _, _, signed, message, held, transition⟩ :=
      reachable.transition_of_ne_anchor anchorSlot found tip different
    have empty := attesterSlashings_empty_of_attesterSlashingsAllowed allowed fulu
      (paused _ (UInt64.not_le.mp above))
    obtain ⟨roots, blocks, earlier, reads, none, flags⟩ := ih held start
    refine ⟨roots ++ [node.root], blocks ++ [block], ?_, ?_, ?_, ?_⟩
    · obtain ⟨terminal, terminalFound, le⟩ := Store.getAncestor_le walk
      have high := UInt64.lt_of_le_of_lt le (UInt64.not_le.mp above)
      have ne : node.root ≠ ancestor.root := by
        intro same
        rw [same, terminalFound, Option.some.injEq] at found
        exact absurd (found ▸ le) above
      intro acc
      rw [Store.getAncestorRoots]
      generalize eq : store.blocks[node.root]? = o
      rw [found] at eq
      subst eq
      simp only [Store.block_ok_iff.mpr terminalFound, UInt64.not_le.mpr high, ne,
        bind, Except.bind, pure, Except.pure, ↓reduceIte, List.append_assoc, List.cons_append,
        List.nil_append]
      dsimp only at earlier
      by_cases stop : block.parentRoot = ancestor.root
      · -- At the terminal parent the root walk returns the accumulated children directly.
        have last := earlier []
        rw [stop, Store.getAncestorRoots_self terminalFound] at last
        have nil : roots = [] := by simpa using last.symm
        simp [stop, nil]
      · rw [ite_eq_right stop]
        generalize eq : store.blocks[block.parentRoot]? = o
        rw [parentFound] at eq
        subst eq
        simp [lower, earlier, stop]
    · simp [List.mapM_append, reads, Store.block_ok_iff.mpr found, bind, Except.bind,
        pure, Except.pure]
    · intro b mem
      rcases List.mem_append.mp mem with old | new
      · exact none b old
      · exact List.mem_singleton.mp new ▸ empty
    · subst block
      rw [List.flatMap_append, List.flatMap_singleton]
      exact flags.append (.of_stateTransition transition empty)

/-- During the pause, the surviving chain lists each newly slashed proposer once. -/
theorem Store.ReachableWithInvalidPayloads.newlySlashed_of_getAncestor
    -- The anchor block is no later than its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The handlers may remove invalid payloads between imports.
    (reachable : Store.ReachableWithInvalidPayloads config anchorState anchorBlock store)
    -- The fork is Fulu or later.
    (fulu : .fusaka ≤ fork)
    {node ancestor : ForkChoiceNode} {slot : Slot} {s t : BeaconState preset fork}
    -- The pause covers the slots after the cutoff, even if the walk ends before activation.
    (paused : ∀ k, slot < k →
      config.ATTESTER_SLASHINGS_DISABLED_EPOCH ≤ computeEpochAtSlot preset k)
    -- The walk back to the cutoff reaches this ancestor.
    (walk : store.getAncestor node slot = .ok ancestor)
    -- The store holds the state of the node.
    (tip : store.blockStates[node.root]? = some t)
    -- The store holds the state of the ancestor.
    (start : store.blockStates[ancestor.root]? = some s) :
    -- The roots run from the child of the ancestor to the node, oldest first.
    ∃ roots blocks, store.getAncestorRoots node.root ancestor.root = .ok roots ∧
      -- Reading them gives the blocks in that order.
      roots.mapM store.block = .ok blocks ∧
      -- None carries an attester slashing.
      (∀ b ∈ blocks, b.body.attesterSlashings.data.isEmpty = true) ∧
      -- Their proposer slashings list exactly the new flags without repetition.
      NewlySlashed s t (blocks.flatMap BeaconBlock.proposerSlashingIndices) := by
  obtain ⟨roots, blocks, listed, reads, empty, flags⟩ :=
    reachable.newlySlashed_walk anchorSlot fulu paused walk tip start
  exact ⟨roots, blocks, by simpa using listed [], reads, empty, flags⟩

/-- During the pause the walk's proposer slashings list the newly slashed indices, once each. -/
theorem Store.Reachable.newlySlashed_of_getAncestor
    -- The anchor block is no later than its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The handlers built the store from the anchor.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The fork is Fulu or later.
    (fulu : .fusaka ≤ fork)
    {node ancestor : ForkChoiceNode} {slot : Slot} {s t : BeaconState preset fork}
    -- The pause covers the slots after the cutoff, even if the walk ends before activation.
    (paused : ∀ k, slot < k →
      config.ATTESTER_SLASHINGS_DISABLED_EPOCH ≤ computeEpochAtSlot preset k)
    -- The walk back to the cutoff reaches this ancestor.
    (walk : store.getAncestor node slot = .ok ancestor)
    -- The store holds the state of the node.
    (tip : store.blockStates[node.root]? = some t)
    -- The store holds the state of the ancestor.
    (start : store.blockStates[ancestor.root]? = some s) :
    -- The roots run from the child of the ancestor to the node, oldest first.
    ∃ roots blocks, store.getAncestorRoots node.root ancestor.root = .ok roots ∧
      -- Reading them gives the blocks in that order.
      roots.mapM store.block = .ok blocks ∧
      -- None carries an attester slashing.
      (∀ b ∈ blocks, b.body.attesterSlashings.data.isEmpty = true) ∧
      -- Their proposer slashings list exactly the new flags without repetition.
      NewlySlashed s t (blocks.flatMap BeaconBlock.proposerSlashingIndices) :=
  reachable.reachableWithInvalidPayloads.newlySlashed_of_getAncestor anchorSlot fulu paused walk
    tip start

end EthLib.Consensus
