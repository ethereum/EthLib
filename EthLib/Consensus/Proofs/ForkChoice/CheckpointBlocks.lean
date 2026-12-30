module

public import EthLib.Consensus.Proofs.ForkChoice.BlockStates
public import EthLib.Consensus.Proofs.ForkChoice.Checkpoints
public import EthLib.Consensus.Proofs.Transition.ChainRoots
public import EthLib.Consensus.Proofs.ForkChoice.BlockRuns
import EthLib.Consensus.Proofs.Preset

/-!
# Proofs: the checkpoints of each block state name ancestors of that block

In a reachable store, the state of each known block agrees with the chain of that block.

So each checkpoint of a block state with an epoch after the anchor epoch names an ancestor.

So each checkpoint of the store is that of the anchor, or names a known block.

The one exception is an anchor state that hashes to the zero root.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz SszType

variable {preset : Preset} {fork : Fork}

/-- Justification and finalization keep the agreement of a state with a chain.

They keep the slot and the roots, and justify only a root that the state records. -/
theorem ChainRoots.of_processJustificationAndFinalization {anchor : Slot}
    {chain : Slot → Root → Prop} {state after : BeaconState preset fork}
    (holds : ChainRoots anchor chain state)
    (computed : processJustificationAndFinalization state = .ok after) :
    ChainRoots anchor chain after := by
  have slot := processJustificationAndFinalization_slot computed
  have roots := (processJustificationAndFinalization_keeps computed).2.1
  have reads := getBlockRootAtSlot_congr slot roots
  refine ⟨slot ▸ holds.above, fun index root above read =>
    holds.window index root above (by rw [← reads]; exact read), ?_⟩
  intro checkpoint mem late
  rw [slot]
  -- The previous justified and the finalized checkpoints come from the state before.
  have old : checkpoint ∈ [state.currentJustifiedCheckpoint, state.previousJustifiedCheckpoint,
      state.finalizedCheckpoint] ∨
      getBlockRoot state checkpoint.epoch = .ok checkpoint.root := by
    rcases processJustificationAndFinalization_ok computed with rfl | ⟨_, _, _, weighed⟩
    · exact .inl mem
    obtain ⟨previous, -, finalized, -⟩ := weighJustificationAndFinalization_checkpoints weighed
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
    rcases mem with rfl | rfl | rfl
    · rcases processJustificationAndFinalization_currentJustified computed with same | ⟨-, rooted⟩
      · exact .inl (.inl same)
      · exact .inr rooted
    · exact .inl (.inl previous)
    · rcases finalized with same | same | same
      · exact .inl (.inr (.inr same))
      · exact .inl (.inr (.inl same))
      · exact .inl (.inl same)
  rcases old with old | rooted
  · exact holds.checkpoints checkpoint old late
  · -- A new checkpoint names the root that the state records at its start.
    obtain ⟨start, startOk, read⟩ := getBlockRoot_ok_iff.mp rooted
    obtain ⟨fits, startEq⟩ := mulChecked_ok_iff.mp startOk
    have startIs : start = checkpoint.epoch * preset.SLOTS_PER_EPOCH :=
      UInt64.toNat_inj.mp (by rw [UInt64.toNat_mul, Nat.mod_eq_of_lt fits]; exact startEq)
    have before := UInt64.lt_iff_toNat_lt.mp (getBlockRootAtSlot_read read).1
    refine ⟨by omega, ?_⟩
    rw [← startIs]
    exact holds.window start _ (UInt64.le_iff_toNat_le.mpr (by omega)) read

namespace Store

/-- The chain of a block: at each slot, the root of its latest ancestor up to that slot. -/
def ancestorRoots (store : Store preset fork) (root : Root) (slot : Slot) (ancestor : Root) :
    Prop :=
  ∃ node, store.getAncestor { root } slot = .ok node ∧ node.root = ancestor

end Store

variable {config : Config} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {store : Store preset fork}

/-- Below the slot of a block, its chain holds the chain of its parent. -/
theorem Store.ancestorRoots_of_parent {root : Root}
    {block parent : BeaconBlock preset fork} (found : store.blocks[root]? = some block)
    (parentFound : store.blocks[block.parentRoot]? = some parent)
    (lower : parent.slot < block.slot) {slot : Slot} {ancestor : Root}
    (below : slot < block.slot) (held : store.ancestorRoots block.parentRoot slot ancestor) :
    store.ancestorRoots root slot ancestor := by
  obtain ⟨node, walk, rooted⟩ := held
  have same := Store.getAncestor_root (store := store) ⟨block.parentRoot, .pending⟩
    (parentPayloadStatus block parent) slot
  rw [walk] at same
  rw [Store.ancestorRoots, Store.getAncestor_step (node := ⟨root, .pending⟩) found
    (UInt64.not_le.mpr below) parentFound lower]
  revert same
  cases store.getAncestor ⟨block.parentRoot, parentPayloadStatus block parent⟩ slot with
  | error => simp [Functor.map, Except.map]
  | ok other =>
    intro same
    simp only [Functor.map, Except.map, Except.ok.injEq] at same
    exact ⟨other, rfl, same ▸ rooted⟩

/-- Take the slots from the slot of the parent of a block to the slot before the block.

At each of them, the chain of the block holds its parent root. -/
private theorem Store.ancestorRoots_parentRoot {root : Root}
    {block parent : BeaconBlock preset fork} (found : store.blocks[root]? = some block)
    (parentFound : store.blocks[block.parentRoot]? = some parent)
    (lower : parent.slot < block.slot) {slot : Slot} (above : parent.slot ≤ slot)
    (below : slot < block.slot) : store.ancestorRoots root slot block.parentRoot :=
  Store.ancestorRoots_of_parent found parentFound lower below
    ⟨_, Store.getAncestor_of_le parentFound above, rfl⟩

/-- In a reachable store, take a block other than the anchor, whose state hashes to the zero root.

Its latest header then has the root of that block. -/
theorem Store.Reachable.header_of_zero
    (reachable : Store.Reachable config anchorState anchorBlock store) {root : Root}
    {block : BeaconBlock preset fork} {state : BeaconState preset fork}
    (found : store.blocks[root]? = some block) (stateFound : store.blockStates[root]? = some state)
    (notAnchor : block ≠ anchorBlock)
    (zero : hashTreeRoot state = .ok (Vector.replicate 32 0)) :
    hashTreeRoot state.latestBlockHeader = .ok root := by
  obtain ⟨kept, keptFound, -, fromParent⟩ := reachable.blockStatesFromParents found
  rw [stateFound, Option.some.injEq] at keptFound
  subst keptFound
  obtain ⟨parentState, checks, engine, signed, -, message, parentFound, transition⟩ :=
    fromParent notAnchor
  obtain ⟨run, rfl⟩ := stateTransition_steps transition
  have stateRoot := Except.ok.inj ((run.block.rootOk rfl).symm.trans zero)
  obtain ⟨bodyRoot, bodyRooted, header⟩ := latestBlockHeader_processBlock run.block.processedOk
  have rooted := BeaconBlock.hashTreeRoot_header bodyRooted
  rw [header, ← stateRoot, rooted, message]
  exact reachable.root found

/-- In a reachable store, the state of each known block agrees with the chain of that block. -/
theorem Store.Reachable.chainRoots
    -- The anchor state keeps the invariant of the state transition.
    (anchor : Invariant anchorState)
    -- The anchor block must not be after the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The buffer of roots must cover two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The store is reachable from the anchor.
    (reachable : Store.Reachable config anchorState anchorBlock store) {root : Root}
    {state : BeaconState preset fork}
    -- The store holds the state `state` at `root`.
    (found : store.blockStates[root]? = some state) :
    -- The state agrees with the chain of `root`, from the slot of the anchor state on.
    ChainRoots anchorState.slot (store.ancestorRoots root) state ∨
      -- The other case is an anchor state that hashes to the zero root.
      hashTreeRoot anchorState = .ok (Vector.replicate 32 0) := by
  by_cases zeroAnchor : hashTreeRoot anchorState = .ok (Vector.replicate 32 0)
  -- An anchor state that hashes to the zero root is the one exception.
  --
  -- Its first slot then leaves the latest header of the anchor state as it was.
  · exact .inr zeroAnchor
  refine .inl ?_
  -- Strong induction on the slot of the block.
  suffices main : ∀ (n : Nat) (root : Root) (block : BeaconBlock preset fork)
      (state : BeaconState preset fork), block.slot.toNat = n →
      store.blocks[root]? = some block → store.blockStates[root]? = some state →
      ChainRoots anchorState.slot (store.ancestorRoots root) state by
    obtain ⟨block, known⟩ := reachable.known_of_blockState found
    exact main _ root block state rfl known found
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro root block state slotIs known stateFound
  obtain ⟨kept, keptFound, isAnchor, notAnchor⟩ := reachable.blockStatesFromParents known
  rw [stateFound, Option.some.injEq] at keptFound
  subst keptFound
  by_cases same : block = anchorBlock
  · rw [isAnchor same]
    -- The anchor state agrees with every chain from its own slot on.
    exact ChainRoots.of_invariant anchor _
  obtain ⟨parentState, checks, engine, signed, -, message, parentStateFound, transition⟩ :=
    notAnchor same
  obtain ⟨parent, parentKnown⟩ := reachable.known_of_blockState parentStateFound
  have parentLe :=
    Store.Reachable.slot_le_of_blockState anchorSlot reachable parentKnown parentStateFound
  obtain ⟨earlier, atSlot⟩ := stateTransition_slot transition
  rw [message] at earlier atSlot
  have lower : parent.slot < block.slot := UInt64.lt_of_le_of_lt parentLe earlier
  have parentHolds := ih parent.slot.toNat (slotIs ▸ UInt64.lt_iff_toNat_lt.mp lower) _ parent
    parentState rfl parentKnown parentStateFound
  -- The state of a new block comes from the state of its parent, which the block extends.
  refine (ChainRoots.of_stateTransition window parentHolds transition).mono ?_
  rintro slot ancestor - below (held | ⟨later, rooted | ⟨zero, rooted⟩⟩)
  · rw [atSlot] at below
    exact Store.ancestorRoots_of_parent known parentKnown lower below held
  · rw [atSlot] at below
    rw [rooted, message]
    exact Store.ancestorRoots_parentRoot known parentKnown lower
      (UInt64.le_trans parentLe later) below
  · -- A parent state that hashes to zero is not the anchor state, so its header names the parent.
    rw [atSlot] at below
    have parentNotAnchor : parent ≠ anchorBlock := by
      intro isAnchorParent
      obtain ⟨kept, keptFound, isAnchor', -⟩ := reachable.blockStatesFromParents parentKnown
      rw [parentStateFound, Option.some.injEq] at keptFound
      subst keptFound
      rw [isAnchor' isAnchorParent] at zero
      exact zeroAnchor zero
    have header :=
      Store.Reachable.header_of_zero reachable parentKnown parentStateFound parentNotAnchor zero
    rw [header] at rooted
    cases rooted
    exact Store.ancestorRoots_parentRoot known parentKnown lower
      (UInt64.le_trans parentLe later) below

/-- A state that agrees with the chain of a block from the anchor slot on names its ancestors. -/
private theorem Store.getCheckpointBlock_of_chainRoots
    -- An epoch must have at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- A block root and a state.
    {root : Root} {state : BeaconState preset fork}
    -- From the anchor slot on, the state agrees with the chain of that block.
    (holds : ChainRoots anchorState.slot (store.ancestorRoots root) state)
    {checkpoint : Checkpoint}
    -- The checkpoint is one of the three checkpoints of the state.
    (member : checkpoint ∈ [state.currentJustifiedCheckpoint, state.previousJustifiedCheckpoint,
      state.finalizedCheckpoint])
    -- Its epoch is after the epoch of the anchor state.
    (later : getCurrentEpoch anchorState < checkpoint.epoch) :
    -- Its root is the checkpoint block of that block at its epoch.
    store.getCheckpointBlock root checkpoint.epoch = .ok checkpoint.root ∧
      -- The store knows that root.
      store.blocks.contains checkpoint.root := by
  have laterNat := UInt64.lt_iff_toNat_lt.mp later
  rw [getCurrentEpoch_toNat] at laterNat
  have above : anchorState.slot.toNat <
      checkpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat :=
    Nat.lt_mul_of_div_lt laterNat positive
  obtain ⟨before, node, walk, rooted⟩ := holds.checkpoints checkpoint member above
  have fits : checkpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 := by
    have := state.slot.toNat_lt
    omega
  have start : computeStartSlotAtEpoch preset checkpoint.epoch =
      .ok (checkpoint.epoch * preset.SLOTS_PER_EPOCH) :=
    computeStartSlotAtEpoch_ok_iff.mpr ⟨fits, by rw [UInt64.toNat_mul, Nat.mod_eq_of_lt fits]⟩
  refine ⟨?_, ?_⟩
  · simp only [Store.getCheckpointBlock, start, walk, rooted, Except.mapError, bind,
      Except.bind, pure, Except.pure]
  · obtain ⟨block, found, -⟩ := Store.getAncestor_le walk
    rw [← rooted, Std.TreeMap.contains_eq_isSome_getElem?, found]
    rfl

/-- In a reachable store, a checkpoint of a block state after the anchor epoch names an ancestor. -/
theorem Store.Reachable.getCheckpointBlock_of_blockState
    -- The anchor state keeps the invariant of the state transition.
    (anchor : Invariant anchorState)
    -- The anchor block must not be after the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- An epoch must have at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The buffer of roots must cover two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The store is reachable from the anchor.
    (reachable : Store.Reachable config anchorState anchorBlock store) {root : Root}
    {state : BeaconState preset fork}
    -- The store holds the state `state` at `root`.
    (found : store.blockStates[root]? = some state)
    {checkpoint : Checkpoint}
    -- The checkpoint is one of the three of the state, or of that state after justification.
    (member : checkpoint ∈ [state.currentJustifiedCheckpoint, state.previousJustifiedCheckpoint,
        state.finalizedCheckpoint] ∨
      -- The store runs justification and finalization to pull up each new tip.
      ∃ pulled, processJustificationAndFinalization state = .ok pulled ∧
        checkpoint ∈ [pulled.currentJustifiedCheckpoint, pulled.previousJustifiedCheckpoint,
          pulled.finalizedCheckpoint])
    -- The checkpoint's epoch is after the epoch of the anchor state.
    (later : getCurrentEpoch anchorState < checkpoint.epoch) :
    -- The checkpoint root is the latest ancestor of `root` at or before its epoch's first slot.
    (store.getCheckpointBlock root checkpoint.epoch = .ok checkpoint.root ∧
        -- The store knows it.
        store.blocks.contains checkpoint.root) ∨
      -- The other case is an anchor state that hashes to the zero root.
      hashTreeRoot anchorState = .ok (Vector.replicate 32 0) := by
  rcases reachable.chainRoots anchor anchorSlot window found with holds | zero
  · rcases member with member | ⟨pulled, pulledOk, member⟩
    · exact .inl (Store.getCheckpointBlock_of_chainRoots positive holds member later)
    · exact .inl (Store.getCheckpointBlock_of_chainRoots positive
        (holds.of_processJustificationAndFinalization pulledOk) member later)
  · exact .inr zero

/-! ## The checkpoints of a store come from its block states -/

namespace Store

/-- A checkpoint that a field reads in a block state, or in that state after justification. -/
private def FromState (store : Store preset fork) (field : BeaconState preset fork → Checkpoint)
    (checkpoint : Checkpoint) : Prop :=
  ∃ (root : Root) (state : BeaconState preset fork), store.blockStates[root]? = some state ∧
    (checkpoint = field state ∨
      ∃ pulled, processJustificationAndFinalization state = .ok pulled ∧
        checkpoint = field pulled)

/-- The anchor checkpoint, or a later checkpoint that a field reads in a block state. -/
private def Traced (store : Store preset fork) (anchorState : BeaconState preset fork)
    (anchorBlock : BeaconBlock preset fork) (field : BeaconState preset fork → Checkpoint)
    (checkpoint : Checkpoint) : Prop :=
  (checkpoint.epoch = getCurrentEpoch anchorState ∧
      hashTreeRoot anchorBlock = .ok checkpoint.root) ∨
    -- Each store checkpoint besides the anchor one keeps its field from a block state.
    --
    -- That field may also come from the pull-up of that block state.
    (getCurrentEpoch anchorState < checkpoint.epoch ∧ store.FromState field checkpoint)

/-- A store whose four checkpoints are each the anchor checkpoint or come from a block state. -/
private structure Tracked (store : Store preset fork) (anchorState : BeaconState preset fork)
    (anchorBlock : BeaconBlock preset fork) : Prop where
  -- The justified checkpoint comes from the current justified checkpoint of a state.
  justified : store.Traced anchorState anchorBlock (·.currentJustifiedCheckpoint)
    store.justifiedCheckpoint
  -- The finalized checkpoint comes from the finalized checkpoint of a state.
  finalized : store.Traced anchorState anchorBlock (·.finalizedCheckpoint)
    store.finalizedCheckpoint
  -- The unrealized justified checkpoint comes from the current justified checkpoint of a state.
  unrealizedJustified : store.Traced anchorState anchorBlock (·.currentJustifiedCheckpoint)
    store.unrealizedJustifiedCheckpoint
  -- The unrealized finalized checkpoint comes from the finalized checkpoint of a state.
  unrealizedFinalized : store.Traced anchorState anchorBlock (·.finalizedCheckpoint)
    store.unrealizedFinalizedCheckpoint
  justifications : ∀ (root : Root) (checkpoint : Checkpoint),
    store.unrealizedJustifications[root]? = some checkpoint →
      -- The unrealized justification of the anchor block has the anchor epoch.
      --
      -- The anchor block then has the anchor state as its state.
      (hashTreeRoot anchorBlock = .ok root ∧ checkpoint.epoch = getCurrentEpoch anchorState ∧
          store.blockStates[root]? = some anchorState) ∨
        -- Any other is the current justified checkpoint of its block state after justification.
        hashTreeRoot anchorBlock ≠ .ok root ∧ ∃ state pulled,
          store.blockStates[root]? = some state ∧
          processJustificationAndFinalization state = .ok pulled ∧
          checkpoint = pulled.currentJustifiedCheckpoint

variable {after : Store preset fork}

/-- A checkpoint of a block state stays one when the store keeps every block state. -/
private theorem FromState.mono {field : BeaconState preset fork → Checkpoint}
    {checkpoint : Checkpoint}
    (grow : ∀ {root : Root} {state : BeaconState preset fork},
      store.blockStates[root]? = some state → after.blockStates[root]? = some state)
    (source : store.FromState field checkpoint) : after.FromState field checkpoint := by
  obtain ⟨root, state, found, member⟩ := source
  exact ⟨root, state, grow found, member⟩

/-- A traced checkpoint stays traced when the store keeps every block state. -/
private theorem Traced.mono {field : BeaconState preset fork → Checkpoint}
    {checkpoint : Checkpoint}
    (grow : ∀ {root : Root} {state : BeaconState preset fork},
      store.blockStates[root]? = some state → after.blockStates[root]? = some state)
    (traced : store.Traced anchorState anchorBlock field checkpoint) :
    after.Traced anchorState anchorBlock field checkpoint := by
  rcases traced with anchored | ⟨later, root, state, found, member⟩
  · exact .inl anchored
  · exact .inr ⟨later, root, state, grow found, member⟩

/-- A traced checkpoint is at or after the anchor epoch. -/
private theorem Traced.epoch_le {field : BeaconState preset fork → Checkpoint}
    {checkpoint : Checkpoint} (traced : store.Traced anchorState anchorBlock field checkpoint) :
    getCurrentEpoch anchorState ≤ checkpoint.epoch := by
  rcases traced with ⟨same, -⟩ | ⟨later, -⟩
  · rw [same]
    exact UInt64.le_refl _
  · exact UInt64.le_of_lt later

/-- A checkpoint that replaces a traced one at a later epoch is traced.

It must be a checkpoint that is traced or comes from a block state. -/
private theorem Traced.adopt {field : BeaconState preset fork → Checkpoint} {old new : Checkpoint}
    (traced : store.Traced anchorState anchorBlock field old)
    (candidate : store.Traced anchorState anchorBlock field new ∨ store.FromState field new)
    (later : old.epoch < new.epoch) : store.Traced anchorState anchorBlock field new := by
  rcases candidate with traced' | source
  · exact traced'
  · exact .inr ⟨UInt64.lt_of_le_of_lt traced.epoch_le later, source⟩

/-- The checkpoint kept by an update of a traced one is traced.

The new one must be a checkpoint that is traced or comes from a block state. -/
private theorem Traced.update {field : BeaconState preset fork → Checkpoint} {old new : Checkpoint}
    (traced : store.Traced anchorState anchorBlock field old)
    (candidate : store.Traced anchorState anchorBlock field new ∨ store.FromState field new) :
    store.Traced anchorState anchorBlock field (if old.epoch < new.epoch then new else old) := by
  split
  · exact traced.adopt candidate ‹_›
  · exact traced

/-- A store with the same checkpoints and justifications, and more block states, is tracked. -/
private theorem Tracked.of_grow
    -- The store before is tracked.
    (tracked : store.Tracked anchorState anchorBlock)
    -- The store after has the same justified checkpoint.
    (justified : after.justifiedCheckpoint = store.justifiedCheckpoint)
    -- It has the same finalized checkpoint.
    (finalized : after.finalizedCheckpoint = store.finalizedCheckpoint)
    -- It has the same unrealized justified checkpoint.
    (unrealizedJustified :
      after.unrealizedJustifiedCheckpoint = store.unrealizedJustifiedCheckpoint)
    -- It has the same unrealized finalized checkpoint.
    (unrealizedFinalized :
      after.unrealizedFinalizedCheckpoint = store.unrealizedFinalizedCheckpoint)
    -- It has the same unrealized justifications of blocks.
    (justifications : after.unrealizedJustifications = store.unrealizedJustifications)
    -- It keeps every block state of the store before.
    (grow : ∀ {root : Root} {state : BeaconState preset fork},
      store.blockStates[root]? = some state → after.blockStates[root]? = some state) :
    -- The store after is tracked.
    after.Tracked anchorState anchorBlock := by
  refine ⟨justified ▸ tracked.justified.mono grow, finalized ▸ tracked.finalized.mono grow,
    unrealizedJustified ▸ tracked.unrealizedJustified.mono grow,
    unrealizedFinalized ▸ tracked.unrealizedFinalized.mono grow, ?_⟩
  intro root checkpoint found
  rw [justifications] at found
  rcases tracked.justifications root checkpoint found with
    ⟨anchor, epoch, kept⟩ | ⟨other, state, pulled, kept, rest⟩
  · exact .inl ⟨anchor, epoch, grow kept⟩
  · exact .inr ⟨other, state, pulled, grow kept, rest⟩

/-- Replacing the checkpoints at later epochs keeps the store tracked. -/
private theorem Tracked.updateCheckpoints
    -- The new justified and finalized checkpoints.
    {justified finalized : Checkpoint}
    -- The store is tracked.
    (tracked : store.Tracked anchorState anchorBlock)
    -- The new justified one is traced, or the justified one of a block state or its pull-up.
    (justifiedSource :
      store.Traced anchorState anchorBlock (·.currentJustifiedCheckpoint) justified ∨
        store.FromState (·.currentJustifiedCheckpoint) justified)
    -- The new finalized one is traced, or the finalized one of a block state or its pull-up.
    (finalizedSource : store.Traced anchorState anchorBlock (·.finalizedCheckpoint) finalized ∨
      store.FromState (·.finalizedCheckpoint) finalized) :
    -- The store after the update is tracked.
    (store.updateCheckpoints justified finalized).Tracked anchorState anchorBlock := by
  rw [Store.updateCheckpoints_eq]
  exact ⟨tracked.justified.update justifiedSource, tracked.finalized.update finalizedSource,
    tracked.unrealizedJustified, tracked.unrealizedFinalized, tracked.justifications⟩

/-- Replacing the unrealized checkpoints at later epochs keeps the store tracked. -/
private theorem Tracked.updateUnrealizedCheckpoints
    -- The new unrealized justified and finalized checkpoints.
    {justified finalized : Checkpoint}
    -- The store is tracked.
    (tracked : store.Tracked anchorState anchorBlock)
    -- The new justified one is traced, or the justified one of a block state or its pull-up.
    (justifiedSource :
      store.Traced anchorState anchorBlock (·.currentJustifiedCheckpoint) justified ∨
        store.FromState (·.currentJustifiedCheckpoint) justified)
    -- The new finalized one is traced, or the finalized one of a block state or its pull-up.
    (finalizedSource : store.Traced anchorState anchorBlock (·.finalizedCheckpoint) finalized ∨
      store.FromState (·.finalizedCheckpoint) finalized) :
    -- The store after the update is tracked.
    (store.updateUnrealizedCheckpoints justified finalized).Tracked anchorState anchorBlock := by
  rw [Store.updateUnrealizedCheckpoints_eq]
  exact ⟨tracked.justified, tracked.finalized, tracked.unrealizedJustified.update justifiedSource,
    tracked.unrealizedFinalized.update finalizedSource, tracked.justifications⟩

/-- Adopting the unrealized checkpoints keeps the store tracked. -/
private theorem Tracked.updateCheckpoints_unrealized
    (tracked : store.Tracked anchorState anchorBlock) :
    (store.updateCheckpoints store.unrealizedJustifiedCheckpoint
      store.unrealizedFinalizedCheckpoint).Tracked anchorState anchorBlock :=
  tracked.updateCheckpoints (.inl tracked.unrealizedJustified) (.inl tracked.unrealizedFinalized)

/-- A store with the same checkpoints, justifications and block states is tracked. -/
private theorem Tracked.of_eq
    -- The store before is tracked.
    (tracked : store.Tracked anchorState anchorBlock)
    -- The store after has the same justified checkpoint.
    (justified : after.justifiedCheckpoint = store.justifiedCheckpoint)
    -- It has the same finalized checkpoint.
    (finalized : after.finalizedCheckpoint = store.finalizedCheckpoint)
    -- It has the same unrealized justified checkpoint.
    (unrealizedJustified :
      after.unrealizedJustifiedCheckpoint = store.unrealizedJustifiedCheckpoint)
    -- It has the same unrealized finalized checkpoint.
    (unrealizedFinalized :
      after.unrealizedFinalizedCheckpoint = store.unrealizedFinalizedCheckpoint)
    -- It has the same unrealized justifications of blocks.
    (justifications : after.unrealizedJustifications = store.unrealizedJustifications)
    -- It has the same block states.
    (states : after.blockStates = store.blockStates) :
    -- The store after is tracked.
    after.Tracked anchorState anchorBlock :=
  tracked.of_grow justified finalized unrealizedJustified unrealizedFinalized justifications
    (fun found => states ▸ found)

/-- Recording the unrealized justification of a block keeps the store tracked. -/
private theorem Tracked.insertJustification
    -- The store is tracked.
    (tracked : store.Tracked anchorState anchorBlock)
    -- The block is not the anchor block.
    {root : Root} (other : hashTreeRoot anchorBlock ≠ .ok root)
    -- The store holds `state` for the block.
    {state counted : BeaconState preset fork} (found : store.blockStates[root]? = some state)
    -- Justification and finalization on that state give `counted`.
    (counting : processJustificationAndFinalization state = .ok counted) :
    -- Recording the current justified checkpoint of `counted` keeps the store tracked.
    ({ store with unrealizedJustifications :=
        store.unrealizedJustifications.insert root counted.currentJustifiedCheckpoint } :
      Store preset fork).Tracked anchorState anchorBlock := by
  refine ⟨tracked.justified, tracked.finalized, tracked.unrealizedJustified,
    tracked.unrealizedFinalized, ?_⟩
  intro key checkpoint keyFound
  dsimp only at keyFound
  rw [getElem?_insert_root] at keyFound
  by_cases same : root = key
  · simp only [same, ↓reduceIte, Option.some.injEq] at keyFound
    subst same
    exact .inr ⟨other, state, counted, found, counting, keyFound.symm⟩
  · simp only [same, ↓reduceIte] at keyFound
    exact tracked.justifications key checkpoint keyFound

/-- The tip pulled up to the end of its epoch keeps the store tracked. -/
private theorem Tracked.computePulledUpTip {config : Config} {root : Root}
    (tracked : store.Tracked anchorState anchorBlock) (other : hashTreeRoot anchorBlock ≠ .ok root)
    (pulled : store.computePulledUpTip config root = .ok after) :
    after.Tracked anchorState anchorBlock := by
  obtain ⟨-, -, states, -, state, counted, found, counting, moved, which, ⟨justified, finalized,
    unrealizedJustified, unrealizedFinalized⟩, justifications⟩ := computePulledUpTip_frame pulled
  -- The new checkpoints come from the state of the block after justification.
  have source (field : BeaconState preset fork → Checkpoint) {kept : Store preset fork}
      (same : kept.blockStates = store.blockStates) : kept.FromState field (field counted) :=
    ⟨root, state, by rw [same]; exact found, .inr ⟨counted, counting, rfl⟩⟩
  have unrealized :=
    tracked.updateUnrealizedCheckpoints (.inr (source _ rfl)) (.inr (source _ rfl))
  have movedStates : moved.blockStates = store.blockStates := by
    rcases which with rfl | rfl <;> simp
  have movedTracked : moved.Tracked anchorState anchorBlock := by
    rcases which with rfl | rfl
    · exact unrealized
    · exact unrealized.updateCheckpoints (.inr (source _ (by simp))) (.inr (source _ (by simp)))
  have movedJustifications : moved.unrealizedJustifications = store.unrealizedJustifications := by
    rcases which with rfl | rfl <;>
      simp [updateCheckpoints_unrealizedJustifications,
        updateUnrealizedCheckpoints_unrealizedJustifications]
  -- The pull-up records the current justified checkpoint of that state for the block.
  exact (movedTracked.insertJustification other (by rw [movedStates]; exact found) counting).of_eq
    justified finalized unrealizedJustified unrealizedFinalized
    (by rw [justifications, movedJustifications]) (states.trans movedStates.symm)

/-- A tick within a slot keeps the store tracked. -/
private theorem Tracked.onTickPerSlot {config : Config} {timeMs : UInt64}
    (tracked : store.Tracked anchorState anchorBlock)
    (ticked : store.onTickPerSlot config timeMs = .ok after) :
    after.Tracked anchorState anchorBlock := by
  obtain ⟨-, -, -, -, states, moved, which, ⟨justified, finalized, unrealizedJustified,
    unrealizedFinalized⟩, justifications⟩ := onTickPerSlot_frame ticked
  rcases which with rfl | rfl
  · exact tracked.of_eq justified finalized unrealizedJustified unrealizedFinalized
      justifications states
  · exact tracked.updateCheckpoints_unrealized.of_eq justified finalized unrealizedJustified
      unrealizedFinalized (by rw [justifications, updateCheckpoints_unrealizedJustifications])
      (by rw [states, updateCheckpoints_blockStates])

/-- The catch-up loop keeps the store tracked. -/
private theorem Tracked.tickToSlot {config : Config} {tickSlot : Slot} {start : Store preset fork}
    (tracked : start.Tracked anchorState anchorBlock)
    (caught : Store.tickToSlot config start tickSlot = .ok after) :
    after.Tracked anchorState anchorBlock :=
  tickToSlot_preserves (P := fun s => s.Tracked anchorState anchorBlock)
    (fun tracked tick => tracked.onTickPerSlot tick) tracked caught

/-- A tick keeps the store tracked. -/
private theorem Tracked.onTick {config : Config} {timeMs : UInt64}
    (tracked : store.Tracked anchorState anchorBlock)
    (ticked : store.onTick config timeMs = .ok after) : after.Tracked anchorState anchorBlock := by
  obtain ⟨_, caught, -, caughtUp, ticked⟩ := onTick_ok ticked
  exact (tracked.tickToSlot caughtUp).onTickPerSlot ticked

end Store

namespace Store

variable {after : Store preset fork}

/-- An attestation keeps the store tracked. -/
private theorem Tracked.onAttestation {config : Config} {checks : SignatureChecks}
    {attestation : Attestation preset fork} {isFromBlock : Bool}
    (tracked : store.Tracked anchorState anchorBlock)
    (attested : store.onAttestation config checks attestation isFromBlock = .ok after) :
    after.Tracked anchorState anchorBlock := by
  obtain ⟨-, -, states, ⟨justified, finalized, unrealizedJustified, unrealizedFinalized⟩,
    justifications⟩ := onAttestation_frame attested
  exact tracked.of_eq justified finalized unrealizedJustified unrealizedFinalized justifications
    states

/-- An attester slashing keeps the store tracked. -/
private theorem Tracked.onAttesterSlashing {config : Config} {checks : SignatureChecks}
    {slashing : AttesterSlashing preset fork} (tracked : store.Tracked anchorState anchorBlock)
    (slashed : store.onAttesterSlashing config checks slashing = .ok after) :
    after.Tracked anchorState anchorBlock := by
  obtain ⟨-, -, states, ⟨justified, finalized, unrealizedJustified, unrealizedFinalized⟩,
    justifications⟩ := onAttesterSlashing_frame slashed
  exact tracked.of_eq justified finalized unrealizedJustified unrealizedFinalized justifications
    states

/-- A new block keeps the store tracked. -/
private theorem Tracked.onBlock {config : Config} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {signed : SignedBeaconBlock preset fork}
    (reachable : Store.Reachable config anchorState anchorBlock store)
    (tracked : store.Tracked anchorState anchorBlock)
    (added : store.onBlock config checks sources signed = .ok after) :
    after.Tracked anchorState anchorBlock := by
  rcases Store.onBlock_cases added with rfl | ⟨blockRoot, -, known, -, ⟨run⟩⟩
  · exact tracked
  have unknown : store.blocks[blockRoot]? = none := by
    rw [Std.TreeMap.contains_eq_isSome_getElem?] at known
    simpa using known
  have fresh := reachable.blockState_eq_none unknown
  -- The new block is not the anchor block, which the store holds.
  have other : hashTreeRoot anchorBlock ≠ .ok blockRoot := by
    intro hashed
    obtain ⟨anchorRoot, anchorOk, anchorFound⟩ := reachable.anchor_known
    rw [hashed, Except.ok.injEq] at anchorOk
    rw [← anchorOk, unknown] at anchorFound
    cases anchorFound
  -- The new block adds a state at a fresh root, so every old state stays.
  have inserted : ({ store with
      blocks := store.blocks.insert blockRoot signed.message
      blockStates := store.blockStates.insert blockRoot run.state } : Store preset fork).Tracked
      anchorState anchorBlock := by
    refine tracked.of_grow rfl rfl rfl rfl rfl ?_
    intro key kept keptFound
    dsimp only
    rw [getElem?_insert_root]
    by_cases same : blockRoot = key
    · subst same
      rw [fresh] at keptFound
      cases keptFound
    · simp only [same, ↓reduceIte]
      exact keptFound
  obtain ⟨justified, finalized, unrealizedJustified, unrealizedFinalized⟩ :=
    run.boosted_sameCheckpoints
  have boostedTracked : run.boosted.Tracked anchorState anchorBlock :=
    inserted.of_eq justified finalized unrealizedJustified unrealizedFinalized
      run.boosted_unrealizedJustifications run.boosted_blockStates
  have stateFound : run.boosted.blockStates[blockRoot]? = some run.state := by
    rw [run.boosted_blockStates]
    exact (getElem?_insert_root).trans (by simp)
  have source (field : BeaconState preset fork → Checkpoint) :
      run.boosted.FromState field (field run.state) :=
    ⟨blockRoot, run.state, stateFound, .inl rfl⟩
  exact (boostedTracked.updateCheckpoints (.inr (source (·.currentJustifiedCheckpoint)))
    (.inr (source (·.finalizedCheckpoint)))).computePulledUpTip other run.pulledOk

end Store

/-- A reachable store is tracked: each checkpoint is the anchor one, or from a block state. -/
private theorem Store.Reachable.tracked
    (reachable : Store.Reachable config anchorState anchorBlock store) :
    store.Tracked anchorState anchorBlock := by
  induction reachable with
  | @anchor st made =>
    obtain ⟨anchorRun⟩ := getForkchoiceStore_ok made
    obtain ⟨anchorRoot', hashed', justifications⟩ :=
      getForkchoiceStore_unrealizedJustifications made
    have anchored : ∀ (field : BeaconState preset fork → Checkpoint) (checkpoint : Checkpoint),
        checkpoint = ⟨getCurrentEpoch anchorState, anchorRun.anchorRoot⟩ →
        st.Traced anchorState anchorBlock field checkpoint := by
      rintro field checkpoint rfl
      exact .inl ⟨rfl, anchorRun.anchorRootOk⟩
    refine ⟨anchored _ _ anchorRun.justifiedCheckpointOk,
      anchored _ _ anchorRun.finalizedCheckpointOk,
      anchored _ _ anchorRun.unrealizedJustifiedCheckpointOk,
      anchored _ _ anchorRun.unrealizedFinalizedCheckpointOk, ?_⟩
    intro root checkpoint found
    rw [justifications, getElem?_insert_root] at found
    by_cases same : anchorRoot' = root
    · simp only [same, ↓reduceIte, Option.some.injEq] at found
      have rootEq : anchorRun.anchorRoot = root := anchorRun.anchorRoot_eq (same ▸ hashed')
      exact .inl ⟨same ▸ hashed', by rw [← found], rootEq ▸ anchorRun.blockStatesOk⟩
    · simp [same] at found
  | tick _ ticked ih => exact ih.onTick ticked
  | block previous added ih => exact ih.onBlock previous added
  | attestation _ attested ih => exact ih.onAttestation attested
  | attesterSlashing _ slashed ih => exact ih.onAttesterSlashing slashed
  | payloadAttestation _ voted ih =>
    obtain ⟨_, _, rfl⟩ := onPayloadAttestationMessage_onlyPtcVotes voted
    exact ih.of_eq rfl rfl rfl rfl rfl rfl
  | envelope _ accepted ih =>
    obtain ⟨_, rfl⟩ := Store.onExecutionPayloadEnvelope_changes accepted
    exact ih.of_eq rfl rfl rfl rfl rfl rfl

/-- In a reachable store, each unrealized justification comes from the state of its own block. -/
theorem Store.Reachable.unrealizedJustification_origin
    -- The store is reachable from the anchor.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- A block root and a checkpoint.
    {root : Root} {checkpoint : Checkpoint}
    -- The store records the checkpoint as the unrealized justification of that block.
    (found : store.unrealizedJustifications[root]? = some checkpoint) :
    -- Either the root is that of the anchor block, and the checkpoint has the anchor epoch.
    (hashTreeRoot anchorBlock = .ok root ∧ checkpoint.epoch = getCurrentEpoch anchorState ∧
        -- The store then holds the anchor state at that root.
        store.blockStates[root]? = some anchorState) ∨
      -- Or the root is another one, and the store holds a state for that block.
      hashTreeRoot anchorBlock ≠ .ok root ∧ ∃ state pulled, store.blockStates[root]? = some state ∧
        -- Justification and finalization run on that state and give `pulled`.
        processJustificationAndFinalization state = .ok pulled ∧
        -- The checkpoint is the current justified checkpoint of `pulled`.
        checkpoint = pulled.currentJustifiedCheckpoint :=
  reachable.tracked.justifications root checkpoint found

/-- Finality at or before the anchor epoch is the anchor checkpoint itself. -/
theorem Store.Reachable.finalized_eq_anchor_of_epoch_le
    (reachable : Store.Reachable config anchorState anchorBlock store)
    (atAnchor : store.finalizedCheckpoint.epoch ≤ getCurrentEpoch anchorState) :
    store.finalizedCheckpoint.epoch = getCurrentEpoch anchorState ∧
      Serialization.Ssz.SszType.hashTreeRoot anchorBlock = .ok store.finalizedCheckpoint.root := by
  rcases reachable.tracked.finalized with anchored | ⟨later, _⟩
  · exact anchored
  · exact False.elim (UInt64.not_lt.mpr atAnchor later)

/-- The finalized epoch of a reachable store is at least the epoch of the anchor state. -/
theorem Store.Reachable.anchor_le_finalized
    (reachable : Store.Reachable config anchorState anchorBlock store) :
    getCurrentEpoch anchorState ≤ store.finalizedCheckpoint.epoch := by
  by_cases low : store.finalizedCheckpoint.epoch ≤ getCurrentEpoch anchorState
  · rw [(reachable.finalized_eq_anchor_of_epoch_le low).1]
    exact UInt64.le_refl _
  · exact UInt64.le_of_lt (UInt64.not_le.mp low)

/-- In a reachable store, the unrealized justification of a block names an ancestor of it. -/
theorem Store.Reachable.getCheckpointBlock_of_unrealizedJustification
    -- The anchor state keeps the invariant of the state transition.
    (anchor : Invariant anchorState)
    -- The slot of the anchor block is at most the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- An epoch must have at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The buffer of roots must cover two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The store is reachable from the anchor.
    (reachable : Store.Reachable config anchorState anchorBlock store) {root : Root}
    {checkpoint : Checkpoint}
    -- The store records `checkpoint` as the unrealized justification of the block `root`.
    (found : store.unrealizedJustifications[root]? = some checkpoint)
    -- Its epoch must be after the anchor epoch.
    (later : getCurrentEpoch anchorState < checkpoint.epoch) :
    -- The ancestor is the checkpoint block of the block at the epoch of the checkpoint.
    (store.getCheckpointBlock root checkpoint.epoch = .ok checkpoint.root ∧
        -- The store knows the ancestor.
        store.blocks.contains checkpoint.root) ∨
      -- The other case is an anchor state that hashes to the zero root.
      hashTreeRoot anchorState = .ok (Vector.replicate 32 0) := by
  rcases reachable.tracked.justifications root checkpoint found with ⟨-, same, -⟩ |
    ⟨-, state, pulled, stateFound, pulledOk, rfl⟩
  · rw [same] at later
    exact absurd later (UInt64.lt_irrefl _)
  · exact reachable.getCheckpointBlock_of_blockState anchor anchorSlot positive window stateFound
      (.inr ⟨pulled, pulledOk, by simp⟩) later

/-- Each of the four checkpoints of a reachable store is the anchor checkpoint, or names a block. -/
theorem Store.Reachable.checkpoints_known
    -- The anchor state keeps the invariant of the state transition.
    (anchor : Invariant anchorState)
    -- The anchor block must not be after the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- An epoch must have at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The buffer of roots must cover two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The store is reachable from the anchor.
    (reachable : Store.Reachable config anchorState anchorBlock store) {checkpoint : Checkpoint}
    -- The checkpoint is one of the four of the store: justified or finalized, realized or not.
    (member : checkpoint ∈ [store.justifiedCheckpoint, store.finalizedCheckpoint,
      store.unrealizedJustifiedCheckpoint, store.unrealizedFinalizedCheckpoint]) :
    -- The checkpoint is the anchor checkpoint, with the epoch of the anchor state.
    (checkpoint.epoch = getCurrentEpoch anchorState ∧
        -- Its root is the root of the anchor block.
        hashTreeRoot anchorBlock = .ok checkpoint.root ∧
        -- The store knows that block.
        store.blocks.contains checkpoint.root) ∨
      -- Any other checkpoint has a later epoch, and the store knows its root.
      (getCurrentEpoch anchorState < checkpoint.epoch ∧ store.blocks.contains checkpoint.root) ∨
      -- The other case is an anchor state that hashes to the zero root.
      hashTreeRoot anchorState = .ok (Vector.replicate 32 0) := by
  have tracked := reachable.tracked
  -- Each checkpoint of the store is traced through a field that is one of the three of a state.
  have traced : ∃ field : BeaconState preset fork → Checkpoint,
      (∀ state : BeaconState preset fork, field state ∈ [state.currentJustifiedCheckpoint,
        state.previousJustifiedCheckpoint, state.finalizedCheckpoint]) ∧
      store.Traced anchorState anchorBlock field checkpoint := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact ⟨_, by simp, tracked.justified⟩
    · exact ⟨_, by simp, tracked.finalized⟩
    · exact ⟨_, by simp, tracked.unrealizedJustified⟩
    · exact ⟨_, by simp, tracked.unrealizedFinalized⟩
  obtain ⟨field, listed, traced⟩ := traced
  rcases traced with ⟨epoch, hashed⟩ | ⟨later, root, state, stateFound, source⟩
  · -- The store knows the anchor block at its own root.
    obtain ⟨anchorRoot, anchorHashed, anchorFound⟩ := reachable.anchor_known
    rw [hashed, Except.ok.injEq] at anchorHashed
    rw [← anchorHashed] at anchorFound
    refine .inl ⟨epoch, hashed, ?_⟩
    rw [Std.TreeMap.contains_eq_isSome_getElem?, anchorFound]
    rfl
  have member : checkpoint ∈ [state.currentJustifiedCheckpoint,
        state.previousJustifiedCheckpoint, state.finalizedCheckpoint] ∨
      ∃ pulled, processJustificationAndFinalization state = .ok pulled ∧
        checkpoint ∈ [pulled.currentJustifiedCheckpoint, pulled.previousJustifiedCheckpoint,
          pulled.finalizedCheckpoint] := by
    rcases source with rfl | ⟨pulled, pulledOk, rfl⟩
    · exact .inl (listed state)
    · exact .inr ⟨pulled, pulledOk, listed pulled⟩
  rcases reachable.getCheckpointBlock_of_blockState anchor anchorSlot positive window stateFound
      member later with ⟨-, known⟩ | zero
  · exact .inr (.inl ⟨later, known⟩)
  · exact .inr (.inr zero)

/-- A reachable store holds the block of each of its four checkpoints.

The anchor block must have a nonzero state root, so that the anchor state's root is not zero. -/
theorem Store.Reachable.checkpoint_held
    -- The anchor state keeps the invariant of the state transition.
    (anchor : Invariant anchorState)
    -- The anchor block must not be after the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- An epoch must have at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The buffer of roots must cover two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The store is reachable from the anchor.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The anchor block has a nonzero state root.
    (nonzero : anchorBlock.stateRoot ≠ Vector.replicate 32 0) {checkpoint : Checkpoint}
    -- The checkpoint is one of the four of the store: justified or finalized, realized or not.
    (member : checkpoint ∈ [store.justifiedCheckpoint, store.finalizedCheckpoint,
      store.unrealizedJustifiedCheckpoint, store.unrealizedFinalizedCheckpoint]) :
    -- The store holds a block at the checkpoint's root.
    ∃ block, store.blocks[checkpoint.root]? = some block := by
  have held (contains : store.blocks.contains checkpoint.root) :
      ∃ block, store.blocks[checkpoint.root]? = some block := by
    rw [Std.TreeMap.contains_eq_isSome_getElem?] at contains
    exact Option.isSome_iff_exists.mp contains
  rcases reachable.checkpoints_known anchor anchorSlot positive window member with
    ⟨-, -, contains⟩ | ⟨-, contains⟩ | zero
  · exact held contains
  · exact held contains
  · rw [reachable.anchorState_root, Except.ok.injEq] at zero
    exact absurd zero nonzero

/-! ## The field that gives each checkpoint of a store -/

/-- A reachable store holds the block of its finalized checkpoint.

The anchor block must have a nonzero state root, so that the anchor state's root is not zero. -/
theorem Store.Reachable.finalized_known (anchor : Invariant anchorState)
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    (reachable : Store.Reachable config anchorState anchorBlock store)
    (nonzero : anchorBlock.stateRoot ≠ Vector.replicate 32 0) :
    ∃ finalizedBlock, store.blocks[store.finalizedCheckpoint.root]? = some finalizedBlock :=
  reachable.checkpoint_held anchor anchorSlot positive window nonzero
    (checkpoint := store.finalizedCheckpoint) (by simp)

/-- A traced checkpoint is the anchor one, or the field of a block state or of its pull-up. -/
private theorem Store.Traced.origin
    -- A field of a state that reads a checkpoint, and a checkpoint.
    {field : BeaconState preset fork → Checkpoint} {checkpoint : Checkpoint}
    -- The checkpoint is traced for that field.
    (traced : store.Traced anchorState anchorBlock field checkpoint) :
    -- Either it has the epoch of the anchor state and the root of the anchor block.
    (∃ root, SszType.hashTreeRoot anchorBlock = .ok root ∧
      checkpoint = ({ epoch := getCurrentEpoch anchorState, root } : Checkpoint)) ∨
      -- Or it is the field of a block state of the store.
      (∃ (root : Root) (state : BeaconState preset fork), store.blockStates[root]? = some state ∧
        checkpoint = field state) ∨
      -- Or the store holds a block state.
      ∃ (root : Root) (state pulled : BeaconState preset fork),
        store.blockStates[root]? = some state ∧
        -- Justification and finalization run on that state and give `pulled`.
        processJustificationAndFinalization state = .ok pulled ∧
        -- The checkpoint is the field of `pulled`.
        checkpoint = field pulled := by
  rcases traced with ⟨epoch, hashed⟩ | ⟨-, root, state, found, same | ⟨pulled, pulledOk, same⟩⟩
  · exact .inl ⟨checkpoint.root, hashed, by rw [← epoch]⟩
  · exact .inr (.inl ⟨root, state, found, same⟩)
  · exact .inr (.inr ⟨root, state, pulled, found, pulledOk, same⟩)

/-- Each justified checkpoint of a reachable store comes whole from one place, bounding no epoch. -/
theorem Store.Reachable.justified_origins {config : Config}
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {store : Store preset fork}
    -- The store is reachable from the anchor.
    (reachable : Store.Reachable config anchorState anchorBlock store) :
    -- Take a checkpoint that is the justified checkpoint of the store.
    ∀ checkpoint, (checkpoint = store.justifiedCheckpoint ∨
      -- Or that is its unrealized justified checkpoint.
      checkpoint = store.unrealizedJustifiedCheckpoint) →
      -- The first is the anchor: the epoch of the anchor state and the root of the anchor block.
      (∃ root, SszType.hashTreeRoot anchorBlock = .ok root ∧
        checkpoint = ({ epoch := getCurrentEpoch anchorState, root } : Checkpoint)) ∨
      -- The second is the current justified checkpoint of a held state.
      (∃ (root : Root) (state : BeaconState preset fork), store.blockStates[root]? = some state ∧
        checkpoint = state.currentJustifiedCheckpoint) ∨
      -- The third is that checkpoint after justification and finalization on a held state.
      ∃ (root : Root) (state pulled : BeaconState preset fork),
        store.blockStates[root]? = some state ∧
        processJustificationAndFinalization state = .ok pulled ∧
        checkpoint = pulled.currentJustifiedCheckpoint := by
  rintro checkpoint (rfl | rfl)
  exacts [reachable.tracked.justified.origin, reachable.tracked.unrealizedJustified.origin]

/-- Each finalized checkpoint of a reachable store comes whole from one place, bounding no epoch. -/
theorem Store.Reachable.finalized_origins {config : Config}
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {store : Store preset fork}
    -- The store is reachable from the anchor.
    (reachable : Store.Reachable config anchorState anchorBlock store) :
    -- Take a checkpoint that is the finalized checkpoint of the store.
    ∀ checkpoint, (checkpoint = store.finalizedCheckpoint ∨
      -- Or that is its unrealized finalized checkpoint.
      checkpoint = store.unrealizedFinalizedCheckpoint) →
      -- The first is the anchor: the epoch of the anchor state and the root of the anchor block.
      (∃ root, SszType.hashTreeRoot anchorBlock = .ok root ∧
        checkpoint = ({ epoch := getCurrentEpoch anchorState, root } : Checkpoint)) ∨
      -- The second is the finalized checkpoint of a held state.
      (∃ (root : Root) (state : BeaconState preset fork), store.blockStates[root]? = some state ∧
        checkpoint = state.finalizedCheckpoint) ∨
      -- The third is that checkpoint after justification and finalization on a held state.
      ∃ (root : Root) (state pulled : BeaconState preset fork),
        store.blockStates[root]? = some state ∧
        processJustificationAndFinalization state = .ok pulled ∧
        checkpoint = pulled.finalizedCheckpoint := by
  rintro checkpoint (rfl | rfl)
  exacts [reachable.tracked.finalized.origin, reachable.tracked.unrealizedFinalized.origin]

/-- Every held state's epoch is no later than the store's current epoch. -/
theorem Store.ForwardReachable.blockState_epoch_le_current
    -- A configuration, an anchor state and block, and a store.
    {config : Config}
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {store : Store preset fork}
    -- The store is built from the anchor, and no tick sets its time back.
    (forward : Store.ForwardReachable config anchorState anchorBlock store)
    -- A slot lasts a positive number of milliseconds.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- The anchor block is at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    {epoch : Epoch}
    -- The current epoch of the store is `epoch`.
    (epochOk : store.getCurrentStoreEpoch config = .ok epoch) :
    -- Each block state of the store has its epoch at most `epoch`.
    ∀ (r : Root) (s : BeaconState preset fork),
      store.blockStates[r]? = some s → getCurrentEpoch s ≤ epoch := by
  obtain ⟨current, currentOk, _, states⟩ := forward.slots_le_current slots anchorSlot
  have epochEq : computeEpochAtSlot preset current = epoch := by
    simpa [Store.getCurrentStoreEpoch, currentOk, bind, Except.bind, pure, Except.pure]
      using epochOk
  intro r s held
  rw [← epochEq, UInt64.le_iff_toNat_le]
  exact Nat.div_le_div_right (UInt64.le_iff_toNat_le.mp (states r s held))

/-- Both justified fields are no later than the current epoch of a forward-reachable store. -/
theorem Store.ForwardReachable.justified_epoch_le_current
    -- A configuration, an anchor state and block, and a store.
    {config : Config}
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {store : Store preset fork}
    -- The store is built from the anchor, and no tick sets its time back.
    (forward : Store.ForwardReachable config anchorState anchorBlock store)
    -- The anchor state keeps the invariant of the state transition.
    (sound : Invariant anchorState)
    -- A slot lasts a positive number of milliseconds.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- The anchor block is at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    {epoch : Epoch}
    -- The current epoch of the store is `epoch`.
    (epochOk : store.getCurrentStoreEpoch config = .ok epoch) :
    -- The justified epoch is at most `epoch`.
    store.justifiedCheckpoint.epoch ≤ epoch ∧
      -- The unrealized justified epoch is at most `epoch`.
      store.unrealizedJustifiedCheckpoint.epoch ≤ epoch := by
  have reached := forward.reachable
  have stateBound := forward.blockState_epoch_le_current slots anchorSlot epochOk
  have anchorBound : getCurrentEpoch anchorState ≤ epoch := by
    obtain ⟨root, _, held⟩ := reached.anchor_known
    obtain ⟨state, found, same, _⟩ := reached.blockStatesFromParents held
    simpa only [same rfl] using stateBound root state found
  have each : ∀ checkpoint, (checkpoint = store.justifiedCheckpoint ∨
      checkpoint = store.unrealizedJustifiedCheckpoint) → checkpoint.epoch ≤ epoch := by
    intro checkpoint selected
    rcases reached.justified_origins checkpoint selected with
      ⟨root, _, rfl⟩ | ⟨root, state, held, rfl⟩ | ⟨root, state, pulled, held, run, rfl⟩
    · exact anchorBound
    · exact UInt64.le_trans
        (UInt64.le_trans ((reached.ordered sound).2 held).settled (getPreviousEpoch_le _))
        (stateBound root state held)
    · have inv := (reached.ordered sound).2 held
      exact UInt64.le_trans
        (processJustificationAndFinalization_invariant inv.ordered inv.settled run).2.2.1
        (stateBound root state held)
  exact ⟨each _ (.inl rfl), each _ (.inr rfl)⟩

/-- From Gloas, a forward store within a horizon keeps its registries within the limit. -/
theorem Store.ForwardReachable.registriesWithinLimit_of_room
    -- A configuration, an anchor state and block, and a store.
    {config : Config}
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {store : Store preset fork}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The store is built from the anchor, and no tick sets its time back.
    (forward : Store.ForwardReachable config anchorState anchorBlock store)
    -- The anchor state keeps the invariant of the state transition.
    (sound : Invariant anchorState)
    -- The anchor block is at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    {horizon epoch : Epoch}
    -- The current epoch of the store is `epoch`.
    (epochOk : store.getCurrentStoreEpoch config = .ok epoch)
    -- That epoch is at most the horizon.
    (inHorizon : epoch ≤ horizon)
    -- The anchor registry leaves room for the pending deposits of each epoch up to the horizon.
    (room : AnchorRegistryRoom preset anchorState horizon) :
    -- Every block state of the store has its registry within the limit.
    HeldRegistriesWithinLimit store ∧
    -- The state of the justified checkpoint has its registry within the limit.
    ∀ state : BeaconState preset fork,
      store.checkpointState store.justifiedCheckpoint = .ok state → state.RegistryWithinLimit := by
  -- The store's clock reads a slot, so slots have a positive duration.
  have slots : 0 < config.SLOT_DURATION_MS := by
    unfold Store.getCurrentStoreEpoch at epochOk
    cases slotOk : store.getCurrentSlot config with
    | error e => simp [slotOk, bind, Except.bind] at epochOk
    | ok slot => exact Store.slotDuration_pos slotOk
  obtain ⟨blockBound, checkpointBound⟩ := forward.reachable.validators_size_le_of_gloas gloas
  -- A state within the horizon that grew only by its epochs fits in the room of the anchor.
  have within : ∀ state : BeaconState preset fork, getCurrentEpoch state ≤ horizon →
      state.validators.data.size ≤ anchorState.validators.data.size +
        preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat *
          ((getCurrentEpoch state).toNat - (getCurrentEpoch anchorState).toNat) →
      state.RegistryWithinLimit :=
    fun _ le bound => registryWithinLimit_of_anchorRoom bound le room
  have blockLe := forward.blockState_epoch_le_current slots anchorSlot epochOk
  refine ⟨fun root state held => within state (UInt64.le_trans (blockLe root state held) inHorizon)
    (blockBound root state held), fun state stateOk => ?_⟩
  have found := Store.checkpointState_ok_iff.mp stateOk
  refine within state ?_ (checkpointBound _ state found)
  -- The justified state is a held block state, or that state processed to its epoch's start.
  obtain ⟨base, startSlot, baseHeld, startOk, kept⟩ :=
    forward.reachable.checkpointStatesFromBlocks found
  rcases kept with ⟨-, rfl⟩ | ⟨-, _, -, processed⟩
  · exact UInt64.le_trans (blockLe _ _ baseHeld) inHorizon
  have justifiedLe := UInt64.le_iff_toNat_le.mp (UInt64.le_trans
    (forward.justified_epoch_le_current sound slots anchorSlot epochOk).1 inHorizon)
  rw [UInt64.le_iff_toNat_le, getCurrentEpoch_toNat, (processSlots_slot processed).2,
    (computeStartSlotAtEpoch_ok_iff.mp startOk).2]
  exact Nat.le_trans (Nat.div_le_of_le_mul (Nat.le_of_eq (Nat.mul_comm _ _))) justifiedLe

/-- A forward-reachable store finalizes no later than the anchor's epoch or the previous epoch. -/
theorem Store.ForwardReachable.finalized_epoch_le_previous
    -- A configuration, an anchor state and block, and a store.
    {config : Config}
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {store : Store preset fork}
    -- The store is built from the anchor, and no tick sets its time back.
    (forward : Store.ForwardReachable config anchorState anchorBlock store)
    -- The anchor state keeps the invariant of the state transition.
    (sound : Invariant anchorState)
    -- A slot lasts a positive number of milliseconds.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- The anchor block is at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    {epoch : Epoch}
    -- The current epoch of the store is `epoch`.
    (epochOk : store.getCurrentStoreEpoch config = .ok epoch) :
    -- The finalized epoch is at most the anchor epoch or `epoch - 1`, whichever is larger.
    store.finalizedCheckpoint.epoch.toNat ≤
      max (getCurrentEpoch anchorState).toNat (epoch.toNat - 1) := by
  have reached := forward.reachable
  have stateBound := forward.blockState_epoch_le_current slots anchorSlot epochOk
  -- A held state's previous epoch is before the store's current epoch.
  have previousBound : ∀ (r : Root) (s : BeaconState preset fork),
      store.blockStates[r]? = some s → (getPreviousEpoch s).toNat ≤ epoch.toNat - 1 := by
    intro r s held
    have bound := UInt64.le_iff_toNat_le.mp (stateBound r s held)
    rw [getPreviousEpoch_toNat]
    omega
  -- A held state finalizes no later than its previous epoch, and its pull-up no later either.
  rcases reached.finalized_origins _ (.inl rfl) with
    ⟨root, _, same⟩ | ⟨root, state, held, same⟩ | ⟨root, state, pulled, held, run, same⟩
  · rw [same]
    exact le_max_left _ _
  · -- The finalized epoch of an ordered, settled state is at most its previous epoch.
    have inv := (reached.ordered sound).2 held
    have ordered := inv.ordered
    have settled := UInt64.le_iff_toNat_le.mp inv.settled
    have one := UInt64.le_iff_toNat_le.mp ordered.1
    have two := UInt64.le_iff_toNat_le.mp ordered.2
    have prev := previousBound root state held
    rw [same]
    omega
  · -- The pull-up finalizes no later than the state's current justified epoch.
    have inv := (reached.ordered sound).2 held
    have settled := UInt64.le_iff_toNat_le.mp inv.settled
    have one := UInt64.le_iff_toNat_le.mp inv.ordered.1
    have two := UInt64.le_iff_toNat_le.mp inv.ordered.2
    have prev := previousBound root state held
    rw [same]
    rcases processJustificationAndFinalization_ok run with rfl | ⟨_, _, _, weighed⟩
    · omega
    · obtain ⟨-, -, finalized, -⟩ := weighJustificationAndFinalization_checkpoints weighed
      rcases finalized with eq | eq | eq <;> rw [eq] <;> omega

section Finality

variable {checks : SignatureChecks}

/-- A pull-up can finalize the previous epoch, but no checkpoint more recent than that. -/
private theorem finalized_pull_bound {state after : BeaconState preset fork} {base : ℕ}
    (bound : state.finalizedCheckpoint.epoch.toNat ≤ base ∨
      state.finalizedCheckpoint.epoch.toNat + 2 ≤ (getCurrentEpoch state).toNat)
    (pulled : processJustificationAndFinalization state = .ok after) :
    after.finalizedCheckpoint.epoch.toNat ≤ base ∨
      after.finalizedCheckpoint.epoch.toNat + 1 ≤ (getCurrentEpoch state).toNat := by
  rcases processJustificationAndFinalization_ok pulled with rfl | ⟨t, p, c, weighed⟩
  · omega
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, final⟩ :=
      weighJustificationAndFinalization_bits weighed
    rcases final with same | ⟨same, _, gap⟩ | ⟨same, _, gap⟩
    · rw [same]
      omega
    · rw [same]
      rcases gap with gap | ⟨_, gap⟩ <;> omega
    · rw [same]
      rcases gap with gap | ⟨_, gap⟩ <;> omega

private theorem finalized_advance_bound {state after : BeaconState preset fork} {base : ℕ}
    (bound : state.finalizedCheckpoint.epoch.toNat ≤ base ∨
      state.finalizedCheckpoint.epoch.toNat + 2 ≤ (getCurrentEpoch state).toNat)
    (advanced : advanceSlot config checks state = .ok after) :
    after.finalizedCheckpoint.epoch.toNat ≤ base ∨
      after.finalizedCheckpoint.epoch.toNat + 2 ≤ (getCurrentEpoch after).toNat := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps advanced
  have frame := frame_processSlot run.cachedOk
  obtain ⟨boundary, epochedOk⟩ | ⟨inside, same⟩ := processEpochIfLastSlot_cases run.epochedOk
  · -- Crossing the boundary adds the second epoch of age to the pull-up bound.
    obtain ⟨justified, pulled, rest⟩ := processEpoch_frame epochedOk
    have cachedBound : run.cached.finalizedCheckpoint.epoch.toNat ≤ base ∨
        run.cached.finalizedCheckpoint.epoch.toNat + 2 ≤ (getCurrentEpoch run.cached).toNat := by
      simpa only [frame.finalized, getCurrentEpoch, frame.slot] using bound
    have bound' := finalized_pull_bound cachedBound pulled
    have step := nextSlot_epoch_of_boundary run.next_toNat boundary
    rw [rest.toFrame.finalized]
    simp only [getCurrentEpoch_toNat, frame.slot] at bound' ⊢
    omega
  · rw [AdvanceSlotRun.result, same]
    have step := nextSlot_epoch_of_inside run.next_toNat inside
    simp only [getCurrentEpoch_toNat] at bound ⊢
    rw [frame.finalized, step]
    exact bound

private theorem finalized_transition_bound
    -- The states before and after, a bound, a signed block and an execution engine.
    {state after : BeaconState preset fork} {base : ℕ}
    {signed : SignedBeaconBlock preset fork} {engine : ExecutionEngine preset fork}
    -- The state before keeps the invariant of the state transition.
    (holds : Invariant state)
    -- Its finalized epoch is at most `base`, or at least two epochs before its own epoch.
    (bound : state.finalizedCheckpoint.epoch.toNat ≤ base ∨
      state.finalizedCheckpoint.epoch.toNat + 2 ≤ (getCurrentEpoch state).toNat)
    -- The state transition with the block from `state`, checking the state root, gives `after`.
    (transition : stateTransition config checks engine state signed true = .ok after) :
    -- The finalized epoch after is at most `base`.
    after.finalizedCheckpoint.epoch.toNat ≤ base ∨
      -- Or it is at least two epochs before the epoch of the state after.
      after.finalizedCheckpoint.epoch.toNat + 2 ≤ (getCurrentEpoch after).toNat := by
  obtain ⟨run, rfl⟩ := stateTransition_steps transition
  have frame := frame_processBlock run.block.processedOk
  have slots := run.advancedOk
  simp only [processSlots, bind_ok_iff, ensure_ok_iff] at slots
  obtain ⟨_, _, slots⟩ := slots
  simpa only [frame.finalized, getCurrentEpoch, frame.slot] using
    (advanceSlots_invariant_of
      (fun s t => (s.finalizedCheckpoint.epoch.toNat ≤ base ∨
          s.finalizedCheckpoint.epoch.toNat + 2 ≤ (getCurrentEpoch s).toNat) →
        t.finalizedCheckpoint.epoch.toNat ≤ base ∨
          t.finalizedCheckpoint.epoch.toNat + 2 ≤ (getCurrentEpoch t).toNat)
      (fun _ kept => kept) (fun _ one two kept => two (one kept))
      (fun _ step kept => finalized_advance_bound kept step) holds slots).2.2 bound

private theorem finalized_states_bound {store : Store preset fork}
    (sound : Invariant anchorState)
    (reached : Store.Reachable config anchorState anchorBlock store)
    {r : Root} {state : BeaconState preset fork} (found : store.blockStates[r]? = some state) :
    state.finalizedCheckpoint.epoch.toNat ≤ (getCurrentEpoch anchorState).toNat ∨
      state.finalizedCheckpoint.epoch.toNat + 2 ≤ (getCurrentEpoch state).toNat :=
  reached.blockState_induction reached.blockStatesFromParents
    (fun _ st => st.finalizedCheckpoint.epoch.toNat ≤ (getCurrentEpoch anchorState).toNat ∨
      st.finalizedCheckpoint.epoch.toNat + 2 ≤ (getCurrentEpoch st).toNat)
    (fun _ _ => .inl (UInt64.le_iff_toNat_le.mp
      (UInt64.le_trans (Store.finalized_le_currentJustified sound.ordered)
        (UInt64.le_trans sound.settled (getPreviousEpoch_le _)))))
    (fun _ _ _ _ _ _ _ _ _ _ _ _ parentHeld transition ih =>
      finalized_transition_bound ((reached.ordered sound).2 parentHeld) ih transition)
    found

/-- Realized finality is the anchor's or two epochs old; unrealized finality is one epoch old. -/
private def ResetAge (anchor : ℕ) (store : Store preset fork) (epoch : Epoch) : Prop :=
  (store.finalizedCheckpoint.epoch.toNat ≤ anchor ∨
    store.finalizedCheckpoint.epoch.toNat + 2 ≤ epoch.toNat) ∧
  (store.unrealizedFinalizedCheckpoint.epoch.toNat ≤ anchor ∨
    store.unrealizedFinalizedCheckpoint.epoch.toNat + 1 ≤ epoch.toNat)

private theorem resetAge_mono {anchor : ℕ} {s : Store preset fork} {a b : Epoch}
    (h : ResetAge anchor s a) (le : a ≤ b) : ResetAge anchor s b := by
  have le := UInt64.le_iff_toNat_le.mp le
  unfold ResetAge at h ⊢
  omega

private theorem resetAge_same {anchor : ℕ} {s t : Store preset fork} {epoch : Epoch}
    (same : Store.SameCheckpoints s t) (h : ResetAge anchor s epoch) :
    ResetAge anchor t epoch := by
  unfold ResetAge
  rw [same.finalized, same.unrealizedFinalized]
  exact h

private theorem resetAge_update {anchor : ℕ} {j f : Checkpoint} {s : Store preset fork}
    {epoch : Epoch} (h : ResetAge anchor s epoch)
    (bound : f.epoch.toNat ≤ anchor ∨ f.epoch.toNat + 2 ≤ epoch.toNat) :
    ResetAge anchor (s.updateCheckpoints j f) epoch := by
  -- Only the finalized comparison matters.
  unfold ResetAge at h ⊢
  rw [Store.updateCheckpoints_eq]
  dsimp only
  split
  · exact ⟨bound, h.2⟩
  · exact h

private theorem resetAge_update_unrealized {anchor : ℕ} {j f : Checkpoint}
    {s : Store preset fork} {epoch : Epoch} (h : ResetAge anchor s epoch)
    (bound : f.epoch.toNat ≤ anchor ∨ f.epoch.toNat + 1 ≤ epoch.toNat) :
    ResetAge anchor (s.updateUnrealizedCheckpoints j f) epoch := by
  -- Only the unrealized finalized comparison matters.
  unfold ResetAge at h ⊢
  rw [Store.updateUnrealizedCheckpoints_eq]
  dsimp only
  split
  · exact ⟨h.1, bound⟩
  · exact h

private theorem resetAge_realize {anchor : ℕ} {s : Store preset fork} {a b : Epoch}
    (h : ResetAge anchor s a) (lt : a < b) :
    ResetAge anchor (s.updateCheckpoints s.unrealizedJustifiedCheckpoint
      s.unrealizedFinalizedCheckpoint) b := by
  apply resetAge_update (resetAge_mono h (UInt64.le_of_lt lt))
  have lt := UInt64.lt_iff_toNat_lt.mp lt
  have := h.2
  omega

private theorem resetAge_tick_slot {anchor : ℕ} {s t : Store preset fork}
    {time : UInt64} {old new : Slot} (oldOk : s.getCurrentSlot config = .ok old)
    (newOk : t.getCurrentSlot config = .ok new) (le : old ≤ new)
    (h : ResetAge anchor s (computeEpochAtSlot preset old))
    (tick : s.onTickPerSlot config time = .ok t) :
    ResetAge anchor t (computeEpochAtSlot preset new) := by
  have epochLe : computeEpochAtSlot preset old ≤ computeEpochAtSlot preset new := by
    simpa only [computeEpochAtSlot, UInt64.le_iff_toNat_le, UInt64.toNat_div] using
      Nat.div_le_div_right (UInt64.le_iff_toNat_le.mp le)
  have newClock :
      ({s with timeMs := time} : Store preset fork).getCurrentSlot config = .ok new := by
    simpa only [Store.getCurrentSlot, (Store.onTickPerSlot_frame tick).1,
      (Store.onTickPerSlot_frame tick).2.1] using newOk
  unfold Store.onTickPerSlot at tick
  simp only [bind_ok_iff, oldOk, newClock, Except.ok.injEq] at tick
  obtain ⟨_, rfl, _, rfl, offset, offsetOk, tick⟩ := tick
  split at tick <;>
    split at tick
  all_goals
    first
    | cases Except.ok.inj tick
      exact resetAge_mono h epochLe
    | have boundary : old < new ∧ offset = 0 := by assumption
      obtain ⟨higher, rfl⟩ := boundary
      cases Except.ok.inj tick
      exact resetAge_realize h (epoch_lt_of_offset_zero higher (mapError_ok_iff.mp offsetOk))

/-- Importing a block keeps realized finality two epochs old and unrealized finality one. -/
private theorem resetAge_block {sources : BlockSources preset fork} {s t : Store preset fork}
    (sound : Invariant anchorState) (reached : Store.Reachable config anchorState anchorBlock s)
    {current : Slot} (clock : s.getCurrentSlot config = .ok current)
    (h : ResetAge (getCurrentEpoch anchorState).toNat s (computeEpochAtSlot preset current))
    {signed : SignedBeaconBlock preset fork}
    (added : s.onBlock config checks sources signed = .ok t) :
    ResetAge (getCurrentEpoch anchorState).toNat t (computeEpochAtSlot preset current) := by
  rcases Store.onBlock_cases added with rfl | ⟨blockRoot, -, -, -, ⟨run⟩⟩
  · exact h
  obtain ⟨pre, preFound, transition⟩ := run.parentState
  have stateBound := finalized_transition_bound ((reached.ordered sound).2 preFound)
    (finalized_states_bound sound reached preFound) transition
  have stateSlot := (stateTransition_slot transition).2
  obtain ⟨⟨slot, slotOk, slotLe⟩, _⟩ := Store.validateOnBlock_checks run.validOk
  rw [clock, Except.ok.injEq] at slotOk
  subst slot
  have epochLe : (getCurrentEpoch run.state).toNat ≤ (computeEpochAtSlot preset current).toNat := by
    simp only [getCurrentEpoch_toNat, stateSlot, computeEpochAtSlot, UInt64.toNat_div]
    exact Nat.div_le_div_right (UInt64.le_iff_toNat_le.mp slotLe)
  have stateBound' : run.state.finalizedCheckpoint.epoch.toNat ≤
      (getCurrentEpoch anchorState).toNat ∨ run.state.finalizedCheckpoint.epoch.toNat + 2 ≤
        (computeEpochAtSlot preset current).toNat := by
    omega
  -- Timeliness, payload votes and proposer boost leave both checkpoint pairs unchanged.
  have boostedAge : ResetAge (getCurrentEpoch anchorState).toNat run.boosted
      (computeEpochAtSlot preset current) :=
    resetAge_same run.boosted_sameCheckpoints h
  have boostedClock : run.boosted.getCurrentSlot config = .ok current := by
    rw [run.boosted_sameClock.getCurrentSlot]
    exact clock
  have boostedState : run.boosted.blockStates[blockRoot]? = some run.state := by
    simp [run.boosted_blockStates]
  have boostedBlock : run.boosted.blocks[blockRoot]? = some signed.message := by
    simp [run.boosted_blocks]
  have pulled := run.pulledOk
  have updatedAge := resetAge_update boostedAge stateBound'
    (j := run.state.currentJustifiedCheckpoint)
  unfold Store.computePulledUpTip at pulled
  simp only [bind_ok_iff] at pulled
  obtain ⟨base, baseOk, endState, endOk, block, blockOk, epoch, epochOk, pulled⟩ := pulled
  have baseEq : base = run.state := by
    have found := Store.blockState_ok_iff.mp baseOk
    rw [Store.updateCheckpoints_blockStates, boostedState] at found
    exact (Option.some.inj found).symm
  subst base
  have blockEq : block = signed.message := by
    have found := Store.block_ok_iff.mp blockOk
    simpa only [Store.updateUnrealizedCheckpoints_blocks, Store.updateCheckpoints_blocks,
      boostedBlock, Option.some.injEq] using found.symm
  subst block
  have epochEq : epoch = computeEpochAtSlot preset current := by
    unfold Store.getCurrentSlot at boostedClock
    simp only [Store.getCurrentStoreEpoch, Store.updateCheckpoints_eq,
      Store.updateUnrealizedCheckpoints_eq] at epochOk
    simpa only [Store.getCurrentSlot, boostedClock,
      bind, Except.bind, pure, Except.pure, Except.ok.injEq] using epochOk.symm
  subst epoch
  have pulledBound := finalized_pull_bound stateBound (mapError_ok_iff.mp endOk)
  have unrealizedBound : endState.finalizedCheckpoint.epoch.toNat ≤
      (getCurrentEpoch anchorState).toNat ∨ endState.finalizedCheckpoint.epoch.toNat + 1 ≤
        (computeEpochAtSlot preset current).toNat := by
    omega
  have unrealizedAge := resetAge_update_unrealized
    (s := { (run.boosted.updateCheckpoints run.state.currentJustifiedCheckpoint
        run.state.finalizedCheckpoint) with
      unrealizedJustifications :=
        (run.boosted.updateCheckpoints run.state.currentJustifiedCheckpoint
          run.state.finalizedCheckpoint).unrealizedJustifications.insert blockRoot
            endState.currentJustifiedCheckpoint })
    updatedAge unrealizedBound (j := endState.currentJustifiedCheckpoint)
  split at pulled
  · rename_i earlier
    -- A pull-up becomes realized only after the epoch of its block.
    rw [← Except.ok.inj pulled]
    apply resetAge_update unrealizedAge
    have earlier := UInt64.lt_iff_toNat_lt.mp earlier
    have epochState :
        getCurrentEpoch run.state = computeEpochAtSlot preset signed.message.slot := by
      simp only [getCurrentEpoch, stateSlot]
    rw [epochState] at pulledBound
    omega
  · rw [← Except.ok.inj pulled]
    exact unrealizedAge

/-- A forward-reachable store keeps realized finality at the anchor or two epochs old. -/
private theorem resetAge_forward {store : Store preset fork}
    (sound : Invariant anchorState) (positive : 0 < config.SLOT_DURATION_MS)
    (forward : Store.ForwardReachable config anchorState anchorBlock store) :
    ∃ current, store.getCurrentSlot config = .ok current ∧
      ResetAge (getCurrentEpoch anchorState).toNat store (computeEpochAtSlot preset current) := by
  induction forward with
  | anchor made =>
    obtain ⟨anchorRun⟩ := getForkchoiceStore_ok made
    refine ⟨anchorState.slot, getCurrentSlot_getForkchoiceStore positive made, ?_⟩
    unfold ResetAge
    rw [anchorRun.finalizedCheckpointOk, anchorRun.unrealizedFinalizedCheckpointOk]
    exact ⟨.inl (Nat.le_refl _), .inl (Nat.le_refl _)⟩
  | tick _ le tick ih =>
    obtain ⟨current, clock, h⟩ := ih
    obtain ⟨current', clock', -, h'⟩ := Store.onTick_slot_induction
      (fun s slot =>
        ResetAge (getCurrentEpoch anchorState).toNat s (computeEpochAtSlot preset slot))
      (fun oldOk newOk le _ h tick => resetAge_tick_slot oldOk newOk le h tick) clock le h tick
    exact ⟨current', clock', h'⟩
  | block reached added ih =>
    obtain ⟨current, clock, h⟩ := ih
    exact ⟨current, (Store.onBlock_sameClock added).getCurrentSlot.trans clock,
      resetAge_block sound reached.reachable clock h added⟩
  | attestation _ attested ih =>
    obtain ⟨current, clock, h⟩ := ih
    exact ⟨current, (Store.onAttestation_sameClock attested).getCurrentSlot.trans clock,
      resetAge_same (Store.onAttestation_frame attested).2.2.2.1 h⟩
  | attesterSlashing _ slashed ih =>
    obtain ⟨current, clock, h⟩ := ih
    exact ⟨current, (Store.onAttesterSlashing_sameClock slashed).getCurrentSlot.trans clock,
      resetAge_same (Store.onAttesterSlashing_frame slashed).2.2.2.1 h⟩
  | payloadAttestation _ voted ih =>
    obtain ⟨_, _, rfl⟩ := Store.onPayloadAttestationMessage_onlyPtcVotes voted
    exact ih
  | envelope _ accepted ih =>
    obtain ⟨_, rfl⟩ := Store.onExecutionPayloadEnvelope_changes accepted
    exact ih

end Finality

/-- A forward-reachable store finalizes two epochs before its current epoch, or the anchor's epoch.

A state finalizes a checkpoint of the epoch before its own at the latest.

The store takes that checkpoint from a block of an epoch before its own, or at a later tick.

The anchor state must keep the invariant of the state transition. -/
theorem Store.ForwardReachable.finalized_add_two_le_or_anchor
    (forward : Store.ForwardReachable config anchorState anchorBlock store)
    (sound : Invariant anchorState) (slots : 0 < config.SLOT_DURATION_MS) {epoch : Epoch}
    (epochOk : store.getCurrentStoreEpoch config = .ok epoch) :
    store.finalizedCheckpoint.epoch.toNat + 2 ≤ epoch.toNat ∨
      store.finalizedCheckpoint.epoch ≤ getCurrentEpoch anchorState := by
  unfold Store.getCurrentStoreEpoch at epochOk
  rw [bind_ok_iff] at epochOk
  obtain ⟨slot, slotOk, epochOk⟩ := epochOk
  obtain ⟨current, clock, h⟩ := resetAge_forward sound slots forward
  rw [slotOk, Except.ok.injEq] at clock
  subst current
  cases Except.ok.inj epochOk
  exact h.1.symm.imp id UInt64.le_iff_toNat_le.mpr

/-- A reachable store finalized past the anchor epoch reads its finalized checkpoint at a root. -/
theorem Store.Reachable.finalized_read
    -- A store.
    {store : Store preset fork}
    -- The store is reachable from the anchor.
    (reached : Store.Reachable config anchorState anchorBlock store)
    -- The anchor state keeps the invariant of the state transition.
    (sound : Invariant anchorState)
    -- The anchor block is at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The buffer of roots covers two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The anchor state does not hash to the zero root.
    (nonzero : hashTreeRoot anchorState ≠ .ok (Vector.replicate 32 0))
    -- The finalized epoch is after the epoch of the anchor state.
    (later : getCurrentEpoch anchorState < store.finalizedCheckpoint.epoch) :
    -- At some block root, the checkpoint block of the finalized epoch is the finalized root.
    ∃ root, store.getCheckpointBlock root store.finalizedCheckpoint.epoch =
      .ok store.finalizedCheckpoint.root := by
  -- The checkpoint comes from a held state or from its pull-up, whose block reads it on its chain.
  have known := fun {root : Root} {state : BeaconState preset fork}
      (stored : store.blockStates[root]? = some state) member =>
    reached.getCheckpointBlock_of_blockState sound anchorSlot positive window stored
      (checkpoint := store.finalizedCheckpoint) member later
  rcases reached.finalized_origins _ (Or.inl rfl) with ⟨root, -, same⟩ |
      ⟨root, state, stored, same⟩ | ⟨root, state, pulled, stored, pulledOk, same⟩
  · rw [same] at later
    exact absurd later (UInt64.lt_irrefl _)
  · rcases known stored (.inl (by simp [same])) with ⟨read, -⟩ | zero
    · exact ⟨root, read⟩
    · exact absurd zero nonzero
  · rcases known stored (.inr ⟨pulled, pulledOk, by simp [same]⟩) with ⟨read, -⟩ | zero
    · exact ⟨root, read⟩
    · exact absurd zero nonzero

/-- A finalized checkpoint other than the anchor's is two or more epochs before the current one. -/
theorem Store.ForwardReachable.finalized_epoch_add_two_le
    -- A configuration, an anchor state and block, a store and the store built at the anchor.
    {config : Config} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {store anchor : Store preset fork}
    -- The store is built from the anchor, and no tick sets its time back.
    (forward : Store.ForwardReachable config anchorState anchorBlock store)
    -- The store `anchor` is the one built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The anchor state keeps the invariant of the state transition.
    (sound : Invariant anchorState)
    -- The anchor block is at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- A slot lasts a positive number of milliseconds.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The buffer of roots covers two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The anchor state does not hash to the zero root.
    (nonzero : hashTreeRoot anchorState ≠ .ok (Vector.replicate 32 0))
    -- The finalized checkpoint differs from that of the anchor store.
    (other : store.finalizedCheckpoint ≠ anchor.finalizedCheckpoint)
    {epoch : Epoch}
    -- The current epoch of the store is `epoch`.
    (epochOk : store.getCurrentStoreEpoch config = .ok epoch) :
    -- The store knows the block of the finalized root, and `rootEpoch` is its epoch.
    ∃ rootEpoch, store.getBlockEpoch store.finalizedCheckpoint.root = .ok rootEpoch ∧
      -- That epoch is at most the finalized epoch.
      rootEpoch.toNat ≤ store.finalizedCheckpoint.epoch.toNat ∧
      -- The finalized epoch is at least two epochs before `epoch`.
      store.finalizedCheckpoint.epoch.toNat + 2 ≤ epoch.toNat := by
  have reached := forward.reachable
  obtain ⟨anchorRun⟩ := getForkchoiceStore_ok anchored
  -- At or below the anchor epoch the finality is the anchor's.
  have later : getCurrentEpoch anchorState < store.finalizedCheckpoint.epoch := by
    refine UInt64.not_le.mp fun atAnchor => other ?_
    obtain ⟨epochEq, rootHash⟩ := reached.finalized_eq_anchor_of_epoch_le atAnchor
    have rootEq := anchorRun.anchorRoot_eq rootHash
    rw [anchorRun.finalizedCheckpointOk]
    cases h : store.finalizedCheckpoint
    simp_all
  have lagged := (forward.finalized_add_two_le_or_anchor sound slots epochOk).resolve_right
    (UInt64.not_le.mpr later)
  -- Past the anchor epoch the finality is read at a held block of its epoch or before.
  obtain ⟨root, read⟩ := reached.finalized_read sound anchorSlot positive window nonzero later
  obtain ⟨block, found, below, -⟩ := Store.getCheckpointBlock_self positive read
  refine ⟨computeEpochAtSlot preset block.slot, ?_, below, lagged⟩
  simp [Store.getBlockEpoch, Store.block_ok_iff.mpr found, bind, Except.bind, pure, Except.pure]

/-- A head's checkpoint read passes to another store, at each block above a block of its epoch. -/
theorem Store.getCheckpointBlock_of_shared_origin
    -- Two stores.
    {A B : Store preset fork}
    -- The store `A` is reachable from the anchor.
    (reachedA : Store.Reachable config anchorState anchorBlock A)
    -- The store `B` is reachable from the same anchor.
    (reachedB : Store.Reachable config anchorState anchorBlock B)
    -- The anchor block has the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The two stores agree on each block root that both know.
    (same : ∀ (r : Root) b c, A.blocks[r]? = some b → B.blocks[r]? = some c → b = c)
    -- Block roots, an epoch and the block of `origin`.
    {head origin x checkpoint : Root} {epoch : Epoch}
    {originBlock : BeaconBlock preset fork}
    -- In `A`, the checkpoint block of `head` at the epoch is `checkpoint`.
    (headRead : A.getCheckpointBlock head epoch = .ok checkpoint)
    -- The store `A` holds the block of `origin`.
    (originHeld : A.blocks[origin]? = some originBlock)
    -- In `A`, the block `head` descends from `origin`.
    (onChain : A.isAncestor { root := head } { root := origin } = .ok true)
    -- The block `origin` is in that epoch.
    (originEpoch : computeEpochAtSlot preset originBlock.slot = epoch)
    -- In `B`, the block `x` descends from `origin`.
    (above : B.isAncestor { root := x } { root := origin } = .ok true) :
    -- In `B`, the checkpoint block of `x` at the epoch is `checkpoint`.
    B.getCheckpointBlock x epoch = .ok checkpoint := by
  obtain ⟨boundary, checkpointBlock, boundaryOk, checkpointHeld, checkpointLe, -⟩ :=
    Store.isAncestor_of_getCheckpointBlock headRead
  have early : boundary ≤ originBlock.slot := by
    have boundaryNat := (computeStartSlotAtEpoch_ok_iff.mp boundaryOk).2
    rw [UInt64.le_iff_toNat_le, boundaryNat, ← originEpoch]
    simp only [computeEpochAtSlot, UInt64.toNat_div]
    exact Nat.div_mul_le_self _ _
  have originRead :=
    Store.getCheckpointBlock_of_descendant originHeld onChain boundaryOk early headRead
  obtain ⟨received, receivedHeld⟩ : ∃ b, B.blocks[origin]? = some b := by
    have read := above
    unfold Store.isAncestor at read
    obtain ⟨b, found, _⟩ := bind_ok_iff.mp read
    exact ⟨b, Store.block_ok_iff.mp found⟩
  have sameOrigin := same origin originBlock received originHeld receivedHeld
  subst sameOrigin
  have aboveAnchor : anchorBlock.slot ≤ boundary :=
    UInt64.le_trans (reachedA.anchorSlot_le (UInt64.le_of_eq anchorSlot) checkpointHeld)
      checkpointLe
  have receiverRead := Store.getCheckpointBlock_of_same_blocks reachedB same boundaryOk
    aboveAnchor ⟨originBlock, receivedHeld⟩ originRead
  exact Store.getCheckpointBlock_of_isAncestor (node := ⟨x, .pending⟩) receivedHeld above
    boundaryOk early receiverRead

/-- A successful pulled-up state read has the store's current epoch. -/
theorem Store.ForwardReachable.pulledUpHeadState_epoch {store : Store preset fork}
    (forward : Store.ForwardReachable config anchorState anchorBlock store)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    {head : Root} {state : BeaconState preset fork} {epoch : Epoch}
    (epochOk : store.getCurrentStoreEpoch config = .ok epoch)
    (stateOk : store.getPulledUpHeadState config head = .ok state) :
    getCurrentEpoch state = epoch := by
  have parsed := stateOk
  simp only [Store.getPulledUpHeadState, epochOk, bind_ok_iff] at parsed
  obtain ⟨raw, rawOk, readEpoch, readEpochOk, parsed⟩ := parsed
  cases Except.ok.inj readEpochOk
  split at parsed
  · obtain ⟨first, firstOk, processed⟩ := bind_ok_iff.mp parsed
    rw [getCurrentEpoch, (processSlots_slot (mapError_ok_iff.mp processed)).2]
    exact computeEpochAtSlot_computeStartSlotAtEpoch
      (UInt64.lt_iff_toNat_lt.mpr positive) (mapError_ok_iff.mp firstOk)
  · rename_i notOld
    have stateEq : raw = state := Except.ok.inj parsed
    subst state
    have epochRead := epochOk
    simp only [Store.getCurrentStoreEpoch, bind_ok_iff, pure, Except.pure,
      Except.ok.injEq] at epochRead
    obtain ⟨current, currentOk, epochEq⟩ := epochRead
    have rawLe := forward.headState_epoch_le currentOk rawOk
    rw [epochEq] at rawLe
    exact UInt64.le_antisymm (UInt64.le_iff_toNat_le.mpr rawLe) (UInt64.not_lt.mp notOld)

/-! ## The epoch of a pulled-up origin of a store checkpoint -/

/-- A checkpoint from the anchor, from a field of a held state, or from that field of a pull-up.

The epoch of the pulled-up block satisfies `bound`. -/
private def FromHeld (store : Store preset fork) (field : BeaconState preset fork → Checkpoint)
    (checkpoint : Checkpoint) (bound : Epoch → Prop) : Prop :=
  (∃ root, Serialization.Ssz.SszType.hashTreeRoot anchorBlock = .ok root ∧
    checkpoint = ({ epoch := getCurrentEpoch anchorState, root } : Checkpoint)) ∨
  (∃ (root : Root) (state : BeaconState preset fork), store.blockStates[root]? = some state ∧
    checkpoint = field state) ∨
  ∃ (root : Root) (block : BeaconBlock preset fork) (state pulled : BeaconState preset fork),
    store.blocks[root]? = some block ∧ store.blockStates[root]? = some state ∧
    processJustificationAndFinalization state = .ok pulled ∧
    checkpoint = field pulled ∧
    bound (computeEpochAtSlot preset block.slot)

/-- A checkpoint from the anchor or a held block keeps that origin as the store grows. -/
private theorem FromHeld.mono
    -- The stores before and after, a field, a checkpoint, and two bounds on an epoch.
    {store after : Store preset fork} {field : BeaconState preset fork → Checkpoint}
    {checkpoint : Checkpoint} {bound weaker : Epoch → Prop}
    -- In the store before, the checkpoint comes from the anchor or a held block, under `bound`.
    (held : FromHeld (anchorState := anchorState) (anchorBlock := anchorBlock) store field
      checkpoint bound)
    -- The store after keeps every block of the store before.
    (blocks : ∀ (r : Root) (b : BeaconBlock preset fork), store.blocks[r]? = some b →
      after.blocks[r]? = some b)
    -- The store after keeps every block state of the store before.
    (states : ∀ (r : Root) (s : BeaconState preset fork), store.blockStates[r]? = some s →
      after.blockStates[r]? = some s)
    -- Each epoch that satisfies `bound` satisfies `weaker`.
    (weaken : ∀ epoch, bound epoch → weaker epoch) :
    -- In the store after, it comes from the anchor or a held block, under `weaker`.
    FromHeld (anchorState := anchorState) (anchorBlock := anchorBlock) after field checkpoint
      weaker := by
  rcases held with anchored | ⟨r, s, found, eq⟩ | ⟨r, b, s, p, known, found, run, eq, le⟩
  · exact .inl anchored
  · exact .inr (.inl ⟨r, s, states r s found, eq⟩)
  · exact .inr (.inr ⟨r, b, s, p, blocks r b known, states r s found, run, eq, weaken _ le⟩)

/-- A realized checkpoint from before the epoch, and its pending one from no later. -/
private def OriginsOf (store : Store preset fork) (field : BeaconState preset fork → Checkpoint)
    (realized pending : Checkpoint) (epoch : Epoch) : Prop :=
  FromHeld (anchorState := anchorState) (anchorBlock := anchorBlock) store field realized
      (· < epoch) ∧
    FromHeld (anchorState := anchorState) (anchorBlock := anchorBlock) store field pending
      (· ≤ epoch)

/-- The origins of the justified checkpoints and of the finalized checkpoints. -/
private def Origins (store : Store preset fork) (epoch : Epoch) : Prop :=
  OriginsOf (anchorState := anchorState) (anchorBlock := anchorBlock) store
      (·.currentJustifiedCheckpoint) store.justifiedCheckpoint
      store.unrealizedJustifiedCheckpoint epoch ∧
    OriginsOf (anchorState := anchorState) (anchorBlock := anchorBlock) store
      (·.finalizedCheckpoint) store.finalizedCheckpoint store.unrealizedFinalizedCheckpoint epoch

/-- Replacing the unrealized checkpoints keeps each, or adopts the given one. -/
private theorem updateUnrealized_cases (s : Store preset fork) (j f : Checkpoint) :
    ((s.updateUnrealizedCheckpoints j f).unrealizedJustifiedCheckpoint =
        s.unrealizedJustifiedCheckpoint ∨
      (s.updateUnrealizedCheckpoints j f).unrealizedJustifiedCheckpoint = j) ∧
    ((s.updateUnrealizedCheckpoints j f).unrealizedFinalizedCheckpoint =
        s.unrealizedFinalizedCheckpoint ∨
      (s.updateUnrealizedCheckpoints j f).unrealizedFinalizedCheckpoint = f) := by
  rw [Store.updateUnrealizedCheckpoints_eq]
  dsimp only
  constructor <;> split
  all_goals first | exact .inr rfl | exact .inl rfl

/-- Importing a new block keeps the origins of one pair of checkpoints. -/
private theorem OriginsOf.block
    -- The stores before and after, a field and an epoch.
    {before after : Store preset fork} {field : BeaconState preset fork → Checkpoint}
    {epoch : Epoch}
    -- The realized and pending checkpoints before the block, before the pull-up, and after.
    {realized pending baseRealized basePending realizedAfter pendingAfter : Checkpoint}
    -- The new block at `blockRoot`, its state and the pull-up of that state.
    {blockRoot : Root} {block : BeaconBlock preset fork} {state pulled : BeaconState preset fork}
    -- The store after keeps every block of the store before.
    (keepBlocks : ∀ (r : Root) (b : BeaconBlock preset fork), before.blocks[r]? = some b →
      after.blocks[r]? = some b)
    -- It keeps every block state of the store before.
    (keepStates : ∀ (r : Root) (s : BeaconState preset fork), before.blockStates[r]? = some s →
      after.blockStates[r]? = some s)
    -- The store after holds the new block.
    (newBlock : after.blocks[blockRoot]? = some block)
    -- It holds the state of the new block.
    (newState : after.blockStates[blockRoot]? = some state)
    -- Justification and finalization on that state give its pull-up.
    (run : processJustificationAndFinalization state = .ok pulled)
    -- The block is of the epoch or earlier.
    (blockLe : computeEpochAtSlot preset block.slot ≤ epoch)
    -- The store before has the origins of the pair.
    (old : OriginsOf (anchorState := anchorState) (anchorBlock := anchorBlock) before field
      realized pending epoch)
    -- Before the pull-up, the realized checkpoint stays or becomes that of the state.
    (baseR : baseRealized = realized ∨ baseRealized = field state)
    -- Before the pull-up, the pending checkpoint stays.
    (baseP : basePending = pending)
    -- After, the realized one stays, or becomes the pull-up's for a block of an earlier epoch.
    (afterR : realizedAfter = baseRealized ∨
      realizedAfter = field pulled ∧ computeEpochAtSlot preset block.slot < epoch)
    -- After, the pending checkpoint stays or becomes the pull-up's.
    (afterP : pendingAfter = basePending ∨ pendingAfter = field pulled) :
    -- The store after has the origins of the pair.
    OriginsOf (anchorState := anchorState) (anchorBlock := anchorBlock) after field
      realizedAfter pendingAfter epoch := by
  have pulledHeld (bound : Epoch → Prop) (holds : bound (computeEpochAtSlot preset block.slot)) :
      FromHeld (anchorState := anchorState) (anchorBlock := anchorBlock) after field
        (field pulled) bound :=
    .inr (.inr ⟨blockRoot, block, state, pulled, newBlock, newState, run, rfl, holds⟩)
  have oldR := old.1.mono keepBlocks keepStates (fun _ h => h)
  have oldP := old.2.mono keepBlocks keepStates (fun _ h => h)
  refine ⟨?_, ?_⟩
  · rcases afterR with rfl | ⟨rfl, earlier⟩
    · rcases baseR with rfl | rfl
      · exact oldR
      · exact .inr (.inl ⟨blockRoot, state, newState, rfl⟩)
    · exact pulledHeld _ earlier
  · rcases afterP with rfl | rfl
    · rw [baseP]
      exact oldP
    · exact pulledHeld _ blockLe

/-- Importing a block keeps the origins. -/
private theorem origins_block
    -- The stores before and after, and an epoch.
    {before after : Store preset fork} {epoch : Epoch}
    -- The checks of signatures, the sources of the block and the signed block.
    {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork}
    -- The store before is reachable from the anchor.
    (reached : Store.Reachable config anchorState anchorBlock before)
    -- The current epoch of the store before is `epoch`.
    (clock : before.getCurrentStoreEpoch config = .ok epoch)
    -- The store before has the origins at that epoch.
    (old : Origins (anchorState := anchorState) (anchorBlock := anchorBlock) before epoch)
    -- The store imports the block and gives the store after.
    (added : before.onBlock config checks sources signed = .ok after) :
    -- The store after has the origins at the same epoch.
    Origins (anchorState := anchorState) (anchorBlock := anchorBlock) after epoch := by
  have original := added
  -- The new realized checkpoints are the state's, or its pull-up for a block of an earlier epoch.
  --
  -- The new pending checkpoints are the pull-up's.
  rcases Store.onBlock_pulledUp added with rfl | ⟨blockRoot, state, pulled, base, now, hashed,
      fresh, blockFields, fields, run, nowOk, baseJ, baseF, baseU, baseUF, moved⟩
  · exact old
  cases Except.ok.inj (nowOk.symm.trans clock)
  obtain ⟨⟨current, currentOk, slotLe⟩, _⟩ := Store.onBlock_checks hashed fresh original
  have epochEq : computeEpochAtSlot preset current = epoch :=
    (Store.getCurrentStoreEpoch_eq currentOk clock).symm
  have blockLe : computeEpochAtSlot preset signed.message.slot ≤ epoch := by
    rw [← epochEq, UInt64.le_iff_toNat_le]
    exact epoch_le_of_slot_le _ _ (UInt64.le_iff_toNat_le.mp slotLe)
  have keepBlocks : ∀ (r : Root) (b : BeaconBlock preset fork), before.blocks[r]? = some b →
      after.blocks[r]? = some b := fun _ _ => Store.onBlock_blocks_of_found original
  have keepStates : ∀ (r : Root) (s : BeaconState preset fork),
      before.blockStates[r]? = some s → after.blockStates[r]? = some s := by
    intro r s found
    obtain ⟨b, known⟩ := reached.known_of_blockState found
    exact (Store.onBlock_blockStates_of_found original known).trans found
  have newBlock : after.blocks[blockRoot]? = some signed.message := by
    rw [blockFields, getElem?_insert_root]
    simp
  have newState : after.blockStates[blockRoot]? = some state := by
    rw [fields, getElem?_insert_root]
    simp
  have pending := updateUnrealized_cases base pulled.currentJustifiedCheckpoint
    pulled.finalizedCheckpoint
  rcases moved with ⟨earlier, rfl⟩ | ⟨-, rfl⟩
  · refine ⟨OriginsOf.block keepBlocks keepStates newBlock newState run blockLe old.1 baseJ baseU
        ((Store.updateCheckpoints_justifiedCheckpoint _ _ _).imp (·.trans (by simp))
          fun eq => ⟨eq, earlier⟩) ?_,
      OriginsOf.block keepBlocks keepStates newBlock newState run blockLe old.2 baseF baseUF
        ((Store.updateCheckpoints_finalizedCheckpoint _ _ _).imp (·.trans (by simp))
          fun eq => ⟨eq, earlier⟩) ?_⟩
    · rw [Store.updateCheckpoints_unrealizedJustifiedCheckpoint]
      exact pending.1
    · rw [Store.updateCheckpoints_unrealizedFinalizedCheckpoint]
      exact pending.2
  · exact ⟨OriginsOf.block keepBlocks keepStates newBlock newState run blockLe old.1 baseJ baseU
        (.inl (by simp)) pending.1,
      OriginsOf.block keepBlocks keepStates newBlock newState run blockLe old.2 baseF baseUF
        (.inl (by simp)) pending.2⟩

/-- Forward clocks keep the origins of the justified and the finalized checkpoints. -/
private theorem origins_forward {store : Store preset fork}
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) (slots : 0 < config.SLOT_DURATION_MS)
    (forward : Store.ForwardReachable config anchorState anchorBlock store) :
    ∃ current, store.getCurrentSlot config = .ok current ∧
      Origins (anchorState := anchorState) (anchorBlock := anchorBlock) store
        (computeEpochAtSlot preset current) := by
  -- A step that keeps every block and block state keeps the origins of a pair.
  have keep {s t : Store preset fork} {field : BeaconState preset fork → Checkpoint}
      {realized pending : Checkpoint} {epoch : Epoch}
      (blocks : t.blocks = s.blocks) (states : t.blockStates = s.blockStates)
      (old : OriginsOf (anchorState := anchorState) (anchorBlock := anchorBlock) s field
        realized pending epoch) :
      OriginsOf (anchorState := anchorState) (anchorBlock := anchorBlock) t field
        realized pending epoch :=
    ⟨old.1.mono (fun _ _ k => blocks ▸ k) (fun _ _ k => states ▸ k) (fun _ k => k),
      old.2.mono (fun _ _ k => blocks ▸ k) (fun _ _ k => states ▸ k) (fun _ k => k)⟩
  induction forward with
  | anchor made =>
    refine ⟨anchorState.slot, getCurrentSlot_getForkchoiceStore slots made, ?_⟩
    obtain ⟨anchorRun⟩ := getForkchoiceStore_ok made
    have anchored (checkpoint : Checkpoint)
        (eq : checkpoint = { epoch := getCurrentEpoch anchorState, root := anchorRun.anchorRoot })
        {s : Store preset fork} {field : BeaconState preset fork → Checkpoint}
        {bound : Epoch → Prop} :
        FromHeld (anchorState := anchorState) (anchorBlock := anchorBlock) s field checkpoint
          bound :=
      .inl ⟨anchorRun.anchorRoot, anchorRun.anchorRootOk, eq⟩
    exact ⟨⟨anchored _ anchorRun.justifiedCheckpointOk,
        anchored _ anchorRun.unrealizedJustifiedCheckpointOk⟩,
      anchored _ anchorRun.finalizedCheckpointOk,
        anchored _ anchorRun.unrealizedFinalizedCheckpointOk⟩
  | tick _ le tick ih =>
    obtain ⟨old, clock, oldJ, oldF⟩ := ih
    obtain ⟨current, currentOk, slotLe, sameU, sameUF, justified, finalized, -⟩ :=
      Store.onTick_realizes positive clock le tick
    have epochLe : computeEpochAtSlot preset old ≤ computeEpochAtSlot preset current :=
      UInt64.le_iff_toNat_le.mpr (epoch_le_of_slot_le _ _ (UInt64.le_iff_toNat_le.mp slotLe))
    have frame := Store.onTick_frame tick
    -- A tick keeps the pending checkpoint, and may realize it across an epoch.
    have step {s t : Store preset fork} {field : BeaconState preset fork → Checkpoint}
        {realized pending realizedAfter pendingAfter : Checkpoint}
        (blocks : t.blocks = s.blocks) (states : t.blockStates = s.blockStates)
        (held : OriginsOf (anchorState := anchorState) (anchorBlock := anchorBlock) s field
          realized pending (computeEpochAtSlot preset old))
        (same : pendingAfter = pending)
        (moved : realizedAfter = realized ∨ realizedAfter = pending ∧
          computeEpochAtSlot preset old < computeEpochAtSlot preset current) :
        OriginsOf (anchorState := anchorState) (anchorBlock := anchorBlock) t field
          realizedAfter pendingAfter (computeEpochAtSlot preset current) := by
      have mono {checkpoint : Checkpoint} {bound weaker : Epoch → Prop}
          (held : FromHeld (anchorState := anchorState) (anchorBlock := anchorBlock) s field
            checkpoint bound) (weaken : ∀ epoch, bound epoch → weaker epoch) :=
        held.mono (fun _ _ k => blocks ▸ k) (fun _ _ k => states ▸ k) weaken
      subst same
      refine ⟨?_, mono held.2 (fun _ h => UInt64.le_trans h epochLe)⟩
      rcases moved with rfl | ⟨rfl, cross⟩
      · exact mono held.1 (fun _ h => UInt64.lt_of_lt_of_le h epochLe)
      · exact mono held.2 (fun _ h => UInt64.lt_of_le_of_lt h cross)
    exact ⟨current, currentOk, step frame.2.2.1 frame.2.2.2 oldJ sameU justified,
      step frame.2.2.1 frame.2.2.2 oldF sameUF finalized⟩
  | block previous added ih =>
    obtain ⟨current, clock, h⟩ := ih
    exact ⟨current, (Store.onBlock_sameClock added).getCurrentSlot.trans clock,
      origins_block previous.reachable (by simp [Store.getCurrentStoreEpoch, clock, bind,
        Except.bind, pure, Except.pure]) h added⟩
  | attestation _ attested ih =>
    obtain ⟨current, clock, h⟩ := ih
    refine ⟨current, (Store.onAttestation_sameClock attested).getCurrentSlot.trans clock, ?_⟩
    have frame := Store.onAttestation_frame attested
    rw [Origins, frame.2.2.2.1.justified, frame.2.2.2.1.unrealizedJustified,
      frame.2.2.2.1.finalized, frame.2.2.2.1.unrealizedFinalized]
    exact ⟨keep frame.2.1 frame.2.2.1 h.1, keep frame.2.1 frame.2.2.1 h.2⟩
  | attesterSlashing _ slashed ih =>
    obtain ⟨current, clock, h⟩ := ih
    refine ⟨current, (Store.onAttesterSlashing_sameClock slashed).getCurrentSlot.trans clock, ?_⟩
    have frame := Store.onAttesterSlashing_frame slashed
    rw [Origins, frame.2.2.2.1.justified, frame.2.2.2.1.unrealizedJustified,
      frame.2.2.2.1.finalized, frame.2.2.2.1.unrealizedFinalized]
    exact ⟨keep frame.2.1 frame.2.2.1 h.1, keep frame.2.1 frame.2.2.1 h.2⟩
  | payloadAttestation _ voted ih =>
    obtain ⟨_, _, rfl⟩ := Store.onPayloadAttestationMessage_onlyPtcVotes voted
    exact ih
  | envelope _ accepted ih =>
    obtain ⟨_, rfl⟩ := Store.onExecutionPayloadEnvelope_changes accepted
    exact ih

/-- The justified checkpoint of a forward-reachable store comes from one of three places. -/
theorem Store.ForwardReachable.justified_origins_epoch
    -- The store is reachable from the anchor by handlers whose ticks never set the time back.
    (forward : Store.ForwardReachable config anchorState anchorBlock store)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- A slot has a positive duration.
    (slots : 0 < config.SLOT_DURATION_MS)
    {current : Slot}
    -- The current slot of the store is `current`.
    (currentOk : store.getCurrentSlot config = .ok current) :
    -- The first is the anchor: the epoch of the anchor state and the root of the anchor block.
    (∃ root, hashTreeRoot anchorBlock = .ok root ∧
      store.justifiedCheckpoint = ({ epoch := getCurrentEpoch anchorState, root } : Checkpoint)) ∨
    -- The second is the current justified checkpoint of a held state.
    (∃ (root : Root) (state : BeaconState preset fork), store.blockStates[root]? = some state ∧
      store.justifiedCheckpoint = state.currentJustifiedCheckpoint) ∨
    -- The third is that checkpoint after justification and finalization on a held block's state.
    ∃ (root : Root) (block : BeaconBlock preset fork) (state pulled : BeaconState preset fork),
      store.blocks[root]? = some block ∧ store.blockStates[root]? = some state ∧
      processJustificationAndFinalization state = .ok pulled ∧
      store.justifiedCheckpoint = pulled.currentJustifiedCheckpoint ∧
      -- That block is of an epoch before the current epoch of the store.
      computeEpochAtSlot preset block.slot < computeEpochAtSlot preset current := by
  obtain ⟨now, nowOk, ⟨origins, -⟩, -⟩ := origins_forward positive slots forward
  cases Except.ok.inj (currentOk.symm.trans nowOk)
  exact origins

/-- The pending justified checkpoint of a forward-reachable store comes from one of three places. -/
theorem Store.ForwardReachable.unrealizedJustified_origins_epoch
    -- The store is reachable from the anchor by handlers whose ticks never set the time back.
    (forward : Store.ForwardReachable config anchorState anchorBlock store)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- A slot has a positive duration.
    (slots : 0 < config.SLOT_DURATION_MS)
    {current : Slot}
    -- The current slot of the store is `current`.
    (currentOk : store.getCurrentSlot config = .ok current) :
    -- The first is the anchor: the epoch of the anchor state and the root of the anchor block.
    (∃ root, hashTreeRoot anchorBlock = .ok root ∧
      store.unrealizedJustifiedCheckpoint =
        ({ epoch := getCurrentEpoch anchorState, root } : Checkpoint)) ∨
    -- The second is the current justified checkpoint of a held state.
    (∃ (root : Root) (state : BeaconState preset fork), store.blockStates[root]? = some state ∧
      store.unrealizedJustifiedCheckpoint = state.currentJustifiedCheckpoint) ∨
    -- The third is that checkpoint after justification and finalization on a held block's state.
    ∃ (root : Root) (block : BeaconBlock preset fork) (state pulled : BeaconState preset fork),
      store.blocks[root]? = some block ∧ store.blockStates[root]? = some state ∧
      processJustificationAndFinalization state = .ok pulled ∧
      store.unrealizedJustifiedCheckpoint = pulled.currentJustifiedCheckpoint ∧
      -- That block is of the current epoch of the store or earlier.
      computeEpochAtSlot preset block.slot ≤ computeEpochAtSlot preset current := by
  obtain ⟨now, nowOk, ⟨-, origins⟩, -⟩ := origins_forward positive slots forward
  cases Except.ok.inj (currentOk.symm.trans nowOk)
  exact origins

/-- The finalized checkpoint of a forward-reachable store comes from one of three places. -/
theorem Store.ForwardReachable.finalized_origins_epoch
    -- The store is reachable from the anchor by handlers whose ticks never set the time back.
    (forward : Store.ForwardReachable config anchorState anchorBlock store)
    {current : Slot}
    -- The current slot of the store is `current`.
    (currentOk : store.getCurrentSlot config = .ok current) :
    -- The first is the anchor: the epoch of the anchor state and the root of the anchor block.
    (∃ root, hashTreeRoot anchorBlock = .ok root ∧
      store.finalizedCheckpoint = ({ epoch := getCurrentEpoch anchorState, root } : Checkpoint)) ∨
    -- The second is the finalized checkpoint of a held state.
    (∃ (root : Root) (state : BeaconState preset fork), store.blockStates[root]? = some state ∧
      store.finalizedCheckpoint = state.finalizedCheckpoint) ∨
    -- The third is that checkpoint after justification and finalization on a held block's state.
    ∃ (root : Root) (block : BeaconBlock preset fork) (state pulled : BeaconState preset fork),
      store.blocks[root]? = some block ∧ store.blockStates[root]? = some state ∧
      processJustificationAndFinalization state = .ok pulled ∧
      store.finalizedCheckpoint = pulled.finalizedCheckpoint ∧
      -- That block is of an epoch before the current epoch of the store.
      computeEpochAtSlot preset block.slot < computeEpochAtSlot preset current := by
  obtain ⟨now, nowOk, -, origins, -⟩ := origins_forward preset.slotsPerEpoch_toNat_pos
    (Store.slotDuration_pos currentOk) forward
  cases Except.ok.inj (currentOk.symm.trans nowOk)
  exact origins

/-- The justified epoch of a forward store is the anchor state's, or before the current epoch. -/
theorem Store.ForwardReachable.justified_before_current
    -- A slot.
    {current : Slot}
    -- The store is built from the anchor, and no tick sets its time back.
    (forward : Store.ForwardReachable config anchorState anchorBlock store)
    -- The anchor state keeps the invariant of the state transition.
    (sound : Invariant anchorState)
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- A slot lasts a positive number of milliseconds.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- The anchor block has the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The current slot of the store is `current`.
    (currentOk : store.getCurrentSlot config = .ok current)
    -- The epoch of that slot is not the first epoch.
    (later : 0 < (computeEpochAtSlot preset current).toNat) :
    -- The justified epoch is the epoch of the anchor state.
    store.justifiedCheckpoint.epoch = getCurrentEpoch anchorState ∨
      -- Or it is before the epoch of the current slot.
      store.justifiedCheckpoint.epoch < computeEpochAtSlot preset current := by
  have reached := forward.reachable
  have states : Store.StatesHold store := (reached.ordered sound).2
  rcases forward.justified_origins_epoch positive slots currentOk with
    ⟨_, _, same⟩ | ⟨root, state, stored, same⟩ |
      ⟨root, block, state, pulled, known, stored, run, same, earlier⟩
  · exact .inl (by rw [same])
  · right
    have le : (getCurrentEpoch state).toNat ≤ (computeEpochAtSlot preset current).toNat :=
      epoch_le_of_slot_le _ _ (UInt64.le_iff_toNat_le.mp
        (forward.slot_le_of_blockState_of_getCurrentSlot stored currentOk))
    have settled := UInt64.le_iff_toNat_le.mp (states stored).settled
    rw [getPreviousEpoch_toNat] at settled
    rw [same]
    apply UInt64.lt_iff_toNat_lt.mpr
    omega
  · right
    have inv := states stored
    have bound := UInt64.le_iff_toNat_le.mp
      (processJustificationAndFinalization_invariant inv.ordered inv.settled run).2.2.1
    -- The held state is at its block's slot.
    have stateSlot : state.slot = block.slot := by
      by_cases anchorCase : block = anchorBlock
      · obtain ⟨post, postFound, isAnchor, -⟩ := reached.blockStatesFromParents known
        rw [stored, Option.some.injEq] at postFound
        subst post
        rw [isAnchor anchorCase, anchorCase, anchorSlot]
      · exact (reached.blockState_header known stored anchorCase).1
    have stateEpoch : getCurrentEpoch state = computeEpochAtSlot preset block.slot := by
      simp only [getCurrentEpoch, stateSlot]
    rw [same]
    apply UInt64.lt_iff_toNat_lt.mpr
    have := UInt64.lt_iff_toNat_lt.mp earlier
    rw [← stateEpoch] at this
    omega

/-- On a reachable store, block processing and fork choice agree on whether a vote is same-slot.

The vote must be on the chain of the block whose state is checked. -/
theorem Store.Reachable.isAttestationSameSlot_eq {head : Root} {state : BeaconState preset fork}
    {data : AttestationData} {votedBlock : BeaconBlock preset fork}
    -- The store is reachable from the anchor state and block.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The anchor state keeps the invariant of the state transition.
    (anchor : Invariant anchorState)
    -- The anchor block is at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The historical root window covers at least two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The anchor state does not hash to the zero root.
    (anchorRoot : hashTreeRoot anchorState ≠ .ok (Vector.replicate 32 0))
    -- The store holds the state of the block `head`.
    (storedState : store.blockStates[head]? = some state)
    -- The voted block is stored in the fork-choice store.
    (storedBlock : store.blocks[data.beaconBlockRoot]? = some votedBlock)
    -- The voted block is the ancestor of `head` at the attestation slot.
    (canonical : store.ancestorRoots head data.slot data.beaconBlockRoot)
    -- The attestation slot is after the anchor state slot.
    (afterAnchor : anchorState.slot < data.slot)
    -- The attestation slot is strictly before the state slot.
    (beforeState : data.slot.toNat < state.slot.toNat)
    -- Adding the historical root window to the attestation slot does not overflow.
    (fits : data.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    -- The slot before the attestation slot lies within the state historical root window.
    (inWindow : state.slot.toNat < data.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat) :
    -- The same-slot check of the state compares the voted block slot to the attestation slot.
    isAttestationSameSlot state data = .ok (votedBlock.slot == data.slot) := by
  have afterNat := UInt64.lt_iff_toNat_lt.mp afterAnchor
  have positive : data.slot ≠ 0 := fun zero => by simp [zero] at afterNat
  have one : (1 : UInt64) ≤ data.slot := UInt64.le_iff_toNat_le.mpr (by simp; omega)
  have prevNat := UInt64.toNat_sub_of_le data.slot 1 one
  rw [UInt64.toNat_one] at prevNat
  have prevAfter : anchorState.slot ≤ data.slot - 1 := UInt64.le_iff_toNat_le.mpr (by omega)
  have prevLe : data.slot - 1 ≤ data.slot := UInt64.sub_le one
  have nonempty : 0 < preset.SLOTS_PER_HISTORICAL_ROOT.toNat := by omega
  obtain ⟨here, hereRead⟩ := getBlockRootAtSlot_exists beforeState fits (by omega) nonempty
  obtain ⟨prev, prevRead⟩ := getBlockRootAtSlot_exists (state := state) (slot := data.slot - 1)
    (by omega) (by omega) (by omega) nonempty
  have roots :=
    (reachable.chainRoots anchor anchorSlot window storedState).resolve_right anchorRoot
  obtain ⟨expected, expectedWalk, expectedRoot⟩ := canonical
  obtain ⟨hereNode, hereWalk, hereRoot⟩ := roots.window _ _
    (UInt64.le_of_lt afterAnchor) hereRead
  obtain ⟨prevNode, prevWalk, prevRoot⟩ := roots.window _ _ prevAfter prevRead
  have hereEq : here = data.beaconBlockRoot := by
    rw [expectedWalk, Except.ok.injEq] at hereWalk
    exact hereRoot.symm.trans ((congrArg ForkChoiceNode.root hereWalk).symm.trans expectedRoot)
  have knownExpected : store.blocks[expected.root]? = some votedBlock := by
    rwa [expectedRoot]
  obtain ⟨known, knownAt, blockBelow⟩ := Store.getAncestor_le expectedWalk
  rw [knownExpected, Option.some.injEq] at knownAt
  subst known
  have sameBefore : prev = data.beaconBlockRoot ↔ votedBlock.slot ≤ data.slot - 1 := by
    constructor
    · intro same
      obtain ⟨block, found, before⟩ := Store.getAncestor_le prevWalk
      rw [prevRoot, same, storedBlock, Option.some.injEq] at found
      exact found ▸ before
    · intro lower
      have stop := Store.getAncestor_of_le knownExpected lower
      rw [Store.getAncestor_trans prevLe expectedWalk, stop, Except.ok.injEq] at prevWalk
      exact prevRoot.symm.trans ((congrArg ForkChoiceNode.root prevWalk).symm.trans expectedRoot)
  have sameSlot : prev ≠ data.beaconBlockRoot ↔ votedBlock.slot = data.slot := by
    constructor
    · intro different
      have aboveNat : ¬ votedBlock.slot.toNat ≤ (data.slot - 1).toNat :=
        fun low => different (sameBefore.mpr (UInt64.le_iff_toNat_le.mpr low))
      have belowNat := UInt64.le_iff_toNat_le.mp blockBelow
      rw [prevNat] at aboveNat
      exact UInt64.toNat_inj.mp (by omega)
    · intro same earlier
      have low := UInt64.le_iff_toNat_le.mp (sameBefore.mp earlier)
      rw [same, prevNat] at low
      omega
  simp only [isAttestationSameSlot, positive, ↓reduceIte, hereRead, prevRead, hereEq,
    bind, Except.bind, beq_self_eq_true, Bool.true_and, pure, Except.pure, Except.ok.injEq]
  apply Bool.eq_iff_iff.mpr
  simpa [beq_iff_eq, ne_comm] using sameSlot

end EthLib.Consensus
