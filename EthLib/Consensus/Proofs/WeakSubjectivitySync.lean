module

public import EthLib.Consensus.Proofs.ForkChoice.Store
public import EthLib.Consensus.Proofs.WeakSubjectivity

/-!
# Proofs: the weak subjectivity sync procedure

The check compares the root of the checkpoint with the block of the chain at its epoch.

That block is the last one at or before the first slot of the epoch.

So when the first slot is empty, the check accepts the last block before it.

It rejects a block later in the epoch, and a state root in place of the block root.

On the path of the sync, the check waits until the path reaches the first slot.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork}

/-- Up to the finalized epoch, the check reads the chain of the finalized block. -/
theorem checkWeakSubjectivitySync_of_le_finalized {store : Store preset}
    {syncTip root : Root} {wsCheckpoint : Checkpoint}
    (finalized : wsCheckpoint.epoch ≤ store.finalizedCheckpoint.epoch)
    (walked : store.getCheckpointBlock fork store.finalizedCheckpoint.root wsCheckpoint.epoch =
      .ok root) :
    checkWeakSubjectivitySync fork store syncTip wsCheckpoint =
      .ok (if root = wsCheckpoint.root then .consistent else .conflicting root) := by
  obtain ⟨start, -, started, -, -⟩ := Store.getCheckpointBlock_walk_root walked
  simp [checkWeakSubjectivitySync, started, finalized, walked, Except.mapError, bind,
    Except.bind, pure, Except.pure]

/-- After the finalized epoch, the check reads the chain of the sync once it reaches the epoch. -/
theorem checkWeakSubjectivitySync_of_reached
    -- A store, the root of the tip of the sync, a root, a checkpoint, a slot and a block.
    {store : Store preset}
    {syncTip root : Root} {wsCheckpoint : Checkpoint} {start : Slot}
    {tipBlock : ForkedBeaconBlock preset}
    -- The first slot of the epoch of the checkpoint is `start`.
    (started : computeStartSlotAtEpoch preset wsCheckpoint.epoch = .ok start)
    -- The epoch of the checkpoint is after the finalized epoch.
    (later : store.finalizedCheckpoint.epoch < wsCheckpoint.epoch)
    -- The tip of the sync is the block `tipBlock` of the store.
    (found : store.blocks[syncTip]? = some tipBlock)
    -- The tip of the sync is at or after the first slot of the epoch.
    (reached : start ≤ tipBlock.slot)
    -- From the tip, the block of the chain at the epoch has the root `root`.
    (walked : store.getCheckpointBlock fork syncTip wsCheckpoint.epoch = .ok root) :
    -- The check is consistent if `root` is the checkpoint's root, else conflicting with `root`.
    checkWeakSubjectivitySync fork store syncTip wsCheckpoint =
      .ok (if root = wsCheckpoint.root then .consistent else .conflicting root) := by
  have notLe : ¬ wsCheckpoint.epoch ≤ store.finalizedCheckpoint.epoch :=
    fun le => absurd (UInt64.lt_of_lt_of_le later le) (UInt64.lt_irrefl _)
  have notBelow : ¬ tipBlock.slot < start := fun lt => absurd reached (UInt64.not_le.mpr lt)
  simp [checkWeakSubjectivitySync, started, notLe, Store.block, found, notBelow, walked,
    Except.mapError, bind, Except.bind, pure, Except.pure]

/-- After the finalized epoch, the check waits while the sync is before the first slot. -/
theorem checkWeakSubjectivitySync_of_below {store : Store preset}
    {syncTip : Root} {wsCheckpoint : Checkpoint} {start : Slot}
    {tipBlock : ForkedBeaconBlock preset}
    (started : computeStartSlotAtEpoch preset wsCheckpoint.epoch = .ok start)
    (later : store.finalizedCheckpoint.epoch < wsCheckpoint.epoch)
    (found : store.blocks[syncTip]? = some tipBlock) (below : tipBlock.slot < start) :
    checkWeakSubjectivitySync fork store syncTip wsCheckpoint = .ok .pending := by
  have notLe : ¬ wsCheckpoint.epoch ≤ store.finalizedCheckpoint.epoch :=
    fun le => absurd (UInt64.lt_of_lt_of_le later le) (UInt64.lt_irrefl _)
  simp [checkWeakSubjectivitySync, started, notLe, Store.block, found, below,
    Except.mapError, bind, Except.bind, pure, Except.pure]

/-- A block after the first slot of an epoch, whose parent is at or before it, has that parent.

The parent is the block of the chain at the epoch, also when the first slot is empty. -/
theorem getCheckpointBlock_of_parent {store : Store preset} {root : Root} {epoch : Epoch}
    {start : Slot} {block parent : ForkedBeaconBlock preset}
    (started : computeStartSlotAtEpoch preset epoch = .ok start)
    (found : store.blocks[root]? = some block)
    (parentFound : store.blocks[block.parentRoot]? = some parent)
    (parentAtOrBefore : parent.slot ≤ start) (after : start < block.slot) :
    store.getCheckpointBlock fork root epoch = .ok block.parentRoot := by
  have above : ¬ block.slot ≤ start := UInt64.not_le.mpr after
  have lower : parent.slot < block.slot := UInt64.lt_of_le_of_lt parentAtOrBefore after
  simp only [Store.getCheckpointBlock, started, Except.mapError, bind, Except.bind]
  rw [Store.getAncestor_step found above parentFound lower,
    Store.getAncestor_of_le parentFound parentAtOrBefore]
  rfl

/-- On the sync path, the check accepts the parent of the first block after the first slot. -/
theorem checkWeakSubjectivitySync_parent
    -- A store, the root of the tip of the sync, an epoch, a slot and two blocks.
    {store : Store preset} {syncTip : Root}
    {epoch : Epoch} {start : Slot} {block parent : ForkedBeaconBlock preset}
    -- The first slot of the epoch is `start`.
    (started : computeStartSlotAtEpoch preset epoch = .ok start)
    -- The epoch is after the finalized epoch.
    (later : store.finalizedCheckpoint.epoch < epoch)
    -- The tip of the sync is the block `block` of the store.
    (found : store.blocks[syncTip]? = some block)
    -- The parent of that block is the block `parent` of the store.
    (parentFound : store.blocks[block.parentRoot]? = some parent)
    -- The parent is at or before the first slot.
    (parentAtOrBefore : parent.slot ≤ start)
    -- The block is after the first slot.
    (after : start < block.slot) :
    -- The check of the parent root at the epoch is consistent.
    checkWeakSubjectivitySync fork store syncTip { epoch, root := block.parentRoot } =
      .ok .consistent := by
  -- The parent, at or before the first slot, is the block of the chain, even if that slot is empty.
  rw [checkWeakSubjectivitySync_of_reached (wsCheckpoint := { epoch, root := block.parentRoot })
    started later found (UInt64.le_of_lt after)
    (getCheckpointBlock_of_parent started found parentFound parentAtOrBefore after)]
  simp

/-- On the sync path, the check rejects the first block after the first slot of the epoch. -/
theorem checkWeakSubjectivitySync_after_first_slot
    -- A store, the root of the tip of the sync, an epoch, a slot and two blocks.
    {store : Store preset} {syncTip : Root}
    {epoch : Epoch} {start : Slot} {block parent : ForkedBeaconBlock preset}
    -- The first slot of the epoch is `start`.
    (started : computeStartSlotAtEpoch preset epoch = .ok start)
    -- The epoch is after the finalized epoch.
    (later : store.finalizedCheckpoint.epoch < epoch)
    -- The tip of the sync is the block `block` of the store.
    (found : store.blocks[syncTip]? = some block)
    -- The parent of that block is the block `parent` of the store.
    (parentFound : store.blocks[block.parentRoot]? = some parent)
    -- The parent is at or before the first slot.
    (parentAtOrBefore : parent.slot ≤ start)
    -- The block is after the first slot.
    (after : start < block.slot) :
    -- The check of the tip at the epoch conflicts, and names the parent, the block of the chain.
    checkWeakSubjectivitySync fork store syncTip { epoch, root := syncTip } =
      .ok (.conflicting block.parentRoot) := by
  -- The block is not its own parent, since the parent is at an earlier slot.
  have ne : block.parentRoot ≠ syncTip := by
    intro same
    rw [same, found, Option.some.injEq] at parentFound
    subst parentFound
    exact absurd (UInt64.lt_of_le_of_lt parentAtOrBefore after) (UInt64.lt_irrefl _)
  rw [checkWeakSubjectivitySync_of_reached (wsCheckpoint := { epoch, root := syncTip })
    started later found (UInt64.le_of_lt after)
    (getCheckpointBlock_of_parent started found parentFound parentAtOrBefore after)]
  simp [ne]

/-- On the sync path, the check rejects each root but that of the chain's block at the epoch. -/
theorem checkWeakSubjectivitySync_of_ne
    -- A store, the root of the tip of the sync, a root, an epoch, a slot and two blocks.
    {store : Store preset} {syncTip root : Root}
    {epoch : Epoch} {start : Slot} {block parent : ForkedBeaconBlock preset}
    -- The first slot of the epoch is `start`.
    (started : computeStartSlotAtEpoch preset epoch = .ok start)
    -- The epoch is after the finalized epoch.
    (later : store.finalizedCheckpoint.epoch < epoch)
    -- The tip of the sync is the block `block` of the store.
    (found : store.blocks[syncTip]? = some block)
    -- The parent of that block is the block `parent` of the store.
    (parentFound : store.blocks[block.parentRoot]? = some parent)
    -- The parent is at or before the first slot.
    (parentAtOrBefore : parent.slot ≤ start)
    -- The block is after the first slot.
    (after : start < block.slot)
    -- The root `root` differs from the root of the parent.
    (differs : root ≠ block.parentRoot) :
    -- The check of `root` at the epoch conflicts, and names the root of the parent.
    checkWeakSubjectivitySync fork store syncTip { epoch, root } =
      .ok (.conflicting block.parentRoot) := by
  rw [checkWeakSubjectivitySync_of_reached (wsCheckpoint := { epoch, root })
    started later found (UInt64.le_of_lt after)
    (getCheckpointBlock_of_parent started found parentFound parentAtOrBefore after)]
  simp [Ne.symm differs]

/-- On the sync path, the check rejects the state root of the block of the chain at the epoch. -/
theorem checkWeakSubjectivitySync_stateRoot
    -- A store, the root of the tip of the sync, an epoch, a slot and two blocks.
    {store : Store preset} {syncTip : Root}
    {epoch : Epoch} {start : Slot} {block parent : ForkedBeaconBlock preset}
    -- The first slot of the epoch is `start`.
    (started : computeStartSlotAtEpoch preset epoch = .ok start)
    -- The epoch is after the finalized epoch.
    (later : store.finalizedCheckpoint.epoch < epoch)
    -- The tip of the sync is the block `block` of the store.
    (found : store.blocks[syncTip]? = some block)
    -- The parent of that block is the block `parent` of the store.
    (parentFound : store.blocks[block.parentRoot]? = some parent)
    -- The parent is at or before the first slot.
    (parentAtOrBefore : parent.slot ≤ start)
    -- The block is after the first slot.
    (after : start < block.slot)
    -- The state root of the parent differs from the root of the parent.
    (differs : parent.stateRoot ≠ block.parentRoot) :
    -- The check of that state root at the epoch conflicts, and names the root of the parent.
    checkWeakSubjectivitySync fork store syncTip { epoch, root := parent.stateRoot } =
      .ok (.conflicting block.parentRoot) :=
  checkWeakSubjectivitySync_of_ne started later found parentFound parentAtOrBefore after differs

/-- A consistent verdict reads the root of the checkpoint as the block of a chain at its epoch. -/
theorem getCheckpointBlock_of_consistent {store : Store preset} {syncTip : Root}
    {wsCheckpoint : Checkpoint}
    (consistent : checkWeakSubjectivitySync fork store syncTip wsCheckpoint = .ok .consistent) :
    ∃ tip, store.getCheckpointBlock fork tip wsCheckpoint.epoch = .ok wsCheckpoint.root := by
  unfold checkWeakSubjectivitySync at consistent
  cases started : computeStartSlotAtEpoch preset wsCheckpoint.epoch with
  | error e => simp [started, Except.mapError, bind, Except.bind] at consistent
  | ok start =>
    by_cases le : wsCheckpoint.epoch ≤ store.finalizedCheckpoint.epoch
    · refine ⟨store.finalizedCheckpoint.root, ?_⟩
      cases walked :
          store.getCheckpointBlock fork store.finalizedCheckpoint.root wsCheckpoint.epoch with
      | error e =>
        simp [started, le, walked, Except.mapError, bind, Except.bind, pure,
          Except.pure] at consistent
      | ok root =>
        simp [started, le, walked, Except.mapError, bind, Except.bind, pure,
          Except.pure] at consistent
        rw [consistent]
    · refine ⟨syncTip, ?_⟩
      cases found : store.blocks[syncTip]? with
      | none =>
        simp [started, le, Store.block, found, Except.mapError, bind, Except.bind, throw,
          throwThe, MonadExceptOf.throw] at consistent
      | some tipBlock =>
        by_cases below : tipBlock.slot < start
        · simp [started, le, Store.block, found, below, Except.mapError, bind, Except.bind, pure,
            Except.pure] at consistent
        · cases walked : store.getCheckpointBlock fork syncTip wsCheckpoint.epoch with
          | error e =>
            simp [started, le, Store.block, found, below, walked, Except.mapError, bind,
              Except.bind, pure, Except.pure] at consistent
          | ok root =>
            simp [started, le, Store.block, found, below, walked, Except.mapError, bind,
              Except.bind, pure, Except.pure] at consistent
            rw [consistent]

/-- The check never accepts a block after the first slot of the checkpoint epoch.

Each chain has at that epoch a block at or before its first slot, so a later block is not it. -/
theorem checkWeakSubjectivitySync_ne_consistent_of_after {store : Store preset}
    {syncTip : Root} {wsCheckpoint : Checkpoint} {start : Slot} {block : ForkedBeaconBlock preset}
    (started : computeStartSlotAtEpoch preset wsCheckpoint.epoch = .ok start)
    (found : store.blocks[wsCheckpoint.root]? = some block) (after : start < block.slot) :
    checkWeakSubjectivitySync fork store syncTip wsCheckpoint ≠ .ok .consistent := by
  intro consistent
  obtain ⟨tip, walked⟩ := getCheckpointBlock_of_consistent consistent
  obtain ⟨boundary, held, boundaryOk, heldFound, atMost, -⟩ :=
    Store.isAncestor_of_getCheckpointBlock walked
  rw [started, Except.ok.injEq] at boundaryOk
  subst boundaryOk
  rw [found, Option.some.injEq] at heldFound
  subst heldFound
  exact absurd (UInt64.lt_of_lt_of_le after atMost) (UInt64.lt_irrefl _)

end EthLib.Consensus
