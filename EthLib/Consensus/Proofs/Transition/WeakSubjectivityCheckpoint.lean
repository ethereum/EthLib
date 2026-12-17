module

public import EthLib.Consensus.Proofs.Transition.BlockRoots
public import EthLib.Consensus.Proofs.Transition.PayloadInputs
public import EthLib.Consensus.Proofs.Transition.Slot
public import EthLib.Consensus.Proofs.WeakSubjectivity

/-!
# Proofs: the root of a checkpoint block at the first slot of its epoch

A state at the first slot of an epoch gives the root of the checkpoint block of that epoch.

When a block is at that slot, the post state of the block gives the root of that block.

When the slot is empty, the state after it gives the root of the last block before it.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {engine : ExecutionEngine preset fork}

/-- The post state of a block at the first slot of an epoch gives the root of that block.

The transition applies the block, with its state root checked. -/
theorem checkpointBlockRoot_of_stateTransition {pre post : BeaconState preset fork}
    {signed : SignedBeaconBlock preset fork} {epoch : Epoch}
    (computed : stateTransition config checks engine pre signed true = .ok post)
    (started : computeStartSlotAtEpoch preset epoch = .ok signed.message.slot) :
    checkpointBlockRoot post epoch = (SszType.hashTreeRoot signed.message).mapError .ssz := by
  obtain ⟨run, rfl⟩ := stateTransition_steps computed
  obtain ⟨bodyRoot, bodyRooted, header⟩ := latestBlockHeader_processBlock run.block.processedOk
  have atSlot := (stateTransition_slot computed).2
  exact checkpointBlockRoot_of_block (atSlot ▸ started) (run.block.rootOk rfl) bodyRooted header

/-- A state at an empty first slot of an epoch gives the root of the last block before it. -/
theorem checkpointBlockRoot_of_processSlots
    -- The states before and after the block and at the first slot, the block, the epoch and slot.
    {pre post wsState : BeaconState preset fork}
    {signed : SignedBeaconBlock preset fork} {epoch : Epoch} {slot : Slot}
    {slotChecks : SignatureChecks}
    -- The transition applies the block to `pre`, with its state root checked, and gives `post`.
    (computed : stateTransition config checks engine pre signed true = .ok post)
    -- The state root of the block is not zero.
    (nonzero : signed.message.stateRoot ≠ Vector.replicate 32 0)
    -- The empty slots after the block take `post` to `wsState` at `slot`.
    (advanced : processSlots config slotChecks post slot = .ok wsState)
    -- The slot `slot` is the first slot of the epoch.
    (started : computeStartSlotAtEpoch preset epoch = .ok slot) :
    -- The root of the checkpoint block that `wsState` gives is the root of the block.
    checkpointBlockRoot wsState epoch = (SszType.hashTreeRoot signed.message).mapError .ssz := by
  -- The nonzero state root is safe to assume: no state hashes to the zero root.
  obtain ⟨run, rfl⟩ := stateTransition_steps computed
  obtain ⟨bodyRoot, bodyRooted, header⟩ := latestBlockHeader_processBlock run.block.processedOk
  -- The empty slots fill the state root of the header of the block, once.
  have filled := processSlots_latestBlockHeader_of_zero (by rw [header])
    (run.block.rootOk rfl) nonzero advanced
  rw [header] at filled
  have atSlot := (processSlots_slot advanced).2
  rw [checkpointBlockRoot_of_filled (atSlot ▸ started) (by rw [filled]; exact nonzero), filled,
    ← BeaconBlock.hashTreeRoot_header bodyRooted]

/-- The check accepts the post state of a block at the first slot, with the root of the block. -/
theorem isWithinWeakSubjectivityPeriod_of_stateTransition
    -- A store, the states before and after the block, the block, and the checkpoint values.
    {storeFork : Base.Fork}
    {store : Store preset storeFork} {pre post : BeaconState preset fork}
    {signed : SignedBeaconBlock preset fork} {epoch : Epoch} {root : Root} {period slot : UInt64}
    -- An epoch holds at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH)
    -- The transition applies the block to `pre`, with its state root checked, and gives `post`.
    (computed : stateTransition config checks engine pre signed true = .ok post)
    -- The block is at the first slot of the epoch.
    (started : computeStartSlotAtEpoch preset epoch = .ok signed.message.slot)
    -- The root of the block is `root`.
    (rooted : SszType.hashTreeRoot signed.message = .ok root)
    -- The weak subjectivity period of `post` is `period`.
    (hperiod : computeWeakSubjectivityPeriod config post = .ok period)
    -- The current slot of the store is `slot`.
    (hslot : store.getCurrentSlot config = .ok slot)
    -- The epoch plus the period is below `2^64`.
    (hlt : epoch.toNat + period.toNat < 2 ^ 64) :
    -- The check succeeds, and says whether the current epoch is at most the epoch plus the period.
    isWithinWeakSubjectivityPeriod config store post { epoch, root } =
      .ok (decide ((computeEpochAtSlot preset slot).toNat ≤ epoch.toNat + period.toNat)) := by
  have atSlot := (stateTransition_slot computed).2
  refine isWithinWeakSubjectivityPeriod_eq_ok_iff.mpr
    ⟨?_, ?_, period, slot, hperiod, hslot, hlt, rfl⟩
  · exact atSlot ▸ computeEpochAtSlot_computeStartSlotAtEpoch positive started
  · rw [checkpointBlockRoot_of_stateTransition computed started, rooted]
    rfl

/-- The check accepts a state at an empty first slot, with the root of the last block before it. -/
theorem isWithinWeakSubjectivityPeriod_of_processSlots
    -- A store, the states around the block and at the first slot, the block, and the values.
    {storeFork : Base.Fork}
    {store : Store preset storeFork} {pre post wsState : BeaconState preset fork}
    {signed : SignedBeaconBlock preset fork} {epoch : Epoch} {start : Slot} {root : Root}
    {period slot : UInt64} {slotChecks : SignatureChecks}
    -- An epoch holds at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH)
    -- The transition applies the block to `pre`, with its state root checked, and gives `post`.
    (computed : stateTransition config checks engine pre signed true = .ok post)
    -- The state root of the block is not zero.
    (nonzero : signed.message.stateRoot ≠ Vector.replicate 32 0)
    -- The empty slots after the block take `post` to `wsState` at `start`.
    (advanced : processSlots config slotChecks post start = .ok wsState)
    -- The slot `start` is the first slot of the epoch.
    (started : computeStartSlotAtEpoch preset epoch = .ok start)
    -- The root of the block is `root`.
    (rooted : SszType.hashTreeRoot signed.message = .ok root)
    -- The weak subjectivity period of `wsState` is `period`.
    (hperiod : computeWeakSubjectivityPeriod config wsState = .ok period)
    -- The current slot of the store is `slot`.
    (hslot : store.getCurrentSlot config = .ok slot)
    -- The epoch plus the period is below `2^64`.
    (hlt : epoch.toNat + period.toNat < 2 ^ 64) :
    -- The check succeeds, and says whether the current epoch is at most the epoch plus the period.
    isWithinWeakSubjectivityPeriod config store wsState { epoch, root } =
      .ok (decide ((computeEpochAtSlot preset slot).toNat ≤ epoch.toNat + period.toNat)) := by
  have atSlot := (processSlots_slot advanced).2
  refine isWithinWeakSubjectivityPeriod_eq_ok_iff.mpr
    ⟨?_, ?_, period, slot, hperiod, hslot, hlt, rfl⟩
  · exact atSlot ▸ computeEpochAtSlot_computeStartSlotAtEpoch positive started
  · rw [checkpointBlockRoot_of_processSlots computed nonzero advanced started, rooted]
    rfl

end EthLib.Consensus
