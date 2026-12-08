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

/-- A state at an empty first slot of an epoch gives the root of the last block before it.

The transition applies the block, with its state root checked.

The empty slots after it reach the first slot of the epoch.

It assumes that the state root of the block is not zero: no state hashes to the zero root. -/
theorem checkpointBlockRoot_of_processSlots {pre post wsState : BeaconState preset fork}
    {signed : SignedBeaconBlock preset fork} {epoch : Epoch} {slot : Slot}
    {slotChecks : SignatureChecks}
    (computed : stateTransition config checks engine pre signed true = .ok post)
    (nonzero : signed.message.stateRoot ≠ Vector.replicate 32 0)
    (advanced : processSlots config slotChecks post slot = .ok wsState)
    (started : computeStartSlotAtEpoch preset epoch = .ok slot) :
    checkpointBlockRoot wsState epoch = (SszType.hashTreeRoot signed.message).mapError .ssz := by
  obtain ⟨run, rfl⟩ := stateTransition_steps computed
  obtain ⟨bodyRoot, bodyRooted, header⟩ := latestBlockHeader_processBlock run.block.processedOk
  -- The empty slots fill the state root of the header of the block, once.
  have filled := processSlots_latestBlockHeader_of_zero (by rw [header])
    (run.block.rootOk rfl) nonzero advanced
  rw [header] at filled
  have atSlot := (processSlots_slot advanced).2
  rw [checkpointBlockRoot_of_filled (atSlot ▸ started) (by rw [filled]; exact nonzero), filled,
    ← BeaconBlock.hashTreeRoot_header bodyRooted]

/-- The check accepts the post state of a block at the first slot, with the root of the block.

The answer is then whether the current epoch is at most the end of the period. -/
theorem isWithinWeakSubjectivityPeriod_of_stateTransition {storeFork : Base.Fork}
    {store : Store preset storeFork} {pre post : BeaconState preset fork}
    {signed : SignedBeaconBlock preset fork} {epoch : Epoch} {root : Root} {period slot : UInt64}
    (positive : 0 < preset.SLOTS_PER_EPOCH)
    (computed : stateTransition config checks engine pre signed true = .ok post)
    (started : computeStartSlotAtEpoch preset epoch = .ok signed.message.slot)
    (rooted : SszType.hashTreeRoot signed.message = .ok root)
    (hperiod : computeWeakSubjectivityPeriod config post = .ok period)
    (hslot : store.getCurrentSlot config = .ok slot)
    (hlt : epoch.toNat + period.toNat < 2 ^ 64) :
    isWithinWeakSubjectivityPeriod config store post { epoch, root } =
      .ok (decide ((computeEpochAtSlot preset slot).toNat ≤ epoch.toNat + period.toNat)) := by
  have atSlot := (stateTransition_slot computed).2
  refine isWithinWeakSubjectivityPeriod_eq_ok_iff.mpr
    ⟨?_, ?_, period, slot, hperiod, hslot, hlt, rfl⟩
  · exact atSlot ▸ computeEpochAtSlot_computeStartSlotAtEpoch positive started
  · rw [checkpointBlockRoot_of_stateTransition computed started, rooted]
    rfl

/-- The check accepts a state at an empty first slot, with the root of the last block before it.

It assumes that the state root of that block is not zero. -/
theorem isWithinWeakSubjectivityPeriod_of_processSlots {storeFork : Base.Fork}
    {store : Store preset storeFork} {pre post wsState : BeaconState preset fork}
    {signed : SignedBeaconBlock preset fork} {epoch : Epoch} {start : Slot} {root : Root}
    {period slot : UInt64} {slotChecks : SignatureChecks}
    (positive : 0 < preset.SLOTS_PER_EPOCH)
    (computed : stateTransition config checks engine pre signed true = .ok post)
    (nonzero : signed.message.stateRoot ≠ Vector.replicate 32 0)
    (advanced : processSlots config slotChecks post start = .ok wsState)
    (started : computeStartSlotAtEpoch preset epoch = .ok start)
    (rooted : SszType.hashTreeRoot signed.message = .ok root)
    (hperiod : computeWeakSubjectivityPeriod config wsState = .ok period)
    (hslot : store.getCurrentSlot config = .ok slot)
    (hlt : epoch.toNat + period.toNat < 2 ^ 64) :
    isWithinWeakSubjectivityPeriod config store wsState { epoch, root } =
      .ok (decide ((computeEpochAtSlot preset slot).toNat ≤ epoch.toNat + period.toNat)) := by
  have atSlot := (processSlots_slot advanced).2
  refine isWithinWeakSubjectivityPeriod_eq_ok_iff.mpr
    ⟨?_, ?_, period, slot, hperiod, hslot, hlt, rfl⟩
  · exact atSlot ▸ computeEpochAtSlot_computeStartSlotAtEpoch positive started
  · rw [checkpointBlockRoot_of_processSlots computed nonzero advanced started, rooted]
    rfl

end EthLib.Consensus
