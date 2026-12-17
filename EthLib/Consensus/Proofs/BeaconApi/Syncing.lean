module

public import EthLib.Consensus.BeaconApi.Syncing

/-!
# Proofs: the syncing answer

The slot of the head is that of the head block, and the distance runs from it to the clock.

The optimistic flag is that of the head node, and the two flags of the node pass through.

The answer fails with code 500 when the store cannot give the head, its block or the clock.
-/

@[expose] public section

namespace EthLib.Consensus.BeaconApi

open Base

variable {preset : Preset} {fork : Fork}

/-- The distance is the current slot minus the head slot, and 0 for a head not behind. -/
theorem toNat_syncDistance (current head : Slot) :
    (syncDistance current head).toNat = current.toNat - head.toNat := by
  unfold syncDistance
  split
  · rename_i le
    rw [UInt64.toNat_sub_of_le _ _ le]
  · rename_i lt
    rw [UInt64.not_le] at lt
    have : current.toNat < head.toNat := lt
    simp only [UInt64.toNat_zero]
    omega

/-- The distance is 0 exactly when the head is at or past the current slot. -/
theorem syncDistance_eq_zero_iff {current head : Slot} :
    syncDistance current head = 0 ↔ current ≤ head := by
  rw [← UInt64.toNat_inj, toNat_syncDistance, UInt64.le_iff_toNat_le]
  simp only [UInt64.toNat_zero]
  omega

/-- On a store with a head, its block and a clock, the answer is the data of that head. -/
theorem syncingStatus_eq {config : Config} {store : Store preset fork}
    {optimistic : OptimisticStore preset fork} {isSyncing elOffline : Bool}
    {head : ForkChoiceNode} {block : BeaconBlock preset fork} {current : Slot}
    -- The head of the fork choice is `head`.
    (headed : store.getHead config = .ok head)
    -- The store holds the block of the head.
    (known : store.blocks[head.root]? = some block)
    -- The clock of the store gives the current slot.
    (clock : store.getCurrentSlot config = .ok current) :
    -- The answer succeeds with the data below.
    syncingStatus config store optimistic isSyncing elOffline =
      -- The head slot is the slot of the head block.
      .ok { headSlot := block.slot,
            -- The distance runs from the head slot to the current slot.
            syncDistance := syncDistance current block.slot,
            -- The syncing flag is the one the node gives.
            isSyncing,
            -- The optimistic flag is that of the head node.
            isOptimistic := isNodeExecutionOptimistic config optimistic head,
            -- The flag of an offline execution client is the one the node gives.
            elOffline } := by
  simp [syncingStatus, headed, known, clock, Except.mapError, bind, Except.bind, pure,
    Except.pure]

/-- The answer fails when the store has no head, and then with code 500. -/
theorem syncingStatus_of_getHead_error {config : Config} {store : Store preset fork}
    {optimistic : OptimisticStore preset fork} {isSyncing elOffline : Bool}
    {fault : ForkChoiceError} (failed : store.getHead config = .error fault) :
    syncingStatus config store optimistic isSyncing elOffline =
      .error (internalError "no head") := by
  simp [syncingStatus, failed, Except.mapError, bind, Except.bind]

/-- The answer fails when the store does not hold the head block, and then with code 500. -/
theorem syncingStatus_of_unknown_head {config : Config} {store : Store preset fork}
    {optimistic : OptimisticStore preset fork} {isSyncing elOffline : Bool}
    {head : ForkChoiceNode} (headed : store.getHead config = .ok head)
    (unknown : store.blocks[head.root]? = none) :
    syncingStatus config store optimistic isSyncing elOffline =
      .error (internalError "unknown head block") := by
  simp [syncingStatus, headed, unknown, Except.mapError, bind, Except.bind]

/-- The answer fails when the clock of the store cannot give a slot, and then with code 500. -/
theorem syncingStatus_of_getCurrentSlot_error {config : Config} {store : Store preset fork}
    {optimistic : OptimisticStore preset fork} {isSyncing elOffline : Bool}
    {head : ForkChoiceNode} {block : BeaconBlock preset fork} {fault : ForkChoiceError}
    (headed : store.getHead config = .ok head) (known : store.blocks[head.root]? = some block)
    (failed : store.getCurrentSlot config = .error fault) :
    syncingStatus config store optimistic isSyncing elOffline =
      .error (internalError "no current slot") := by
  simp [syncingStatus, headed, known, failed, Except.mapError, bind, Except.bind]

/-- The response holds the JSON of the data alone, with no metadata, and fails as the data does. -/
theorem syncingResponse_eq {config : Config} {store : Store preset fork}
    {optimistic : OptimisticStore preset fork} {isSyncing elOffline : Bool} :
    syncingResponse config store optimistic isSyncing elOffline =
      (syncingStatus config store optimistic isSyncing elOffline).map
        fun status => { data := status.toJson } := by
  unfold syncingResponse
  cases syncingStatus config store optimistic isSyncing elOffline <;> rfl

end EthLib.Consensus.BeaconApi
