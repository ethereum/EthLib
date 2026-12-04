module

public import EthLib.Consensus.BeaconApi.Committees

/-!
# `Consensus.BeaconApi.Syncing`

The answer of the Beacon API that tells whether a beacon node is syncing.

The [syncing] endpoint gives the slot of the head, the slots left to the clock, and three flags.

The slot of the head, the distance and the optimistic flag come from the fork choice store.

How a node syncs, and whether it reaches its execution client, are its own matter.

So the caller gives the two other flags.

SOUNDNESS.md records how this module reads the points that the source leaves open.

[syncing]: https://github.com/ethereum/beacon-APIs/blob/cd011c6125a6c06573a49da95e0737e54b96d0e1/apis/node/syncing.yaml
-/

@[expose] public section

namespace EthLib.Consensus.BeaconApi

open Lean Base

variable {preset : Preset} {fork : Fork}

/-- The data of the syncing answer. -/
structure SyncingStatus where
  /-- The slot of the head block of the fork choice. -/
  headSlot : Slot
  /-- The slots from the head block to the current slot, or 0 for a head at or past it. -/
  syncDistance : UInt64
  /-- Whether the node is syncing. -/
  isSyncing : Bool
  /-- Whether the head node of the fork choice references a payload not yet verified. -/
  isOptimistic : Bool
  /-- Whether the execution client is offline. -/
  elOffline : Bool
  deriving DecidableEq, Repr

/-- The JSON of the syncing data, as the API writes it. -/
def SyncingStatus.toJson (status : SyncingStatus) : Json :=
  -- The source: the two slots as quoted decimals, then the three flags as booleans.
  .mkObj [("head_slot", uintJson status.headSlot),
    ("sync_distance", uintJson status.syncDistance), ("is_syncing", .bool status.isSyncing),
    ("is_optimistic", .bool status.isOptimistic), ("el_offline", .bool status.elOffline)]

/-- The slots from a head slot to the current slot, or 0 when the head is not behind. -/
def syncDistance (current head : Slot) : UInt64 :=
  -- The source: how many slots the node needs to process to reach the head.
  --
  -- EthLib reads it as the current slot minus the slot of the head block.
  --
  -- A head at or past the current slot has nothing left, so the distance is 0.
  if head ≤ current then current - head else 0

/-- The data of the syncing answer, from the fork choice store and the two flags of the node.

It fails with code 500 when the head, its block or the current slot cannot be read. -/
def syncingStatus (config : Config) (store : Store preset fork)
    (optimistic : OptimisticStore preset fork) (isSyncing elOffline : Bool) :
    Except ErrorMessage SyncingStatus := do
  -- The head of the fork choice and its block; a missing one gives code 500.
  let head ← (store.getHead config).mapError fun _ => internalError "no head"
  let some block := store.blocks[head.root]? | .error (internalError "unknown head block")
  -- The slot of the clock of the store.
  let current ← (store.getCurrentSlot config).mapError fun _ => internalError "no current slot"
  -- The source: the head slot.
  --
  -- EthLib reads it as the slot of the head block, the head that the node has reached.
  return { headSlot := block.slot, syncDistance := syncDistance current block.slot,
           -- The source: whether the node is syncing, which the node itself knows.
           isSyncing,
           -- The source: whether the node is optimistically tracking the head.
           --
           -- EthLib reads it as the head node of the fork choice, with its payload status.
           --
           -- The flag reads that node, not the head that the optimistic store records.
           isOptimistic := isNodeExecutionOptimistic optimistic head,
           -- The source: whether the execution client is offline, which the node itself knows.
           elOffline }

/-- The response of the syncing endpoint: the data alone, with no metadata. -/
def syncingResponse (config : Config) (store : Store preset fork)
    (optimistic : OptimisticStore preset fork) (isSyncing elOffline : Bool) :
    Except ErrorMessage ApiEnvelope := do
  -- The source: an object with the one key `data`.
  return { data := (← syncingStatus config store optimistic isSyncing elOffline).toJson }

end EthLib.Consensus.BeaconApi
