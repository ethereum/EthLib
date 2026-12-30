module

public import EthLib.Consensus.ReqResp.Serving

/-!
# `Consensus.ReqResp.ColumnServing`

What a node serves to a request for data column sidecars by range or by root, from Fulu.

[EIP-7594] adds the data columns.

The rules are §DataColumnSidecarsByRange v1 and §DataColumnSidecarsByRoot v1 of the Fulu text.

By range, the source does not say what a node serves for a requested column that it does not hold.

EthLib chooses that the node skips such a column, and serves the other requested columns.

[EIP-7594]: https://eips.ethereum.org/EIPS/eip-7594#networking
-/

@[expose] public section

namespace EthLib.Consensus

/-- The data columns of its chain that a node holds.

The theorems on the served sidecars assume that the slots of the blocks increase.

The validity theorem also assumes that each requested column it holds is below the column count. -/
structure ColumnHistory where
  /-- The slot from which the node holds its columns of every block of its chain that has columns.

  It may lie before Fulu, since no block before Fulu has columns. -/
  earliestAvailableSlot : Slot
  /-- The columns that the node holds, the same ones for each block, such as its custody columns. -/
  columns : List DataAvailability.ColumnIndex
  /-- The slot and the root of each block of its chain whose columns the node holds.

  A block without blobs has no columns, so it is not in the list.

  From Gloas, the caller chooses whether the list has a block whose payload the chain skipped. -/
  blocks : List (Slot × Root)
  deriving DecidableEq, Repr

/-- The first slot of epoch `max(e - m, f)`, from which a node must keep and serve data columns.

Here `e` is the current epoch, `f` the Fulu epoch, and `m` the minimum number of epochs to serve.

The window is in the Fulu networking specification, §DataColumnSidecarsByRange v1.

It fails when the first slot has no 64-bit value. -/
def columnRequestWindowStart {preset : Preset} (config : Config) (currentEpoch : Epoch) :
    Except Base.ArithError Slot :=
  -- The number `m` is `MIN_EPOCHS_FOR_DATA_COLUMN_SIDECARS_REQUESTS`.
  --
  -- Near genesis, fewer than `m` epochs have passed, and the source would underflow.
  --
  -- There `e - m` stops at 0, so the window starts at the Fulu epoch.
  --
  -- Before Fulu the source range is empty, and this start lies after the current epoch.
  let recent := Base.Uint64.saturatingSub currentEpoch
    config.MIN_EPOCHS_FOR_DATA_COLUMN_SIDECARS_REQUESTS
  computeStartSlotAtEpoch preset (max recent config.FULU_FORK_EPOCH)

/-- The answer of a node to a request for data column sidecars by range. -/
inductive ColumnsByRangeAnswer where
  /-- The sidecars of the response. -/
  | sidecars (sidecars : List ResponseSidecar)
  /-- The error ResourceUnavailable: the node does not hold the start of the range. -/
  | resourceUnavailable
  deriving DecidableEq, Repr

/-- The answer of a node to a request for data column sidecars by range.

EthLib answers ResourceUnavailable to a range below the earliest available slot, as for blocks.

Otherwise the node serves its first blocks in the range, up to a limit on their number.

For each block, it serves the requested columns that it holds, in order, and skips the others. -/
def serveColumnsByRange {preset : Preset} (config : Config) (history : ColumnHistory)
    (request : DataColumnSidecarsByRangeRequest preset) : ColumnsByRangeAnswer :=
  -- The node does not hold the columns of the blocks before its earliest available slot.
  --
  -- EthLib refuses the whole range, even when the node holds its later blocks.
  if request.startSlot < history.earliestAvailableSlot then .resourceUnavailable
  else
    -- The source caps a response at `MAX_REQUEST_BLOCKS_DENEB * NUMBER_OF_COLUMNS` sidecars.
    --
    -- It is the most sidecars of one request, in the Fulu networking specification, §Helpers.
    --
    -- EthLib limits the blocks to `MAX_REQUEST_BLOCKS_DENEB` instead, as for blocks from Deneb.
    --
    -- So the limit never cuts a block.
    let blocks := itemsInRange Prod.fst request.startSlot request.count
      config.MAX_REQUEST_BLOCKS_DENEB.toNat history.blocks
    -- The source does not say what to serve for a requested column that the node does not hold.
    --
    -- EthLib chooses that the node skips it.
    .sidecars ((blocks.flatMap request.columnRow).filter (·.index ∈ history.columns))

/-- The held data column sidecars named by a request by root.

The caller gives the slot, root and index of each sidecar that the node holds.

The rule reads no epoch, and never answers ResourceUnavailable.

The source lets the caller skip sidecars before its minimum request epoch, the column window. -/
def serveColumnsByRoot {preset : Preset} {config : Config} (held : List ResponseSidecar)
    (request : DataColumnSidecarsByRootRequest preset config) : List ResponseSidecar :=
  -- Serve at most one sidecar for each occurrence of a pair in the request.
  --
  -- The source fixes no order by root.
  --
  -- EthLib follows the order of the identifiers and then the order of their column indices.
  request.data.toList.flatMap fun identifier =>
    identifier.columns.data.toList.filterMap fun index =>
      -- Use the first held match for the root and index, and skip the pair if there is none.
      --
      -- The source lets a node that misses a sidecar send fewer sidecars.
      held.find? fun sidecar => decide (identifier.blockRoot = sidecar.blockRoot ∧
        sidecar.index = index)

end EthLib.Consensus
