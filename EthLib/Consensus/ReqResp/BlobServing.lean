module

public import EthLib.Consensus.ReqResp.Serving

/-!
# `Consensus.ReqResp.BlobServing`

What a node serves to a request for blob sidecars by range, from Deneb.

[EIP-4844] adds the blob sidecars.

The rules are §BlobSidecarsByRange v1 of the Deneb text, with the limits of Electra.

From Fulu, the range of blob sidecars ends at the Fulu epoch, exclusive, and columns follow.

[EIP-4844]: https://eips.ethereum.org/EIPS/eip-4844#networking
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset}

/-- The first slot of epoch `max(e - m, d)`, from which a node must keep and serve blob sidecars.

Here `e` is the current epoch, `m` the minimum number of epochs to serve, and `d` the Deneb epoch.

The window is in the Deneb networking specification, §BlobSidecarsByRange v1.

It fails when the first slot has no 64-bit value. -/
def blobRequestWindowStart (config : Config) (currentEpoch : Epoch) : Except ArithError Slot :=
  -- The number `m` is `MIN_EPOCHS_FOR_BLOB_SIDECARS_REQUESTS`.
  --
  -- The Fulu text deprecates the protocol at epoch `f + m`.
  --
  -- Until then, its range is `[min(e - m, f), f)`, which has this start when `d ≤ e - m < f`.
  --
  -- Near genesis, fewer than `m` epochs have passed, and the source would underflow.
  --
  -- There `e - m` stops at 0, so the window starts at the Deneb epoch.
  let recent := saturatingSub currentEpoch config.MIN_EPOCHS_FOR_BLOB_SIDECARS_REQUESTS
  -- On a network without Deneb, its epoch is `FAR_FUTURE_EPOCH`, and the first slot overflows.
  computeStartSlotAtEpoch preset (max recent config.DENEB_FORK_EPOCH)

/-- The blob sidecars of its chain that a node holds. -/
structure BlobHistory where
  /-- The slot from which the node holds the blob sidecars of every block of its chain. -/
  earliestAvailableSlot : Slot
  /-- The slot, the root and the number of blobs of each block whose blob sidecars the node holds.

  From Fulu, no block at or after the Fulu epoch is in the list, since such blocks have columns.

  The theorems assume that the slots increase. -/
  blocks : List (Slot × Root × Nat)
  deriving DecidableEq, Repr

/-- The blob sidecars of one block, given by its slot, its root and its number of blobs.

They are in increasing order of index, from index 0. -/
def BlobHistory.blobRow (block : Slot × Root × Nat) : List ResponseSidecar :=
  (List.range block.2.2).map fun index =>
    { slot := block.1, blockRoot := block.2.1, index := index.toUInt64 }

/-- The answer of a node to a request for blob sidecars by range. -/
inductive BlobsByRangeAnswer where
  /-- The sidecars of the response. -/
  | sidecars (sidecars : List ResponseSidecar)
  /-- The error ResourceUnavailable: the node does not hold the start of the range. -/
  | resourceUnavailable
  deriving DecidableEq, Repr

/-- The answer of a node to a request for blob sidecars by range, at a fork.

EthLib answers ResourceUnavailable to a range below the earliest available slot, as for blocks.

EthLib refuses the whole range, even when the node holds its later blocks.

Otherwise it serves every blob sidecar of the blocks in the range, in order, in whole blocks. -/
def serveBlobsByRange (config : Config) (fork : Base.Fork) (history : BlobHistory)
    (request : BlobSidecarsByRangeRequest) : BlobsByRangeAnswer :=
  -- The source says that a node which cannot serve the range should answer ResourceUnavailable.
  if request.startSlot < history.earliestAvailableSlot then .resourceUnavailable
  else
    -- The blocks of the range, with no limit on blocks beyond the count of the request.
    let blocks := itemsInRange Prod.fst request.startSlot request.count request.count.toNat
      history.blocks
    -- The source caps a response at the most blob sidecars of one request, for the fork.
    --
    -- It also asks for every sidecar of each served block, so the cap never cuts a block.
    --
    -- The source asks for consecutive blocks.
    --
    -- So the node stops at the first block that does not fit.
    --
    -- EthLib serves as many whole blocks as fit.
    .sidecars (wholeRowsWithin (computeMaxRequestBlobSidecars config fork)
      (blocks.map BlobHistory.blobRow))

end EthLib.Consensus
