module

public import EthLib.Consensus.Accessors
public import EthLib.Consensus.ForkSchedule
public import EthLib.Consensus.ReqResp.Validity
public import EthLib.Consensus.Transition.Basic

/-!
# `Consensus.ReqResp.Serving`

What a node serves to requests for blocks by range or by head, and how it backfills blocks.

A node holds the blocks of its chain from its earliest available slot.

A range request that starts below that slot gets ResourceUnavailable.

It must hold the blocks of the recent epochs of block requests, and those from its finalized epoch.

A node that starts from a checkpoint backfills the blocks before it, down from the anchor block.

Each backfilled block is the parent of the block after it, and carries its proposer's signature.

From Fulu, the status of a node gives the earliest slot that it serves.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz

variable {preset : Preset} {fork : Base.Fork}

/-! ## The items of a range -/

/-- The items of a list that answer a request for a range of slots, up to a limit.

The given function reads the slot of each item.

The caller passes the items in increasing order of slot, and the answer keeps that order. -/
def itemsInRange {α : Type} (slotOf : α → Slot) (startSlot : Slot) (count : UInt64) (limit : Nat)
    (items : List α) : List α :=
  -- The items from the start slot, while they lie in the range.
  let fromStart := items.dropWhile (fun item => slotOf item < startSlot)
  let inRange := fromStart.takeWhile (fun item => InCountRange startSlot count (slotOf item))
  -- At most the count of the request, and at most the limit.
  inRange.take (min count.toNat limit)

/-! ## Serving blocks by range -/

/-- The blocks of its chain that a node holds, from its earliest available slot.

The model assumes the blocks in increasing order of slot; the theorems take it as a hypothesis. -/
structure BlockHistory where
  /-- The slot from which the node holds every block of its chain. -/
  earliestAvailableSlot : Slot
  /-- The blocks that the node holds, assumed in increasing order of slot. -/
  blocks : List ResponseBlock
  deriving DecidableEq, Repr

/-- The answer of a node to a request for blocks by range. -/
inductive BlocksByRangeAnswer where
  /-- The blocks of the response. -/
  | blocks (blocks : List ResponseBlock)
  /-- The error ResourceUnavailable: the node does not hold the start of the range. -/
  | resourceUnavailable
  deriving DecidableEq, Repr

/-- The answer of a node to a request for blocks by range, at a fork.

A range that starts below the earliest available slot gets ResourceUnavailable.

Otherwise the answer is the blocks of the range, in order, up to the count and the request limit. -/
def serveBlocksByRange (config : Config) (fork : Base.Fork) (history : BlockHistory)
    (request : BeaconBlocksByRangeRequest) : BlocksByRangeAnswer :=
  -- The node does not hold the blocks before its earliest available slot.
  if request.startSlot < history.earliestAvailableSlot then .resourceUnavailable
  -- Else the blocks of the range, at most the count of the request and the limit of the fork.
  else .blocks (itemsInRange ResponseBlock.slot request.startSlot request.count
    (config.maxRequestBlocks fork).toNat history.blocks)

/-- The first slot of the epochs of block requests; the caller passes the fork of the current epoch.

It is the first slot of epoch `max(0, e - m)`, for the current epoch `e` and `m` epochs of requests.

It fails when the epochs of block requests or the first slot have no 64-bit value. -/
def blockRequestWindowStart (config : Config) (fork : Base.Fork) (currentEpoch : Epoch) :
    Except ArithError Slot := do
  -- `max(GENESIS_EPOCH, e - m)`, for the current epoch `e` and the epochs `m` of block requests.
  --
  -- The genesis epoch is 0, so this is `e - m`, stopping at 0.
  let minEpochs ← config.computeMinEpochsForBlockRequests fork
  computeStartSlotAtEpoch preset (saturatingSub currentEpoch minEpochs)

/-- The first slot whose block a node must serve; the caller passes the fork of the current epoch.

It is the first slot of epoch `max(0, e - m)`, for the current epoch `e` and `m` epochs of requests.

It is the first slot of the finalized epoch when that slot is lower.

It fails when the epochs of block requests or a first slot have no 64-bit value. -/
def requiredEarliestSlot (config : Config) (fork : Base.Fork)
    (currentEpoch finalizedEpoch : Epoch) : Except ArithError Slot := do
  -- The first slot of the epochs of block requests.
  let windowStart ← blockRequestWindowStart (preset := preset) config fork currentEpoch
  -- The blocks after the finalized checkpoint are those after the first slot of its epoch.
  let finalizedStart ← computeStartSlotAtEpoch preset finalizedEpoch
  -- The lower of the two first slots.
  return if windowStart ≤ finalizedStart then windowStart else finalizedStart

/-! ## Serving blocks by head -/

/-- The held blocks along the ancestry of a root, newest first, at most `remaining` of them.

The walk stops at a block it does not hold or that lies below the given first slot.

The optional slot is that of the child; each block must lie below it. -/
def blocksByHeadFrom (lookup : Root → Option ResponseBlock) (earliestSlot : Slot) :
    (remaining : Nat) → (root : Root) → (childSlot : Option Slot) → List ResponseBlock
  | 0, _, _ => []
  | remaining + 1, root, childSlot =>
    -- A missing block ends the response.
    match lookup root with
    | none => []
    | some block =>
      -- The block must have the root it is held under, and lie at or after the first slot.
      --
      -- A parent must be below its child.
      if block.root = root ∧ earliestSlot ≤ block.slot ∧
          childSlot.all (fun slot => block.slot < slot) = true then
        -- The next block is the parent of this one.
        block :: blocksByHeadFrom lookup earliestSlot remaining block.parentRoot (some block.slot)
      else []

/-- The answer of a node to a request for blocks by head, a protocol of Fulu.

The caller passes the fork of the current epoch, and the blocks that the node holds by root.

It fails when the first slot of the epochs of block requests has no 64-bit value. -/
def serveBlocksByHead (config : Config) (fork : Base.Fork) (lookup : Root → Option ResponseBlock)
    (currentEpoch : Epoch) (request : BeaconBlocksByHeadRequest) :
    Except ArithError (List ResponseBlock) := do
  -- The first slot of the epochs that clients must serve.
  --
  -- The walk stops before an ancestor below it, and a head below it gets no blocks.
  let windowStart ← blockRequestWindowStart (preset := preset) config fork currentEpoch
  -- Start at the requested root and serve at most the count and the Deneb request limit.
  return blocksByHeadFrom lookup windowStart
    (min request.count.toNat config.MAX_REQUEST_BLOCKS_DENEB.toNat) request.beaconRoot none

/-! ## Backfill -/

/-- Why a backfilled block is rejected. -/
inductive BackfillError where
  /-- A root cannot be computed. -/
  | ssz (error : Err)
  /-- The proposer of a block is not a validator of the state. -/
  | accessor (error : AccessorError)
  /-- A block does not have the root that the block after it names as its parent.

  The error gives the expected root, then the root of the block. -/
  | unexpectedRoot (expected actual : Root)
  /-- A block is not at a lower slot than the block after it.

  The error gives the slot of the block, then the slot of the block after it. -/
  | notLower (slot childSlot : Slot)
  /-- The signature of the proposer of the block with the root does not verify. -/
  | invalidSignature (root : Root)
  deriving Repr

/-- One backfilled block: it is the parent of the block after it, and its proposer signed it.

The state is the anchor state, which holds the key of the proposer.

The genesis block has no proposer, so its signature is not checked.

The fork of the block chooses the scheme: BLS before PQ, leanXMSS from PQ.

The key is the one that the anchor state holds.

At PQ, the BLS key field of each validator of an anchor state holds no BLS key.

It holds the request form of the leanXMSS key of that validator.

Its first byte is zero, so it is no compressed BLS key.

So with such an anchor a block before PQ fails, and no rule of the specification covers this.

The result is what a response check reads from the block. -/
def backfillBlock {blockFork : Base.Fork} (config : Config) (checks : SignatureChecks)
    (anchorState : BeaconState preset fork) (expected : Root) (childSlot : Slot)
    (signed : SignedBeaconBlock preset blockFork) : Except BackfillError ResponseBlock := do
  let block ← (ResponseBlock.ofSigned signed).mapError .ssz
  -- The block is the parent that the block after it names, at a lower slot.
  unless block.root = expected do throw (.unexpectedRoot expected block.root)
  unless block.slot < childSlot do throw (.notLower block.slot childSlot)
  -- The genesis block carries no signature of a proposer.
  if block.slot = GENESIS_SLOT then return block
  -- The proposer signs at the fork version of the epoch of the block.
  let proposer ← (getValidator anchorState signed.message.proposerIndex).mapError .accessor
  let version := config.computeForkVersion (computeEpochAtSlot preset signed.message.slot)
  let domain ← (computeDomain config DOMAIN_BEACON_PROPOSER version
    anchorState.genesisValidatorsRoot).mapError .ssz
  let signingRoot ← (computeSigningRoot signed.message domain).mapError .ssz
  -- The signature is BLS before PQ, and leanXMSS from PQ.
  unless checks.verifyAt proposer.pubkey proposer.xmssPubkey signingRoot signed.signature
      signed.xmssSignature do
    throw (.invalidSignature block.root)
  return block

/-- The backfill of blocks, newest first, below a block with a parent root and a slot.

The result lists the blocks in increasing order of slot. -/
def backfillBlocks (config : Config) (checks : SignatureChecks)
    (anchorState : BeaconState preset fork) :
    (expectedRoot : Root) → (childSlot : Slot) →
      (blocks : List ((blockFork : Base.Fork) × SignedBeaconBlock preset blockFork)) →
      Except BackfillError (List ResponseBlock)
  | _, _, [] => pure []
  | expectedRoot, childSlot, ⟨_, signed⟩ :: older => do
    -- The newest block is the parent of the block above, and the next one is its own parent.
    let block ← backfillBlock config checks anchorState expectedRoot childSlot signed
    let earlier ← backfillBlocks config checks anchorState block.parentRoot block.slot older
    return earlier ++ [block]

/-- The backfill below the anchor block: the newest block is the parent of the anchor block.

The anchor block is the latest block header of the anchor state; the node holds it already. -/
def backfillFromAnchor (config : Config) (checks : SignatureChecks)
    (anchorState : BeaconState preset fork)
    (blocks : List ((blockFork : Base.Fork) × SignedBeaconBlock preset blockFork)) :
    Except BackfillError (List ResponseBlock) :=
  let anchor := anchorState.latestBlockHeader
  backfillBlocks config checks anchorState anchor.parentRoot anchor.slot blocks

/-! ## The earliest available slot of a status -/

/-- From Fulu: the earliest available slot that a node gives in its status.

It is the slot of its earliest block, from which it serves all blocks.

A node that serves all blocks of the retention period of sidecars, but not all sidecars, differs.

It gives the earliest slot from which it serves all sidecars instead.

The caller passes the retention start: the earlier start of the blob and column retention periods.

A node that lacks blocks of that period gives its earliest block, a case the source leaves open. -/
def advertisedEarliestSlot (blockEarliest sidecarEarliest retentionStart : Slot) : Slot :=
  -- All blocks of the retention period, but not all its sidecars: the earliest slot of sidecars.
  if blockEarliest ≤ retentionStart ∧ retentionStart < sidecarEarliest then sidecarEarliest
  -- Otherwise the slot of the earliest block.
  else blockEarliest

end EthLib.Consensus
