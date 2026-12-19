module

public import EthLib.Consensus.BeaconApi.Committees
public import EthLib.Consensus.BeaconApi.Identifiers
public import EthLib.Consensus.BeaconApi.StateQueries

/-!
# `Consensus.BeaconApi.Debug`

The answers of the Beacon API that show the tree of the fork choice and its leaves.

The [fork choice endpoint] gives one view per node of the tree, with its parent node.

The [node type] fixes the fields of a view.

Each block before Gloas has one node, which the source calls full, whatever the fork of the rule.

The [heads endpoint] gives the leaves of the tree, from Gloas as nodes, so a block can appear twice.

SOUNDNESS.md records how this module reads the points that the source leaves open.

[fork choice endpoint]: https://github.com/ethereum/beacon-APIs/blob/2178c8426a92d514d179a8c5ef7e00e948da3a50/apis/debug/fork_choice.v2.yaml
[node type]: https://github.com/ethereum/beacon-APIs/blob/2178c8426a92d514d179a8c5ef7e00e948da3a50/types/fork_choice.yaml
[heads endpoint]: https://github.com/ethereum/beacon-APIs/blob/64763d44e4ed09eef432c5b94d9688a444064b13/apis/debug/heads.v2.yaml
-/

@[expose] public section

namespace EthLib.Consensus.BeaconApi

open Lean Base Serialization.Ssz

variable {preset : Preset} {fork : Fork}

/-- Whether the execution chain that a node ends at is verified. -/
inductive ExecutionValidity where
  /-- The execution layer found the chain valid, or the store trusts it. -/
  | valid
  /-- The execution layer found the chain invalid. -/
  | invalid
  /-- The execution layer has not yet judged the chain. -/
  | optimistic
  deriving DecidableEq, Repr

/-- The name of a validity in the API. -/
def ExecutionValidity.name : ExecutionValidity → String
  | .valid => "valid"
  | .invalid => "invalid"
  | .optimistic => "optimistic"

/-- The name of a payload status in the API. -/
def payloadStatusName : PayloadStatus → String
  | .pending => "pending"
  | .empty => "empty"
  | .full => "full"

/-- The view of one node of the fork choice, as the API gives it. -/
structure ForkChoiceNodeView where
  /-- The slot of the block. -/
  slot : Slot
  /-- The root of the block. -/
  blockRoot : Root
  /-- The status of the payload of the node, full for every node of a block before Gloas. -/
  payloadStatus : PayloadStatus
  /-- The root of the block of the parent node. -/
  parentRoot : Root
  /-- The status of the payload of the parent node, or none when the tree does not hold it. -/
  parentPayloadStatus : Option PayloadStatus
  /-- The justified checkpoint of the state after the block. -/
  justifiedCheckpoint : Checkpoint
  /-- The finalized checkpoint of the state after the block. -/
  finalizedCheckpoint : Checkpoint
  /-- The weight of the node in Gwei. -/
  weight : Gwei
  /-- Whether the execution chain that the node ends at is verified. -/
  validity : ExecutionValidity
  /-- The block hash of the execution block that the node ends at. -/
  executionBlockHash : Hash32
  /-- The number of positions of the payload committee with a recorded vote. -/
  payloadAttesterCount : UInt64
  /-- The number of positions that vote that the payload came on time. -/
  payloadAvailabilityYesCount : UInt64
  /-- The number of positions that vote that the blob data is available. -/
  payloadDataAvailabilityYesCount : UInt64
  deriving DecidableEq, Repr

/-- The three counts of the votes of the payload committee for a block. -/
structure PtcCounts where
  /-- The number of positions with a recorded vote. -/
  attesterCount : UInt64
  /-- The number of positions that vote that the payload came on time. -/
  availabilityYesCount : UInt64
  /-- The number of positions that vote that the blob data is available. -/
  dataAvailabilityYesCount : UInt64
  deriving DecidableEq, Repr

/-- A leaf of the tree, as the heads endpoint gives it. -/
structure ChainHead where
  /-- The root of the block of the leaf. -/
  root : Root
  /-- The slot of that block. -/
  slot : Slot
  /-- The status of the payload of the leaf, as the API names it. -/
  payloadStatus : PayloadStatus
  /-- Whether the execution chain that the leaf ends at is not yet verified. -/
  executionOptimistic : Bool
  deriving DecidableEq, Repr

section Tree

variable (store : Store preset)

/-- Whether a node belongs to the tree of the store. -/
def isTreeNode (fork : Fork) (node : ForkChoiceNode) : Bool :=
  -- Its block must be in the store.
  store.blocks.contains node.root &&
    -- From Gloas, a full node needs the verified payload of its block.
    if .glamsterdam ≤ fork then
      node.payloadStatus != .full || store.isPayloadVerified node.root
    -- Before Gloas the node is pending, which stands for the block with its payload.
    else node.payloadStatus == .pending

/-- The nodes of the block with a root. -/
def blockNodes (fork : Fork) (root : Root) : List ForkChoiceNode :=
  -- The source: one node per pair of a block root and a payload status.
  --
  -- From Gloas: the pending and empty nodes, then the full node once the payload is verified.
  if .glamsterdam ≤ fork then
    { root } :: { root, payloadStatus := .empty } ::
      if store.isPayloadVerified root then [{ root, payloadStatus := .full }] else []
  -- The source: before Gloas a block has a single node, which the API calls full.
  --
  -- EthLib keeps it as the pending node, and the view shows it as full.
  else [{ root }]

/-- The nodes of the tree, block by block in the order of roots. -/
def treeNodes (fork : Fork) : List ForkChoiceNode :=
  -- The source fixes no order; EthLib lists the blocks in the order of their roots.
  store.blocks.keys.flatMap (blockNodes store fork)

/-- The parent of a node by the links of the tree, whether the tree holds it or not. -/
def parentLink (fork : Fork) (node : ForkChoiceNode) : Option ForkChoiceNode := do
  -- None when the store lacks the block of the node.
  let block ← store.blocks[node.root]?
  -- The source: from Gloas, the parent of an empty or a full node is the pending node of its block.
  if .glamsterdam ≤ fork ∧ node.payloadStatus ≠ .pending then return { root := node.root }
  -- Otherwise the parent is the node of the parent block that the block builds on.
  --
  -- None when the store lacks the parent block.
  let parent ← store.blocks[block.parentRoot]?
  return ⟨block.parentRoot, Store.parentPayloadStatus fork block parent⟩

/-- The parent of a node in the tree, or none when the tree does not hold it. -/
def treeParent (fork : Fork) (node : ForkChoiceNode) : Option ForkChoiceNode :=
  -- The source: null when the parent is not retained in the tree.
  (parentLink store fork node).filter (isTreeNode store fork)

/-- The fork of a block by the schedule: the fork of the epoch of its slot.

It is not read from the fork that the store holds the block with. -/
def blockFork (config : Config) (block : ForkedBeaconBlock preset) : Fork :=
  -- It can differ from the fork at which the store holds the block.
  config.consensusForkAtEpoch (computeEpochAtSlot preset block.slot)

/-- Whether the block with a root is from Gloas, under a rule from Gloas.

The fork of the rule must be from Gloas, and so must the fork of the block. -/
def isGloasBlock (config : Config) (fork : Fork) (root : Root) : Bool :=
  .glamsterdam ≤ fork &&
    (store.blocks[root]?).any fun block => .glamsterdam ≤ blockFork config block

/-- The status of a node, as the API names it. -/
def viewStatus (config : Config) (fork : Fork) (node : ForkChoiceNode) : PayloadStatus :=
  -- The source: each block before Gloas has a single full node.
  --
  -- The fork of the block decides it, not the fork of the rule.
  if isGloasBlock store config fork node.root then node.payloadStatus else .full

/-- Whether the API shows a node of the tree. -/
def isViewNode (config : Config) (fork : Fork) (node : ForkChoiceNode) : Bool :=
  -- From Gloas, every node of the block.
  isGloasBlock store config fork node.root ||
    -- The source: a block before Gloas has a single node, which the API calls full.
    --
    -- EthLib shows its pending node, which stands for the block with its payload.
    node.payloadStatus == .pending

/-- The nodes that the API shows, block by block in the order of roots. -/
def viewNodes (config : Config) (fork : Fork) : List ForkChoiceNode :=
  (treeNodes store fork).filter (isViewNode store config fork)

/-- The status of the parent of a node, as the API names it, or none when the tree lacks it. -/
def viewParentStatus (config : Config) (fork : Fork) (node : ForkChoiceNode) :
    Option PayloadStatus := do
  let parent ← parentLink store fork node
  -- From Gloas the parent node must belong to the tree.
  if isGloasBlock store config fork parent.root then
    if isTreeNode store fork parent then some parent.payloadStatus else none
  -- The source: a parent block before Gloas has a single node, which is full.
  else some .full

/-- Whether a node that the API shows has no child in the tree that it shows. -/
def isViewLeaf (config : Config) (fork : Fork) (node : ForkChoiceNode) :
    Except ForkChoiceError Bool :=
  -- From Gloas, a node without a child in the tree of the fork choice.
  if isGloasBlock store config fork node.root then
    return (← store.getNodeChildren fork node).isEmpty
  -- The single node of a block before Gloas has a child when some block builds on that block.
  else return !store.blocks.toList.any fun (_, block) => block.parentRoot = node.root

/-- The leaves of the tree that the API shows. -/
def viewLeaves (config : Config) (fork : Fork) : Except ForkChoiceError (List ForkChoiceNode) :=
  -- The source: the leaves of the tree of the fork choice, read as the nodes without a child.
  (viewNodes store config fork).filterM (isViewLeaf store config fork)

/-- The counts of a block from the votes in the store: zero before Gloas or for an unknown root. -/
def ptcCounts (config : Config) (fork : Fork) (root : Root) : PtcCounts :=
  -- The source: counts per position of the committee, so a member with two seats counts twice.
  --
  -- The source: the counts are the same for all nodes of a block.
  if .glamsterdam ≤ fork then
    -- The source: zero for a block before Gloas, whatever the fork of the rule.
    if isGloasBlock store config fork root then
      -- A block without recorded votes has no vote at any position.
      let noVotes := Array.replicate (ptcSize preset fork).toNat (none : Option Bool)
      let timely := (store.payloadTimelinessVote[root]?).getD noVotes
      let available := (store.payloadDataAvailabilityVote[root]?).getD noVotes
      -- The positions with a recorded vote.
      --
      -- A vote records both of its answers, so the positions of the timeliness votes are those.
      { attesterCount := UInt64.ofNat (timely.toList.countP (·.isSome))
        -- The positions that vote that the payload came on time.
        availabilityYesCount := UInt64.ofNat (timely.toList.countP (· == some true))
        -- The positions that vote that the blob data is available.
        dataAvailabilityYesCount := UInt64.ofNat (available.toList.countP (· == some true)) }
    -- A root that the store lacks also gets zero.
    else { attesterCount := 0, availabilityYesCount := 0, dataAvailabilityYesCount := 0 }
  -- The source: zero for a block before Gloas.
  else { attesterCount := 0, availabilityYesCount := 0, dataAvailabilityYesCount := 0 }

/-- The block hash of the execution block that a node of a block ends at, by its status. -/
def nodeBlockHash (status : PayloadStatus) (block : BeaconBlock preset fork) : Hash32 :=
  if gloas : .glamsterdam ≤ fork then
    let bid := (block.body.signedExecutionPayloadBid gloas).message
    -- The source: a full node gives the hash of the execution payload of its block.
    --
    -- From Gloas, EthLib reads that hash from the bid of the block.
    --
    -- A store from Gloas holds its blocks before Gloas in the same form, so they read it too.
    --
    -- The source: a pending or empty node from Gloas gives the parent block hash of the bid.
    if status = .full then bid.blockHash else bid.parentBlockHash
  -- The source: before Gloas every node is full, and gives the block hash of its payload.
  else if range : .bellatrix ≤ fork then
    (block.body.executionPayload ⟨range, Nat.lt_of_not_le gloas⟩).blockHash
  -- Before Bellatrix a block has no payload; EthLib's choice is the zero hash.
  else Vector.replicate 32 0

end Tree

/-- Whether the execution chain that a node ends at is optimistic.

It fails when the payload chain of the block cannot be read. -/
def nodeValidity (optimistic : OptimisticStore preset fork) (node : ForkChoiceNode) :
    Except ForkChoiceError ExecutionValidity := do
  -- The source: the validity of the chain that ends at the execution block hash of the node.
  --
  -- A pending or empty node from Gloas ends at the payload that its block builds on.
  --
  -- That payload is the second entry of the payload chain of the block.
  let ends ← if .glamsterdam ≤ fork ∧ node.payloadStatus ≠ .full then
      pure (← optimistic.payloadChain node.root)[1]?
    -- Before Gloas, and for a full node from Gloas, the chain ends at the payload of the block.
    else pure (some node.root)
  -- A payload outside the store came before the anchor, which is trusted, so it is valid.
  --
  -- EthLib never gives invalid, since the store drops the blocks on an invalid payload.
  return if ends.any optimistic.isOptimistic then .optimistic else .valid

/-- The view of a node of the tree, with the votes of the given tally. -/
def nodeView (config : Config) (store : Store preset)
    (optimistic : OptimisticStore preset fork) (tally : Except ForkChoiceError VoteTally)
    (node : ForkChoiceNode) :
    Except ForkChoiceError ForkChoiceNodeView := do
  -- The block and the state after it, each at its own fork.
  let block ← store.block node.root
  let ⟨_, state⟩ ← store.forkedBlockState node.root
  let status := viewStatus store config fork node
  -- The source: for an empty or a full node from Gloas, the parent root is the block root.
  --
  -- Otherwise it is the parent root of the block.
  let parentRoot :=
    if isGloasBlock store config fork node.root && node.payloadStatus != .pending then node.root
    else block.parentRoot
  let counts := ptcCounts store config fork node.root
  -- The fields that the node type of the source lists.
  return {
    slot := block.slot
    blockRoot := node.root
    payloadStatus := status
    parentRoot
    -- The source: null when the parent node is not in the tree.
    parentPayloadStatus := viewParentStatus store config fork node
    -- The source: the checkpoints recorded for the node.
    --
    -- EthLib reads them as those of the state after the block.
    justifiedCheckpoint := state.currentJustifiedCheckpoint
    finalizedCheckpoint := state.finalizedCheckpoint
    -- The source: the raw stored weight of the node.
    --
    -- EthLib gives the weight of the head computation, from the votes of the tally.
    weight := ← store.getWeight config fork tally node
    -- The execution block that the node ends at follows the status that the API names.
    validity := ← nodeValidity optimistic { root := node.root, payloadStatus := status }
    executionBlockHash := nodeBlockHash status block.value
    payloadAttesterCount := counts.attesterCount
    payloadAvailabilityYesCount := counts.availabilityYesCount
    payloadDataAvailabilityYesCount := counts.dataAvailabilityYesCount }

/-- The views of the nodes that the API shows, block by block in the order of roots. -/
def nodeViews (config : Config) (store : Store preset)
    (optimistic : OptimisticStore preset fork) : Except ForkChoiceError (List ForkChoiceNodeView) :=
  -- The weights read the votes of the justified state, tallied once and shared by every node.
  (viewNodes store config fork).mapM (nodeView config store optimistic (store.justifiedTally fork))

/-- The leaves of the tree that the API shows, one per node, with the status that the API names.

The source says a beacon node should give the status, which must be full before Gloas. -/
def chainHeads (config : Config) (store : Store preset)
    (optimistic : OptimisticStore preset fork) : Except ForkChoiceError (List ChainHead) := do
  let leaves ← viewLeaves store config fork
  -- The source: from Gloas a leaf is a node, so a block can be listed as empty and as full.
  leaves.mapM fun leaf => do
    let block ← store.block leaf.root
    -- The status that the API names, which the source requires to be full before Gloas.
    let status := viewStatus store config fork leaf
    -- The flag reads the execution chain that this node ends at.
    let validity ← nodeValidity optimistic { root := leaf.root, payloadStatus := status }
    return { root := leaf.root, slot := block.slot, payloadStatus := status,
             executionOptimistic := validity == .optimistic }

/-! ## Responses -/

/-- The JSON object of a checkpoint. -/
def checkpointJson (checkpoint : Checkpoint) : Json :=
  Json.mkObj [("epoch", uintJson checkpoint.epoch),
    ("root", .str (toHex ⟨checkpoint.root.toArray⟩))]

/-- The JSON object of a node view, with empty extra data. -/
def ForkChoiceNodeView.toJson (view : ForkChoiceNodeView) : Json :=
  -- The fields that the node type lists, each integer as a quoted decimal and each root as hex.
  --
  -- The source lets the extra data vary, or be an empty object; EthLib gives an empty object.
  Json.mkObj [
    ("slot", uintJson view.slot),
    ("block_root", .str (toHex ⟨view.blockRoot.toArray⟩)),
    ("payload_status", .str (payloadStatusName view.payloadStatus)),
    ("parent_root", .str (toHex ⟨view.parentRoot.toArray⟩)),
    ("parent_payload_status",
      (view.parentPayloadStatus.map fun status => Json.str (payloadStatusName status)).getD .null),
    ("justified_checkpoint", checkpointJson view.justifiedCheckpoint),
    ("finalized_checkpoint", checkpointJson view.finalizedCheckpoint),
    ("weight", uintJson view.weight),
    ("validity", .str view.validity.name),
    ("execution_block_hash", .str (toHex ⟨view.executionBlockHash.toArray⟩)),
    ("payload_attester_count", uintJson view.payloadAttesterCount),
    ("payload_availability_yes_count", uintJson view.payloadAvailabilityYesCount),
    ("payload_data_availability_yes_count", uintJson view.payloadDataAvailabilityYesCount),
    ("extra_data", Json.mkObj [])]

/-- The JSON object of a leaf. -/
def ChainHead.toJson (head : ChainHead) : Json :=
  Json.mkObj [("root", .str (toHex ⟨head.root.toArray⟩)), ("slot", uintJson head.slot),
    -- The source makes the status optional, but a beacon node should give it, so EthLib does.
    ("payload_status", .str (payloadStatusName head.payloadStatus)),
    ("execution_optimistic", .bool head.executionOptimistic)]

/-- The response of the fork choice endpoint, or the error with code 500. -/
def forkChoiceResponse (config : Config) (store : Store preset)
    (optimistic : OptimisticStore preset fork) : Except ErrorMessage ApiEnvelope := do
  -- Any failed read of the store gives code 500, the internal error that the source lists.
  let views ← (nodeViews config store optimistic).mapError fun _ =>
    internalError "no fork choice nodes"
  -- The source: the checkpoints of the store, the view of each node, and empty extra data.
  return { data := Json.mkObj [
    ("justified_checkpoint", checkpointJson store.justifiedCheckpoint),
    ("finalized_checkpoint", checkpointJson store.finalizedCheckpoint),
    ("fork_choice_nodes", .arr (views.map (·.toJson)).toArray),
    ("extra_data", Json.mkObj [])] }

/-- The response of the heads endpoint, or the error with code 500. -/
def chainHeadsResponse (config : Config) (store : Store preset)
    (optimistic : OptimisticStore preset fork) : Except ErrorMessage ApiEnvelope := do
  -- Any failed read of the store gives code 500, the internal error that the source lists.
  let heads ← (chainHeads config store optimistic).mapError fun _ => internalError "no chain heads"
  -- The source: the array of the heads under the data key.
  return { data := .arr (heads.map (·.toJson)).toArray }

end EthLib.Consensus.BeaconApi
