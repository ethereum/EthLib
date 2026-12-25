module

public import EthLib.Consensus.BeaconApi.Debug
public import EthLib.Consensus.BeaconApi.Duties
public import EthLib.Consensus.BeaconApi.Events
public import EthLib.Consensus.ForkChoice.FastConfirmation

/-!
# `Consensus.BeaconApi.ChainEvents`

The events that a beacon node sends when its fork choice changes.

A new head, a new finalized checkpoint and a reorganization follow from two stores.

The node sends the head event again when the payload of the head block arrives.

Each run of the fast confirmation rule sends the confirmed block, whether it changed or not.

The [event stream] gives the topics and the fields of each event.

[event stream]: https://github.com/ethereum/beacon-APIs/blob/0145e001d497de23313ea9263469f43077067afd/apis/eventstream/index.yaml
-/

@[expose] public section

namespace EthLib.Consensus.BeaconApi

open Lean Base Serialization.Ssz

variable {preset : Preset} {fork : Fork}

/-- A new head of the fork choice, with the status of its payload. -/
structure HeadEvent where
  /-- The slot of the head block. -/
  slot : Slot
  /-- The fork of the epoch of the head block, which gives the version of the event. -/
  fork : Fork
  /-- The root of the head block. -/
  block : Root
  /-- The state root of the head block. -/
  state : Root
  /-- The status of the payload of the head, full for a head block before Gloas. -/
  payloadStatus : PayloadStatus
  /-- Whether the head is in another epoch than the head before it. -/
  epochTransition : Bool
  /-- The root on which the attester duties of the epoch of the head depend. -/
  currentEpochDependentRoot : Root
  /-- The root on which the attester duties of the next epoch depend. -/
  nextEpochDependentRoot : Root
  /-- Whether the head node references a payload not yet verified. -/
  executionOptimistic : Bool
  deriving DecidableEq, Repr

/-- A new finalized checkpoint of the fork choice. -/
structure FinalizedCheckpointEvent where
  /-- The root of the block of the checkpoint. -/
  block : Root
  /-- The state root of that block. -/
  state : Root
  /-- The epoch of the checkpoint. -/
  epoch : Epoch
  /-- Whether the payload of that block is not yet verified. -/
  executionOptimistic : Bool
  deriving DecidableEq, Repr

/-- A new head that does not descend from the head before it. -/
structure ChainReorgEvent where
  /-- The slot of the new head. -/
  slot : Slot
  /-- The slots from the latest common ancestor of the two heads up to the old head.

The walk to that ancestor stops after as many steps as the slot of the old head. -/
  depth : UInt64
  /-- The root of the old head block. -/
  oldHeadBlock : Root
  /-- The root of the new head block. -/
  newHeadBlock : Root
  /-- The state root of the old head block. -/
  oldHeadState : Root
  /-- The state root of the new head block. -/
  newHeadState : Root
  /-- The epoch of the new head. -/
  epoch : Epoch
  /-- Whether the new head node references a payload not yet verified. -/
  executionOptimistic : Bool
  deriving DecidableEq, Repr

/-- One run of the fast confirmation rule. -/
structure FastConfirmationEvent where
  /-- The root of the most recent confirmed block. -/
  block : Root
  /-- The slot of that block. -/
  slot : Slot
  /-- The slot of the clock when the rule ran. -/
  currentSlot : Slot
  deriving DecidableEq, Repr

/-- An event of the fork choice. -/
inductive ChainEvent where
  /-- A new head, or the same head block with its payload. -/
  | head (event : HeadEvent)
  /-- A new finalized checkpoint. -/
  | finalizedCheckpoint (event : FinalizedCheckpointEvent)
  /-- A new head that does not descend from the old one. -/
  | chainReorg (event : ChainReorgEvent)
  /-- One run of the fast confirmation rule. -/
  | fastConfirmation (event : FastConfirmationEvent)
  deriving DecidableEq, Repr

namespace ChainEvent

/-- The topic of an event. -/
def topic : ChainEvent → EventTopic
  -- EthLib's choice: a new head goes on the head topic of version 2 only.
  --
  -- The source deprecates the first head topic in its favour.
  | .head _ => .headV2
  | .finalizedCheckpoint _ => .finalizedCheckpoint
  | .chainReorg _ => .chainReorg
  | .fastConfirmation _ => .fastConfirmation

/-- A root as the API writes it. -/
def rootJson (root : Root) : Json := .str (toHex ⟨root.toArray⟩)

/-- The fields of a head event, as JSON. -/
def headFields (e : HeadEvent) : Json :=
  -- The fields of the head example in the source.
  --
  -- A slot is a quoted decimal integer, and a root is hex after `0x`.
  .mkObj [("slot", uintJson e.slot), ("block", rootJson e.block),
    ("state", rootJson e.state), ("payload_status", .str (payloadStatusName e.payloadStatus)),
    ("epoch_transition", .bool e.epochTransition),
    ("current_epoch_dependent_root", rootJson e.currentEpochDependentRoot),
    ("next_epoch_dependent_root", rootJson e.nextEpochDependentRoot),
    ("execution_optimistic", .bool e.executionOptimistic)]

/-- The data of an event, as JSON. -/
def data : ChainEvent → Json
  -- The fields of each event are those of its example in the source.
  --
  -- A slot, an epoch or a depth is a quoted decimal integer, and a root is hex after `0x`.
  --
  -- The head event of version 2 puts its fields under the data key, beside the version.
  --
  -- EthLib's reading: the version is that of the fork of the head block, as is its data.
  | .head e => { version := e.fork.consensusVersion?, data := headFields e : ApiEnvelope }.toJson
  | .finalizedCheckpoint e =>
    .mkObj [("block", rootJson e.block), ("state", rootJson e.state), ("epoch", uintJson e.epoch),
      ("execution_optimistic", .bool e.executionOptimistic)]
  | .chainReorg e =>
    .mkObj [("slot", uintJson e.slot), ("depth", uintJson e.depth),
      ("old_head_block", rootJson e.oldHeadBlock), ("new_head_block", rootJson e.newHeadBlock),
      ("old_head_state", rootJson e.oldHeadState), ("new_head_state", rootJson e.newHeadState),
      ("epoch", uintJson e.epoch), ("execution_optimistic", .bool e.executionOptimistic)]
  -- The source: the confirmed block, its slot, and the slot of the clock when the rule ran.
  | .fastConfirmation e =>
    .mkObj [("block", rootJson e.block), ("slot", uintJson e.slot),
      ("current_slot", uintJson e.currentSlot)]

/-- The event of the stream that an event of the fork choice gives. -/
def toApiEvent (event : ChainEvent) : ApiEvent :=
  ⟨event.topic, event.data⟩

end ChainEvent

/-- Why the events of a change of the fork choice cannot be given. -/
inductive ChainEventError where
  /-- A read of a store fails. -/
  | forkChoice (fault : ForkChoiceError)
  /-- A dependent root of the head state cannot be read. -/
  | dependentRoot (fault : ErrorMessage)
  deriving Repr

/-- Whether a store holds a block and the block is an ancestor of a node.

It is false on a block that the store lacks. -/
def isHeldAncestor (fork : Fork) (store : Store preset) (node : ForkChoiceNode) (root : Root) :
    Except ForkChoiceError Bool :=
  -- The ancestor check needs the slot of the block, so it fails on a block the store lacks.
  if store.blocks.contains root then store.isAncestor fork node { root } else return false

/-- The slot of the latest ancestor of a block that is also an ancestor of a node.

The walk reads the store before a change, and the node is of the store after it.

It fails when the store before does not hold a block of the walk. -/
def commonAncestorSlot (fork : Fork) (before after : Store preset) (node : ForkChoiceNode) :
    Nat → Root → Except ForkChoiceError Slot
  -- No step left: the walk stops at the block it reached.
  | 0, root => return (← before.block root).slot
  | steps + 1, root => do
    let block ← before.block root
    -- A block that is an ancestor of the node is the common ancestor.
    if ← isHeldAncestor fork after node root then return block.slot
    -- Else the walk goes on from the parent block, with one step less.
    else commonAncestorSlot fork before after node steps block.parentRoot

/-- The head event of a head of a store, given the slot of the head before it. -/
def headEvent (config : Config) (store : Store preset)
    (optimistic : OptimisticStore preset fork) (genesisRoot : Root)
    (previousSlot : Slot) (head : ForkChoiceNode) : Except ChainEventError HeadEvent := do
  -- The head block and its post state at its own fork, which the store holds.
  let block ← (store.block head.root).mapError .forkChoice
  let ⟨_, state⟩ ← (store.forkedBlockState head.root).mapError .forkChoice
  -- The source: epoch is the epoch of the slot of the head block.
  let epoch := computeEpochAtSlot preset block.slot
  -- The fork of the head block, by its epoch.
  let headFork := blockFork config block
  -- The source: the current epoch dependent root is the root at slot start(epoch - 1) - 1.
  --
  -- Here start(e) is the first slot of epoch e.
  --
  -- The source: on underflow, before the first epoch or slot, the root of the genesis block.
  let current ← (dependentRoot state 1 epoch genesisRoot).mapError .dependentRoot
  -- The source: the next epoch dependent root is the root at slot start(epoch) - 1.
  --
  -- The attester duties of the epoch of the head and of the next one depend on these two roots.
  let next ← (dependentRoot state 0 epoch genesisRoot).mapError .dependentRoot
  -- The slot, the root and the state root of the head block.
  return { slot := block.slot, fork := headFork, block := head.root, state := block.stateRoot,
           -- The source: full for every head block before Gloas.
           --
           -- It is the status that the view of the fork choice gives the head node.
           payloadStatus := viewStatus store config fork head,
           -- The source does not define the epoch transition.
           --
           -- EthLib reads it as an epoch of the head other than the epoch of the old head.
           epochTransition := computeEpochAtSlot preset previousSlot != epoch,
           currentEpochDependentRoot := current, nextEpochDependentRoot := next,
           -- The source: whether the head node, with its payload status, is optimistic.
           executionOptimistic := isNodeExecutionOptimistic config optimistic head }

/-- Whether a head event follows a change of the head. -/
def headChanged (before after : ForkChoiceNode) : Bool :=
  -- A new head block gives a head event.
  --
  -- The source: the same head block gives a second one when its payload moves from empty to full.
  --
  -- The source leaves the other moves of the payload status optional; EthLib sends nothing.
  before.root != after.root ||
    (before.payloadStatus == .empty && after.payloadStatus == .full)

/-- The events of the fork choice that a change of its store gives, in order.

The optimistic store tells which payloads are not yet verified. -/
def chainEvents (config : Config) (optimistic : OptimisticStore preset fork) (genesisRoot : Root)
    (before after : Store preset) : Except ChainEventError (List ChainEvent) := do
  let lift {α : Type} (x : Except ForkChoiceError α) : Except ChainEventError α :=
    x.mapError .forkChoice
  -- The heads of the fork choice before and after the change.
  let oldHead ← lift (before.getHead config fork)
  let newHead ← lift (after.getHead config fork)
  let oldBlock ← lift (before.block oldHead.root)
  let mut events := []
  -- The source: a new head of the fork choice gives a head event.
  if headChanged oldHead newHead then
    let event ← headEvent config after optimistic genesisRoot oldBlock.slot newHead
    events := events ++ [.head event]
    -- The source: the node has reorganized its chain.
    --
    -- EthLib reads it as an old head block that is not an ancestor of the new head.
    --
    -- An invalid payload can remove the old head block, which is then no ancestor.
    unless ← lift (isHeldAncestor fork after newHead oldHead.root) do
      let newBlock ← lift (after.block newHead.root)
      -- The slot of the latest common ancestor of the two heads, walking up from the old head.
      --
      -- EthLib's bound: slot(old head) + 1 steps, enough to reach slot 0, as parents are earlier.
      let ancestor ← lift (commonAncestorSlot fork before after { root := newHead.root }
        (oldBlock.slot.toNat + 1) oldHead.root)
      -- The fields of the reorganization example, with depth = slot(old head) - slot(ancestor).
      --
      -- The source defines none of these fields.
      --
      -- The depth, and the slot and the epoch of the new head, are EthLib's reading.
      events := events ++ [.chainReorg {
        slot := newBlock.slot, depth := oldBlock.slot - ancestor,
        oldHeadBlock := oldHead.root, newHeadBlock := newHead.root,
        oldHeadState := oldBlock.stateRoot, newHeadState := newBlock.stateRoot,
        -- The epoch of the slot of the new head.
        epoch := computeEpochAtSlot preset newBlock.slot,
        -- The source: whether the new head node is optimistic.
        executionOptimistic := isNodeExecutionOptimistic config optimistic newHead }]
  -- The source: an update of the finalized checkpoint gives a finalized checkpoint event.
  if before.finalizedCheckpoint ≠ after.finalizedCheckpoint then
    let checkpoint := after.finalizedCheckpoint
    let block ← lift (after.block checkpoint.root)
    -- The root of the checkpoint block, its state root, the epoch and the optimistic flag.
    --
    -- EthLib's choice: a checkpoint resolves to the pending node of its block.
    events := events ++ [.finalizedCheckpoint {
      block := checkpoint.root, state := block.stateRoot, epoch := checkpoint.epoch,
      executionOptimistic := isExecutionOptimistic config optimistic checkpoint.root }]
  return events

/-- The event of one run of the fast confirmation rule, from its store after the run. -/
def fastConfirmationEvent (store : Store preset) (fcr : FastConfirmationStore)
    (currentSlot : Slot) : Except ForkChoiceError FastConfirmationEvent := do
  -- The source: the root and the slot of the most recent confirmed block.
  --
  -- The source: the slot of the clock at which the rule ran.
  return { block := fcr.confirmedRoot, slot := (← store.block fcr.confirmedRoot).slot, currentSlot }

end EthLib.Consensus.BeaconApi
