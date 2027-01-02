module

public import EthLib.Consensus.ForkChoice.Store
public import EthLib.Consensus.Transition.Execution

/-!
# `Consensus.ForkChoice.Optimistic`

A node may import a block before the execution layer has judged its payload.

The execution layer may later find that payload invalid.

It then names the latest valid payload of the chain, if it knows one.

The first invalid block is the child of the block with that payload, on the chain.

That block and every block that descends from it leave the store.

Their votes and their boost do not count, and no new block can build on them.

So the head falls back to the blocks that the execution layer has not found invalid.

From Gloas a payload arrives apart from its block, so an invalid payload leaves its block valid.

The blocks built on that payload leave.

Each block that commits to it stays without it, unless it descends from another one that has it.

A valid payload never turns invalid, unless the execution layer is faulty.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz

variable {preset : Preset} {fork : Fork}

/-- Whether a hash names the payload of a block as the latest valid one.

The zero hash names a block with the empty payload.

A block before Bellatrix has no payload, so the zero hash names it too. -/
def marksLatestValid (latestValidHash : Hash32) (block : BeaconBlock preset fork) : Bool :=
  -- From Bellatrix to Fulu the block carries its payload.
  if range : .bellatrix ≤ fork ∧ fork < .glamsterdam then
    let payload := block.body.executionPayload range
    -- The zero hash names the empty payload.
    if latestValidHash = Vector.replicate 32 0 then payload == .empty preset fork
    -- Any other hash names a payload that is not empty and has that block hash.
    else payload != .empty preset fork && payload.blockHash == latestValidHash
  -- A block with no payload in its body is named by the zero hash only.
  else latestValidHash = Vector.replicate 32 0

/-- All held roots whose bids commit to the payload with the given block hash. -/
def payloadRoots (gloas : .glamsterdam ≤ fork)
    (blocks : Std.TreeMap Root (BeaconBlock preset fork)) (hash : Hash32) : List Root :=
  -- The guide keeps one status per payload, so every bid that names it shares the verdict.
  blocks.keys.filter fun root => (blocks[root]?).any fun block =>
    (block.body.signedExecutionPayloadBid gloas).message.blockHash == hash

namespace Store

variable (store : Store preset fork)

/-- The first invalid block of a chain, from a known block and its child on the chain.

It is none when the walk leaves the store first. -/
def firstInvalidBlock (latestValidHash : Hash32) (child root : Root) :
    Except ForkChoiceError (Option Root) :=
  match _found : store.blocks[root]? with
  -- A block that the store does not hold ends the walk with none.
  | none => pure none
  | some block =>
    -- When the hash names the payload of the block, the first invalid block is its child.
    if marksLatestValid latestValidHash block then pure (some child)
    else
      -- Else the walk climbs to the parent, whose slot is lower.
      match _parentFound : store.blocks[block.parentRoot]? with
      | none => pure none
      | some parent =>
        if _lower : parent.slot < block.slot then
          firstInvalidBlock latestValidHash root block.parentRoot
        else throw (.parentSlotNotLower root)
termination_by (store.blocks[root]?.map (·.slot.toNat)).getD 0
decreasing_by
  simp only [_found, _parentFound, Option.map_some, Option.getD_some]
  exact UInt64.lt_iff_toNat_lt.mp _lower

/-- The store without the blocks of the given roots.

The votes for those blocks and their boost are dropped too.

So is every record kept by block root, such as the payloads and the votes of the payload committee.
-/
def removeBlocks (roots : List Root) : Store preset fork :=
  -- A root is kept when it is not among the roots given.
  let kept (root : Root) := !roots.contains root
  -- Each record kept by block root drops the removed roots, and so do the votes.
  --
  -- A boost of a removed block becomes the zero root.
  { store with
    blocks := store.blocks.filter fun root _ => kept root
    blockStates := store.blockStates.filter fun root _ => kept root
    blockTimeliness := store.blockTimeliness.filter fun root _ => kept root
    ptcTimeliness := fun gloas => (store.ptcTimeliness gloas).filter fun root _ => kept root
    unrealizedJustifications := store.unrealizedJustifications.filter fun root _ => kept root
    latestMessages := store.latestMessages.filter fun _ message => kept message.root
    proposerBoostRoot :=
      if kept store.proposerBoostRoot then store.proposerBoostRoot else Vector.replicate 32 0
    payloads := fun gloas => (store.payloads gloas).filter fun root _ => kept root
    payloadTimelinessVote := fun gloas =>
      (store.payloadTimelinessVote gloas).filter fun root _ => kept root
    payloadDataAvailabilityVote := fun gloas =>
      (store.payloadDataAvailabilityVote gloas).filter fun root _ => kept root }

/-- The store without a known block and every known block that descends from it.

An unknown root removes nothing. -/
def removeDescendants (first : Root) : Except ForkChoiceError (Store preset fork) := do
  -- An unknown root removes nothing.
  if !store.blocks.contains first then return store
  -- The known blocks that have the block as an ancestor, itself included.
  let removed ← store.blocks.keys.filterMapM fun known => do
    return if ← store.isAncestor { root := known } { root := first } then some known else none
  return store.removeBlocks removed

/-- From Gloas: the first block of a chain whose payload is invalid, from a block on the chain.

A candidate holds the earliest block found so far whose payload is invalid.

The result is the first invalid block only when the hash names a payload on the chain.

The execution layer promises that it does.

The result is none when the walk leaves the store first. -/
def firstInvalidPayload (gloas : .glamsterdam ≤ fork) (latestValidHash : Hash32)
    (candidate : Root) (child : BeaconBlock preset fork) :
    Except ForkChoiceError (Option Root) :=
  -- Each block names, in its bid, the hash of the payload on which it builds.
  --
  -- When that hash is the latest valid one, the candidate is the first invalid block.
  if (child.body.signedExecutionPayloadBid gloas).message.parentBlockHash = latestValidHash then
    pure (some candidate)
  else
    -- Otherwise the walk climbs to the parent of the block, whose slot is lower.
    match _parentFound : store.blocks[child.parentRoot]? with
    | none => pure none
    | some parent =>
      if _lower : parent.slot < child.slot then
        -- A block built on the payload of its parent makes that payload invalid too.
        --
        -- The parent then becomes the candidate.
        if parentPayloadStatus child parent = .full then
          firstInvalidPayload gloas latestValidHash child.parentRoot parent
        -- A block built on its parent without the payload leaves that payload off the chain.
        else firstInvalidPayload gloas latestValidHash candidate parent
      else throw (.parentSlotNotLower child.parentRoot)
termination_by child.slot.toNat
decreasing_by
  all_goals exact UInt64.lt_iff_toNat_lt.mp _lower

/-- From Gloas: the store without the payload of a block and every block built on that payload.

A block built on it is a known block whose bid builds on that payload.

Those blocks, and every block that descends from one of them, leave the store with their records.

The votes for the block with its payload are dropped, so their weight reaches no ancestor.

The block itself stays, without its payload, since its state does not depend on it.

An unknown root removes nothing. -/
def removeFullDescendants (gloas : .glamsterdam ≤ fork) (first : Root) :
    Except ForkChoiceError (Store preset fork) := do
  -- An unknown root removes nothing.
  if !store.blocks.contains first then return store
  -- The known blocks that have the full node of the block as an ancestor.
  let removed ← store.blocks.keys.filterMapM fun known => do
    return if ← store.isAncestor { root := known } { root := first, payloadStatus := .full } then
        some known else none
  let kept := store.removeBlocks removed
  -- The votes for the block with its payload, and its payload, are dropped too.
  return { kept with
    latestMessages := kept.latestMessages.filter fun _ message =>
      !(message.root == first && message.payloadPresent gloas)
    payloads := fun _ => (kept.payloads gloas).filter fun root _ => root != first }

/-- The held roots whose bids name the payload at the first invalid root.

A root that the store lacks must be the reported block's, which supplies only its payload hash. -/
def rootsOfPayload (gloas : .glamsterdam ≤ fork) (first : Root)
    (reported : BeaconBlock preset fork) : List Root :=
  -- Only the reported block can be a candidate outside the store.
  let block := match store.blocks[first]? with
    | some held => held
    | none => reported
  payloadRoots gloas store.blocks (block.body.signedExecutionPayloadBid gloas).message.blockHash

/-- From Gloas, an invalid verdict applies to every occurrence of the first invalid payload.

At import a null latest valid hash rejects only the envelope, so the caller skips this rule. -/
def invalidPayloadRoots (gloas : .glamsterdam ≤ fork) (root : Root)
    (block : BeaconBlock preset fork) (latestValidHash : Option Hash32) :
    Except ForkChoiceError (List Root) := do
  let bid := (block.body.signedExecutionPayloadBid gloas).message
  -- A later verdict without a hash invalidates the reported payload itself.
  let some hash := latestValidHash | return payloadRoots gloas store.blocks bid.blockHash
  -- EthLib ignores a verdict that names the reported payload itself as valid.
  if bid.blockHash = hash then return []
  -- EthLib walks the payload chain to find the child of the latest valid payload.
  --
  -- If the walk finds none, use the reported block.
  let first := (← store.firstInvalidPayload gloas hash root block).getD root
  return store.rootsOfPayload gloas first block

/-- The store after the execution layer finds a payload invalid.

Before Gloas the first invalid block leaves with its descendants.

From Gloas every held full node of the first invalid payload leaves with its descendants.

If the justified block leaves, the head fails. -/
def onInvalidPayload (block : BeaconBlock preset fork) (latestValidHash : Option Hash32) :
    Except ForkChoiceError (Store preset fork) := do
  let root ← (SszType.hashTreeRoot block).mapError .ssz
  if gloas : .glamsterdam ≤ fork then
    -- Find all commitments before removing any branch.
    let firsts ← store.invalidPayloadRoots gloas root block latestValidHash
    -- Drop each full node, its descendants and their votes.
    return ← firsts.foldlM (fun acc first => acc.removeFullDescendants gloas first) store
  -- Before Gloas the first invalid block leaves with its descendants and their votes.
  --
  -- Without a hash the first invalid block is the reported block, known or new.
  let first ← match latestValidHash with
    | none => pure (some root)
    | some hash =>
      -- A hash that names the payload of the block itself removes nothing.
      if marksLatestValid hash block then pure none
      -- Take the child of the block with that payload, or the reported block if none matches.
      --
      -- A hash off the chain or above the reported block cannot match.
      --
      -- The zero hash names an empty payload, which an anchor after the merge can lack.
      --
      -- EthLib then takes the reported block itself.
      else pure (some ((← store.firstInvalidBlock hash root block.parentRoot).getD root))
  -- That block and every known block that descends from it leave the store.
  match first with
  | none => return store
  | some first => store.removeDescendants first

end Store

end EthLib.Consensus
