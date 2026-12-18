module

public import EthLib.Consensus.ForkChoice.Handlers
public import EthLib.Consensus.HonestProposer
public import EthLib.Engine.ExecutionEngine
public import EthLib.Engine.ForkchoiceUpdated

/-!
# `Engine.PreparePayload`

What an honest proposer asks of the execution layer before it proposes a block.

This module covers Bellatrix to PQ.

The proposer sends a forkchoice update with payload attributes.

The execution layer then builds a payload on the head of the update, with those attributes.

The call to the execution layer, and the payload that it builds, are not specified here.
-/

@[expose] public section

namespace EthLib.Engine

open EthLib.Base
open EthLib.Consensus
open Serialization.Ssz.SszType

variable {preset : Preset} {fork : Fork}

/-! ## The terminal block of proof of work -/

/-- The block of a chain of proof of work with a hash, if the chain holds one.

The chain is a list of blocks, read in order, each found by its own hash.

A hash that two blocks share finds the first of them. -/
def findPowBlock (powChain : List PowBlock) (hash : Hash32) : Option PowBlock :=
  powChain.find? (·.blockHash = hash)

/-- From Bellatrix: the first block of a chain of proof of work that is a valid terminal block.

The blocks are read in the order of the list, so of two blocks that both qualify, the first counts.

The two conditions on the total difficulty are those of [EIP-3675].

[EIP-3675]: https://github.com/ethereum/EIPs/blob/46976b2a9bf99f727fb87dc8c809e3a3cdc6b445/EIPS/eip-3675.md#definitions
-/
def getPowBlockAtTerminalTotalDifficulty (config : Config) (powChain : List PowBlock) :
    Except ProposerError (Option PowBlock) :=
  go powChain
where
  /-- The search over the blocks that remain. -/
  go : List PowBlock → Except ProposerError (Option PowBlock)
    -- No block of the chain qualifies, so there is no terminal block yet.
    | [] => .ok none
    | block :: rest =>
      -- EIP-3675: the total difficulty of the block is at least `TERMINAL_TOTAL_DIFFICULTY`.
      if config.TERMINAL_TOTAL_DIFFICULTY ≤ block.totalDifficulty then
        -- Not in EIP-3675: a block whose parent hash is zero has no parent.
        --
        -- So reaching the difficulty suffices.
        if block.parentHash = ZERO_HASH then .ok (some block)
        else
          match findPowBlock powChain block.parentHash with
          -- Not in EIP-3675: a block that reaches the difficulty with no known parent is an error.
          | none => .error (.unknownPowBlock block.parentHash)
          -- EIP-3675: the total difficulty of its parent is below `TERMINAL_TOTAL_DIFFICULTY`.
          | some parent =>
            if isValidTerminalPowBlock config block parent then .ok (some block) else go rest
      else go rest

/-- From Bellatrix: the terminal block of proof of work.

The search fails on a block that reaches the difficulty when the chain does not hold its parent. -/
def getTerminalPowBlock (config : Config) (powChain : List PowBlock) :
    Except ProposerError (Option PowBlock) :=
  -- EIP-3675: `TERMINAL_BLOCK_HASH`, when set, designates the terminal PoW block.
  --
  -- It takes precedence over the search by difficulty, and gives the block of the chain with it.
  if config.TERMINAL_BLOCK_HASH ≠ EMPTY_BLOCK_HASH then
    .ok (findPowBlock powChain config.TERMINAL_BLOCK_HASH)
  -- Otherwise it is the first valid terminal block of the chain.
  else getPowBlockAtTerminalTotalDifficulty config powChain

/-! ## The forkchoice update of a proposer -/

/-- From Bellatrix to Fulu: the head of the forkchoice update of a proposer, if it asks for one.

The search for that block can fail, when a block that reaches the difficulty has no known parent. -/
def payloadHeadBlockHash (config : Config) (state : BeaconState preset fork)
    (bellatrix : .bellatrix ≤ fork ∧ fork < .glamsterdam) (powChain : List PowBlock) :
    Except ProposerError (Option Hash32) :=
  -- After the merge, the head is the block hash of the latest payload header of the state.
  --
  -- From Capella the merge is complete, so the head is that hash without the check.
  if .shapella ≤ fork ∨ isMergeTransitionComplete state bellatrix = true then
    .ok (some (state.latestExecutionPayloadHeader bellatrix).blockHash)
  -- Before the merge, a configured terminal block hash asks for nothing until its activation epoch.
  --
  -- That epoch is a configuration value of the consensus layer, not of EIP-3675.
  else if config.TERMINAL_BLOCK_HASH ≠ EMPTY_BLOCK_HASH ∧
      getCurrentEpoch state < config.TERMINAL_BLOCK_HASH_ACTIVATION_EPOCH then .ok none
  -- Otherwise the head is the terminal PoW block, which the payload builds on to mark the merge.
  --
  -- Without a terminal block yet, the proposer asks for nothing.
  else (getTerminalPowBlock config powChain).map (·.map (·.blockHash))

/-- From Capella: the withdrawals of the payload attributes, which the state expects.

It fails when the expected withdrawals fail. -/
def payloadAttributesWithdrawals (state : BeaconState preset fork) :
    Except ProposerError (Since .shapella fork (List Execution.Blocks.Withdrawal)) :=
  if capella : .shapella ≤ fork then do
    let expected ← (getExpectedWithdrawals state capella).mapError .transition
    return fun _ => expected.withdrawals.toList.map executionWithdrawal
  else .ok fun later => absurd later capella

/-- From Deneb: the root of the parent beacon block, that of the latest block header of the state.

It fails when the header cannot be hashed. -/
def payloadAttributesParentRoot (state : BeaconState preset fork) :
    Except ProposerError (Since .dencun fork Hash32) :=
  if deneb : .dencun ≤ fork then do
    let root ← (hashTreeRoot state.latestBlockHeader).mapError .ssz
    return fun _ => root
  else .ok fun later => absurd later deneb

/-- From Bellatrix to Fulu: the forkchoice update of a proposer, with its payload attributes.

It has no value when the proposer asks for nothing, before the merge.

It fails when the head fails, a 64-bit operation overflows, or the mix, withdrawals or root fail. -/
def prepareExecutionPayload (config : Config) (state : BeaconState preset fork)
    (bellatrix : .bellatrix ≤ fork ∧ fork < .glamsterdam)
    (safeBlockHash finalizedBlockHash : Hash32)
    (suggestedFeeRecipient : ExecutionAddress) (powChain : List PowBlock) :
    Except ProposerError (Option (ForkchoiceState × PayloadAttributes fork)) := do
  -- The state is the state of the slot of the proposal, before its block.
  --
  -- The head of the update is the parent of its payload.
  match ← payloadHeadBlockHash config state bellatrix powChain with
  | none => return none
  | some headBlockHash =>
    -- The timestamp is the time of the slot of the state.
    let timestamp ← (computeTimeAtSlot config state.genesisTime state.slot).mapError .arith
    -- The RANDAO mix is that of the current epoch of the state.
    let prevRandao ← (getRandaoMix state (getCurrentEpoch state)).mapError .accessor
    -- From Capella, the withdrawals that the state expects of the next payload.
    let withdrawals ← payloadAttributesWithdrawals state
    -- From Deneb, the root of the latest block header of the state, the parent of the block.
    let parentBeaconBlockRoot ← payloadAttributesParentRoot state
    -- The head, then the safe and the finalized block that the caller gives.
    --
    -- The safe and the finalized block come from the fork choice, through the caller.
    --
    -- The caller reads the finalized block from the store.
    --
    -- The finalized block is the payload of the finalized beacon block.
    --
    -- The fee recipient is the one that the proposer suggests.
    return some ({ headBlockHash, safeBlockHash, finalizedBlockHash }, {
      timestamp, prevRandao, suggestedFeeRecipient, withdrawals, parentBeaconBlockRoot
      -- The fields from Gloas have no value before Gloas.
      slotNumber := fun gloas => absurd gloas (Nat.not_le_of_lt bellatrix.2)
      targetGasLimit := fun gloas => absurd gloas (Nat.not_le_of_lt bellatrix.2) })

/-! ## The forkchoice update of a proposer, from Gloas -/

/-- From Gloas: the parent on which a proposer builds its payload. -/
structure PayloadParent (preset : Preset) (fork : Fork) where
  /-- The state that the payload attributes read. -/
  state : BeaconState preset fork
  /-- The withdrawals of the payload. -/
  withdrawals : Array Consensus.Withdrawal
  /-- The block hash at the head of the forkchoice update. -/
  headBlockHash : Hash32

/-- From Gloas: the parent on which a proposer builds, and the withdrawals of its payload.

A block and its payload arrive apart, so the proposer chooses the full or the empty parent node.

The result is the state that the attributes read, the withdrawals and the head of the update.

It fails when the choice fails, or when the store holds no payload to build on.

It also fails when that payload or its withdrawals fail. -/
def payloadParentGloas (config : Config) (checks : SignatureChecks) (store : Store preset)
    (head : ForkChoiceNode) (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork) :
    Except ProposerError (PayloadParent preset fork) := do
  -- The latest bid of the state, read before any payload applies.
  let parentBid := state.latestExecutionPayloadBid gloas
  -- The fork choice says, at the slot of the proposal, whether to build on the full head.
  --
  -- The bid of the block is made at that slot.
  --
  -- So a payload prepared in the slot before agrees with the bid.
  --
  -- The view of the committee on the parent can change until that slot.
  --
  -- So the proposer should prepare again once the votes of the committee on the parent are in.
  if ← (store.shouldBuildOnFull head state.slot).mapError .forkChoice then
    -- The payload that the store holds for the block of the head; none is an error.
    let envelope ← (store.payload head.root).mapError .forkChoice
    -- That payload applies to a copy of the state, before the withdrawals are computed.
    --
    -- A payload from before the fork has its requests converted to the fork of the state.
    --
    -- The lists of both forks are copied and the new lists are empty.
    --
    -- So say the sections on parent execution requests of the Heze and PQ validator guides.
    let state ← (applyParentExecutionPayload config checks state gloas
      (envelope.executionRequestsAt fork gloas)).mapError .transition
    -- The withdrawals that this new state expects.
    let expected ←
      (getExpectedWithdrawals state (Nat.le_trans (by decide) gloas)).mapError .transition
    -- The head of the update is the block hash of the latest bid.
    return { state, withdrawals := expected.withdrawals, headBlockHash := parentBid.blockHash }
  else
    -- On the empty node, the state stays, with the withdrawals that it records.
    --
    -- The head of the update is the parent block hash of the latest bid.
    return { state, withdrawals := (state.payloadExpectedWithdrawals gloas).data,
             headBlockHash := parentBid.parentBlockHash }

/-- From Gloas: the forkchoice update of a proposer, with its payload attributes.

The custody columns of the update are not part of these types.

It fails when the parent fails, a 64-bit operation overflows, or the mix or root fails. -/
def prepareExecutionPayloadGloas (config : Config) (checks : SignatureChecks)
    (store : Store preset) (head : ForkChoiceNode) (state : BeaconState preset fork)
    (gloas : .glamsterdam ≤ fork) (safeBlockHash finalizedBlockHash : Hash32)
    (suggestedFeeRecipient : ExecutionAddress) (targetGasLimit : UInt64) :
    Except ProposerError (ForkchoiceState × PayloadAttributes fork) := do
  -- The state is the state of the slot of the proposal, before its block.
  --
  -- The head and the withdrawals come from the parent on which the proposer builds.
  --
  -- From here the state is the one after the payload of the parent, when the proposer builds on it.
  let parent ← payloadParentGloas config checks store head state gloas
  let state := parent.state
  -- The timestamp is the time of the slot of the state.
  let timestamp ← (computeTimeAtSlot config state.genesisTime state.slot).mapError .arith
  -- The RANDAO mix is that of the current epoch of the state.
  let prevRandao ← (getRandaoMix state (getCurrentEpoch state)).mapError .accessor
  -- The root of the latest block header of the state, the parent of the block.
  let parentBeaconBlockRoot ← (hashTreeRoot state.latestBlockHeader).mapError .ssz
  -- The head, then the safe and the finalized block that the caller gives.
  --
  -- The safe and the finalized block come from the fork choice, through the caller.
  --
  -- The caller reads the finalized block from the store.
  --
  -- The finalized block is the parent payload that the bid of the finalized beacon block builds on.
  --
  -- The update may also name the columns that the node custodies, one bit per column.
  --
  -- The guide of the proposer names none, while the fork choice says that a node should name them.
  return ({ headBlockHash := parent.headBlockHash, safeBlockHash, finalizedBlockHash }, {
    -- The fee recipient is the one that the proposer suggests.
    timestamp, prevRandao, suggestedFeeRecipient
    withdrawals := fun _ => parent.withdrawals.toList.map executionWithdrawal
    parentBeaconBlockRoot := fun _ => parentBeaconBlockRoot
    -- The slot is the slot of the state.
    slotNumber := fun _ => state.slot
    -- The target of the gas limit is the one that the proposer gives.
    targetGasLimit := fun _ => targetGasLimit })

end EthLib.Engine
