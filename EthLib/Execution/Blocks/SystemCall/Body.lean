module

public import EthLib.Execution.Blocks.AccessListBuilder

/-!
# `Blocks.SystemCall.Body`

The state of a block body as it runs: the block state, and the builder of its block access list.

Each system call and each transaction joins it at its position.

Source: "BlockAccessIndex Assignment" of [EIP-7928][eip7928], which is in Last Call.

[eip7928]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#blockaccessindex-assignment
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Execution.State (BlockState TransactionState)

/-- The block state, and the builder of the block access list, as the body of a block runs. -/
structure BodyState where
  /-- The block state, with the writes so far. -/
  blockState : BlockState
  /-- The builder of the block access list. -/
  accessListBuilder : AccessListBuilder

/-- The body before it runs, on the block state `blockState`, at position 0. -/
def BodyState.init (blockState : BlockState) : BodyState :=
  { blockState, accessListBuilder := .init blockState }

/-- Begin the position `blockAccessIndex` of the body, from the block state so far. -/
def BodyState.beginBlockAccessIndex (body : BodyState) (blockAccessIndex : BlockAccessIndex) :
    BodyState :=
  { body with
    accessListBuilder :=
      body.accessListBuilder.beginBlockAccessIndex blockAccessIndex body.blockState }

/-- The body once a call that ends with the state `callState` joins it. -/
def BodyState.joinCall (body : BodyState) (callState : TransactionState) :
    Except State.StateError BodyState := do
  -- The builder records the call.
  let accessListBuilder ← body.accessListBuilder.recordCall callState
  -- Then the writes of the call join the block state.
  return { blockState := callState.incorporateTxIntoBlock.blockState, accessListBuilder }

end EthLib.Execution.Blocks
