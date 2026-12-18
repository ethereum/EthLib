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
  block : BlockState
  /-- The builder of the block access list. -/
  builder : AccessListBuilder

/-- The body before it runs, on the block state `block`, at position 0. -/
def BodyState.init (block : BlockState) : BodyState := ⟨block, .init block⟩

/-- Begin the position `index` of the body, from the block state so far. -/
def BodyState.beginIndex (body : BodyState) (index : Nat) : BodyState :=
  -- From Fusaka, no position of a checked block wraps in this conversion to 32 bits.
  { body with builder := body.builder.beginIndex (UInt32.ofNat index) body.block }

/-- The body once a call that ends with the state `tx` joins it.

The builder records the call, then its writes join the block. -/
def BodyState.join (body : BodyState) (tx : TransactionState) :
    Except State.StateError BodyState := do
  let builder ← body.builder.recordTransaction tx
  return ⟨tx.incorporateTxIntoBlock.parent, builder⟩

end EthLib.Execution.Blocks
