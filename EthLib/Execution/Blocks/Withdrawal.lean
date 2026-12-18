module

public import EthLib.Base.Address
public import EthLib.Base.Ether
public import EthLib.Execution.State.Tracker
public import EthLib.Serialization.Rlp.Codec

/-!
# `Blocks.Withdrawal`

A withdrawal moves ether from the consensus layer to an account of the execution layer.

[EIP-4895](https://eips.ethereum.org/EIPS/eip-4895#specification) adds withdrawals at Shapella.

After the transactions of a block, each withdrawal adds its amount to the balance of its account.
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Serialization.Rlp

/-- A withdrawal, as EIP-4895 defines it. -/
structure Withdrawal where
  /-- The position of the withdrawal among all withdrawals, from 0. -/
  index : UInt64
  /-- The index of the validator on the consensus layer. -/
  validatorIndex : UInt64
  /-- The account that receives the ether. -/
  address : Address
  /-- The amount, in Gwei. -/
  amount : UInt64
  deriving DecidableEq, Repr

namespace Withdrawal

/-- The item of a withdrawal: the list of its four fields, in order. -/
def toItem (w : Withdrawal) : Item :=
  -- EIP-4895: an RLP list of the index, the validator index, the address and the amount.
  .list [
    -- `index`, a `uint64`.
    Codec.toItem w.index,
    -- The validator index, a `uint64`.
    Codec.toItem w.validatorIndex,
    -- `address`, 20 bytes.
    Codec.toItem w.address,
    -- `amount`, in Gwei, a `uint64`.
    Codec.toItem w.amount]

/-- The withdrawal that an item holds: a list of its four fields, in order. -/
def ofItem (item : Item) : Except RlpError Withdrawal := do
  -- A list of exactly four items, read in the order of the schema of EIP-4895.
  let items ← item.fields 4
  -- `index`, a `uint64`.
  let (index, items) ← Item.readField (α := UInt64) 4 items
  -- The validator index, a `uint64`.
  let (validatorIndex, items) ← Item.readField (α := UInt64) 4 items
  -- `address`, 20 bytes.
  let (address, items) ← Item.readField (α := Address) 4 items
  -- `amount`, in Gwei, a `uint64`.
  let (amount, _) ← Item.readField (α := UInt64) 4 items
  return { index, validatorIndex, address, amount }

end Withdrawal

instance : Codec Withdrawal := ⟨Withdrawal.toItem, Withdrawal.ofItem⟩

open EthLib.Execution.State

/-- Add the amount of each withdrawal, in wei, to the balance of its account, in order.

The withdrawals run together as one transaction on the block state `block`.

A withdrawal costs no gas.

It fails only when a balance would reach `2^256`, which EIP-4895 leaves out. -/
def withdrawalState (fork : Fork) (block : BlockState) (withdrawals : List Withdrawal) :
    Except StateError TransactionState :=
  -- EIP-4895: each withdrawal of the list, in order.
  --
  -- The withdrawals share one transaction state, a choice that EIP-4895 leaves open.
  withdrawals.foldlM
    -- It increases the balance of its address by its amount, converted from Gwei to wei.
    --
    -- The amount is in Gwei, so the balance grows by the amount times `10^9` wei.
    --
    -- EIP-4895 says that the change must not fail; here a balance of `2^256` fails.
    (fun tx w => tx.createEther fork w.address (BitVec.ofNat 256 (w.amount.toNat * GWEI_TO_WEI)))
    (TransactionState.ofBlock block)

/-- Add the amount of each withdrawal, in wei, to the balance of its account, in order.

The writes join the block, as the writes of a transaction do.

It fails only when a balance would reach `2^256`, which EIP-4895 leaves out. -/
def processWithdrawals (fork : Fork) (block : BlockState) (withdrawals : List Withdrawal) :
    Except StateError BlockState := do
  let tx ← withdrawalState fork block withdrawals
  return tx.incorporateTxIntoBlock.blockState

end EthLib.Execution.Blocks
