module

public import EthLib.Base.Address
public import EthLib.Base.Except
public import EthLib.Base.Fork
public import EthLib.Base.Hash32
public import EthLib.Base.ListChain
public import EthLib.Cryptography.Hash.Keccak
public import EthLib.Serialization.Rlp.Codec

/-!
# `Blocks.BlockAccessList`

The block access list of a block, from Glamsterdam on.

It names every account that the block touches, and each change that the block makes to its state.

[EIP-7928][eip7928] defines it.

The EIP is in Last Call, so its rules may still change.

[eip7928]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#rlp-encoding
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Serialization.Rlp

/-! ## The list and its RLP form

Each structure comes with its RLP form, and the list with its hash.

Each number in an RLP form is a scalar with no leading zero byte, as in a header.
-/

/-- A position in the block, a 32-bit number in EIP-7928. -/
abbrev BlockAccessIndex := UInt32

/-- The new value of a storage slot at a position in the block. -/
structure StorageChange where
  /-- The position in the block. -/
  blockAccessIndex : BlockAccessIndex
  /-- The value of the slot after that position. -/
  value : U256
  deriving DecidableEq, Repr

namespace StorageChange

/-- The item `[block_access_index, new_value]` of EIP-7928. -/
def toItem (c : StorageChange) : Item :=
  .list [
    -- The position in the block.
    Codec.toItem c.blockAccessIndex,
    -- The value of the slot after that position.
    Codec.toItem c.value]

/-- The change that an item `[block_access_index, new_value]` of EIP-7928 holds. -/
def ofItem (item : Item) : Except RlpError StorageChange := do
  -- The item is a list of exactly two fields.
  let items ← item.fields 2
  -- The first field is the position in the block.
  let (blockAccessIndex, items) ← Item.readField (α := BlockAccessIndex) 2 items
  -- The second field is the value of the slot after that position.
  let (value, _) ← Item.readField (α := U256) 2 items
  return ⟨blockAccessIndex, value⟩

end StorageChange

instance : Codec StorageChange := ⟨StorageChange.toItem, StorageChange.ofItem⟩

/-- The balance of an account after a position in the block. -/
structure BalanceChange where
  /-- The position in the block. -/
  blockAccessIndex : BlockAccessIndex
  /-- The balance after that position, in wei. -/
  balance : U256
  deriving DecidableEq, Repr

namespace BalanceChange

/-- The item `[block_access_index, post_balance]` of EIP-7928. -/
def toItem (c : BalanceChange) : Item :=
  .list [
    -- The position in the block.
    Codec.toItem c.blockAccessIndex,
    -- The balance of the account after that position.
    Codec.toItem c.balance]

/-- The change that an item `[block_access_index, post_balance]` of EIP-7928 holds. -/
def ofItem (item : Item) : Except RlpError BalanceChange := do
  -- The item is a list of exactly two fields.
  let items ← item.fields 2
  -- The first field is the position in the block.
  let (blockAccessIndex, items) ← Item.readField (α := BlockAccessIndex) 2 items
  -- The second field is the balance of the account after that position.
  let (balance, _) ← Item.readField (α := U256) 2 items
  return ⟨blockAccessIndex, balance⟩

end BalanceChange

instance : Codec BalanceChange := ⟨BalanceChange.toItem, BalanceChange.ofItem⟩

/-- The nonce of an account after a position in the block. -/
structure NonceChange where
  /-- The position in the block. -/
  blockAccessIndex : BlockAccessIndex
  /-- The nonce after that position. -/
  nonce : UInt64
  deriving DecidableEq, Repr

namespace NonceChange

/-- The item `[block_access_index, new_nonce]` of EIP-7928. -/
def toItem (c : NonceChange) : Item :=
  .list [
    -- The position in the block.
    Codec.toItem c.blockAccessIndex,
    -- The nonce of the account after that position.
    Codec.toItem c.nonce]

/-- The change that an item `[block_access_index, new_nonce]` of EIP-7928 holds. -/
def ofItem (item : Item) : Except RlpError NonceChange := do
  -- The item is a list of exactly two fields.
  let items ← item.fields 2
  -- The first field is the position in the block.
  let (blockAccessIndex, items) ← Item.readField (α := BlockAccessIndex) 2 items
  -- The second field is the nonce of the account after that position.
  let (nonce, _) ← Item.readField (α := UInt64) 2 items
  return ⟨blockAccessIndex, nonce⟩

end NonceChange

instance : Codec NonceChange := ⟨NonceChange.toItem, NonceChange.ofItem⟩

/-- The code of an account after a position in the block. -/
structure CodeChange where
  /-- The position in the block. -/
  blockAccessIndex : BlockAccessIndex
  /-- The code after that position. -/
  code : ByteArray
  deriving DecidableEq

namespace CodeChange

/-- The item `[block_access_index, new_code]` of EIP-7928. -/
def toItem (c : CodeChange) : Item :=
  .list [
    -- The position in the block.
    Codec.toItem c.blockAccessIndex,
    -- The code of the account after that position.
    Codec.toItem c.code]

/-- The change that an item `[block_access_index, new_code]` of EIP-7928 holds. -/
def ofItem (item : Item) : Except RlpError CodeChange := do
  -- The item is a list of exactly two fields.
  let items ← item.fields 2
  -- The first field is the position in the block.
  let (blockAccessIndex, items) ← Item.readField (α := BlockAccessIndex) 2 items
  -- The second field is the code of the account after that position.
  let (code, _) ← Item.readField (α := ByteArray) 2 items
  return ⟨blockAccessIndex, code⟩

end CodeChange

instance : Codec CodeChange := ⟨CodeChange.toItem, CodeChange.ofItem⟩

/-- The changes of one storage slot of an account. -/
structure SlotChanges where
  /-- The key of the slot. -/
  slot : U256
  /-- Its new values, by position in the block. -/
  changes : List StorageChange
  deriving DecidableEq, Repr

namespace SlotChanges

/-- The item `[slot, [changes]]` of EIP-7928. -/
def toItem (s : SlotChanges) : Item :=
  .list [
    -- The storage key of the slot.
    Codec.toItem s.slot,
    -- The changes of the slot, each a position and a value.
    Codec.toItem s.changes]

/-- The slot changes that an item `[slot, [changes]]` of EIP-7928 holds. -/
def ofItem (item : Item) : Except RlpError SlotChanges := do
  -- The item is a list of exactly two fields.
  let items ← item.fields 2
  -- The first field is the storage key of the slot.
  let (slot, items) ← Item.readField (α := U256) 2 items
  -- The second field is the list of the changes of the slot.
  let (changes, _) ← Item.readField (α := List StorageChange) 2 items
  return ⟨slot, changes⟩

end SlotChanges

instance : Codec SlotChanges := ⟨SlotChanges.toItem, SlotChanges.ofItem⟩

/-- An account that the block touches, and its changes, field by field. -/
structure AccountChanges where
  /-- The address of the account. -/
  address : Address
  /-- The slots that the block writes, with their new values. -/
  storageChanges : List SlotChanges
  /-- The keys of the slots that the block reads and does not change. -/
  storageReads : List U256
  /-- The new balances. -/
  balanceChanges : List BalanceChange
  /-- The new nonces. -/
  nonceChanges : List NonceChange
  /-- The new code. -/
  codeChanges : List CodeChange
  deriving DecidableEq

namespace AccountChanges

/-- The item of an account in EIP-7928: its address, then its five lists, in order. -/
def toItem (a : AccountChanges) : Item :=
  .list [
    -- The address of the account.
    Codec.toItem a.address,
    -- The slots that the block writes, with their new values.
    Codec.toItem a.storageChanges,
    -- The storage keys that the block reads and does not change.
    Codec.toItem a.storageReads,
    -- The changes of the balance.
    Codec.toItem a.balanceChanges,
    -- The changes of the nonce.
    Codec.toItem a.nonceChanges,
    -- The changes of the code.
    Codec.toItem a.codeChanges]

/-- The account that an item of six fields holds, in the order of EIP-7928. -/
def ofItem (item : Item) : Except RlpError AccountChanges := do
  -- The item is a list of exactly six fields.
  let items ← item.fields 6
  -- The address of the account.
  let (address, items) ← Item.readField (α := Address) 6 items
  -- The slots that the block writes, with their new values.
  let (storageChanges, items) ← Item.readField (α := List SlotChanges) 6 items
  -- The storage keys that the block reads and does not change.
  let (storageReads, items) ← Item.readField (α := List U256) 6 items
  -- The changes of the balance.
  let (balanceChanges, items) ← Item.readField (α := List BalanceChange) 6 items
  -- The changes of the nonce.
  let (nonceChanges, items) ← Item.readField (α := List NonceChange) 6 items
  -- The changes of the code.
  let (codeChanges, _) ← Item.readField (α := List CodeChange) 6 items
  return ⟨address, storageChanges, storageReads, balanceChanges, nonceChanges, codeChanges⟩

end AccountChanges

instance : Codec AccountChanges := ⟨AccountChanges.toItem, AccountChanges.ofItem⟩

/-- The block access list: one entry for each account that the block touches.

The list is not part of the block body.

A change records the position in the block at which the value holds:

- 0 before the transactions;
- `i + 1` after the transaction `i`;
- `n + 1` after the last of `n` transactions. -/
abbrev BlockAccessList := List AccountChanges

namespace BlockAccessList

open EthLib.Cryptography.Hash.Keccak (keccak256)

/-- The hash of a block access list: the Keccak-256 hash of its RLP form.

The header holds it from Glamsterdam on, in place of the list.

The empty list has the RLP form `0xc0`.

It fails only when a field has `2^64` bytes or more, since RLP cannot encode it. -/
def hash (bal : BlockAccessList) : Except RlpError Hash32 := do
  -- EIP-7928: the hash is `keccak256(rlp(L))` of the list `L`.
  return keccak256 (← Codec.encode bal)

/-! ## The checks of the list alone

The checks here read the list alone: its order, its uniqueness and its size.

Whether the list matches the execution of the block is a rule of the block.
-/

/-- Why a block access list breaks a rule of its form. -/
inductive Error where
  /-- An account does not come after the one before it, by address. -/
  | accountsNotAscending (address : Address)
  /-- A written slot of an account does not come after the one before it, by key. -/
  | slotsNotAscending (address : Address)
  /-- A written slot of an account has no change. -/
  | slotWithoutChange (address : Address) (slot : U256)
  /-- The changes of a slot are not in strictly ascending order of position. -/
  | storageChangesNotAscending (address : Address) (slot : U256)
  /-- The read keys of an account are not in strictly ascending order. -/
  | readsNotAscending (address : Address)
  /-- A key of an account is both read and written. -/
  | readAndWritten (address : Address) (slot : U256)
  /-- The balance changes of an account are not in strictly ascending order of position. -/
  | balanceChangesNotAscending (address : Address)
  /-- The nonce changes of an account are not in strictly ascending order of position. -/
  | nonceChangesNotAscending (address : Address)
  /-- The code changes of an account are not in strictly ascending order of position. -/
  | codeChangesNotAscending (address : Address)
  /-- The list has more items than the fork allows for this gas limit. -/
  | tooManyItems (items limit : Nat)
  deriving DecidableEq, Repr

/-- The stable code of an error, one per constructor, for the C exports.

The codes start at 401, above the codes of the other errors of a block.

A new constructor takes a new code, so that each code keeps its meaning. -/
def Error.code : Error → UInt32
  | .accountsNotAscending _ => 401
  | .slotsNotAscending _ => 402
  | .slotWithoutChange .. => 403
  | .storageChangesNotAscending .. => 404
  | .readsNotAscending _ => 405
  | .readAndWritten .. => 406
  | .balanceChangesNotAscending _ => 407
  | .nonceChangesNotAscending _ => 408
  | .codeChangesNotAscending _ => 409
  | .tooManyItems .. => 410

/-- Check the order and the uniqueness rules of one account. -/
def checkAccount (a : AccountChanges) : Except Error Unit := do
  let address := a.address
  let slots := a.storageChanges.map (·.slot.toNat)
  -- EIP-7928: the storage changes come by ascending storage key.
  --
  -- The order is strict, so each storage key appears at most once among them.
  ensure (isChain (· < ·) slots) (.slotsNotAscending address)
  a.storageChanges.forM fun s => do
    -- The changes of each slot hold at least one change.
    ensure (!s.changes.isEmpty) (.slotWithoutChange address s.slot)
    -- EIP-7928: within each slot, the changes come by strictly ascending block access index.
    ensure (isChain (· < ·) (s.changes.map (·.blockAccessIndex.toNat)))
      (.storageChangesNotAscending address s.slot)
  -- EIP-7928: the storage reads come by strictly ascending storage key.
  ensure (isChain (· < ·) (a.storageReads.map (·.toNat))) (.readsNotAscending address)
  -- A storage key never appears both among the storage changes and among the storage reads.
  a.storageReads.forM fun r => ensure (!slots.contains r.toNat) (.readAndWritten address r)
  -- EIP-7928: the balance, nonce and code changes come by strictly ascending block access index.
  --
  -- So each block access index appears at most once in each list of changes.
  ensure (isChain (· < ·) (a.balanceChanges.map (·.blockAccessIndex.toNat)))
    (.balanceChangesNotAscending address)
  ensure (isChain (· < ·) (a.nonceChanges.map (·.blockAccessIndex.toNat)))
    (.nonceChangesNotAscending address)
  ensure (isChain (· < ·) (a.codeChanges.map (·.blockAccessIndex.toNat)))
    (.codeChangesNotAscending address)

/-- Check that each account comes after the one before it, by address.

The error names the first account that does not. -/
def checkAddresses (bal : BlockAccessList) : Except Error Unit :=
  -- EIP-7928: the accounts come in lexicographic order of address, each exactly once.
  --
  -- This check asks for strict order, so each address appears at most once.
  --
  -- EIP-7928 asks exactly once, and this check gives at most once.
  --
  -- Big-endian numbers order addresses as the lexicographic order of their bytes.
  match findChainBreak? (fun a b => a.address.toNat < b.address.toNat) bal with
  -- The error names the second account of the first pair out of order.
  | some (_, _, next) => .error (.accountsNotAscending next.address)
  -- No pair is out of order, so the accounts pass.
  | none => pure ()

/-- The gas per item in the [EIP-7928 size limit][size], 2000.

The items are the accounts, and the distinct storage keys of each account.

[size]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#block-access-list-size-constraint -/
def ITEM_COST : Nat :=
  -- Below 2100, the cold storage read of EIP-2929 that is the cheapest item.
  --
  -- The EIP leaves this margin for the items of system calls and withdrawals, which use no gas.
  2000

/-- The extra items per block that [EIP-8483][size] allows for system calls and withdrawals.

They use no block gas.

[size]: https://github.com/ethereum/EIPs/blob/d2bd6d427490825147734314238257fd69b8e35e/EIPS/eip-8483.md#block-access-list-size-limit -/
def BAL_SYSTEM_ITEMS : Nat := 12000

/-- The maximum number of items in a block access list at `fork`, from Glamsterdam. -/
def itemLimit (fork : Fork) (gasLimit : Nat) : Nat :=
  -- From Hegotá, EIP-8483 adds a fixed allowance after EIP-7928 rounds the quotient down.
  gasLimit / ITEM_COST + if .hegota ≤ fork then BAL_SYSTEM_ITEMS else 0

/-- The items of a list: its accounts, and the written and read keys of each.

Once the checks of each account pass, no key of an account appears twice.

So this counts the accounts and the distinct storage keys of each account, as EIP-7928 does. -/
def itemCount (bal : BlockAccessList) : Nat :=
  -- The items are the addresses plus the storage keys.
  (bal.map fun a => 1 + a.storageChanges.length + a.storageReads.length).sum

/-- Check a block access list alone at `fork`, in a block with the gas limit `gasLimit`.

The order and uniqueness rules are in [EIP-7928][order], and the size must fit the item limit.

[order]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#ordering-uniqueness-and-determinism -/
def check (fork : Fork) (bal : BlockAccessList) (gasLimit : Nat) : Except Error Unit := do
  -- The order and the uniqueness of each account, then of the accounts.
  bal.forM checkAccount
  checkAddresses bal
  let limit := itemLimit fork gasLimit
  ensure (itemCount bal ≤ limit) (.tooManyItems (itemCount bal) limit)

end BlockAccessList

end EthLib.Execution.Blocks
