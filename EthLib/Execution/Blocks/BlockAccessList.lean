module

public import EthLib.Base.Address
public import EthLib.Base.Except
public import EthLib.Base.Hash32
public import EthLib.Base.ListChain
public import EthLib.Cryptography.Hash.Keccak
public import EthLib.Serialization.Rlp.FieldTuple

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

instance : Codec StorageChange := .ofFieldTuple
  -- The position in the block and the new value of the slot.
  (fun c => (c.blockAccessIndex, c.value))
  (fun (blockAccessIndex, value) => { blockAccessIndex, value })

/-- The item `[block_access_index, new_value]` of EIP-7928. -/
def StorageChange.toItem (c : StorageChange) : Item :=
  Codec.toItem c

/-- The change that an item `[block_access_index, new_value]` of EIP-7928 holds. -/
def StorageChange.ofItem (item : Item) : Except RlpError StorageChange :=
  Codec.ofItem item

/-- The balance of an account after a position in the block. -/
structure BalanceChange where
  /-- The position in the block. -/
  blockAccessIndex : BlockAccessIndex
  /-- The balance after that position, in wei. -/
  balance : U256
  deriving DecidableEq, Repr

instance : Codec BalanceChange := .ofFieldTuple
  -- The position in the block and the new balance in wei.
  (fun c => (c.blockAccessIndex, c.balance))
  (fun (blockAccessIndex, balance) => { blockAccessIndex, balance })

/-- The item `[block_access_index, post_balance]` of EIP-7928. -/
def BalanceChange.toItem (c : BalanceChange) : Item :=
  Codec.toItem c

/-- The change that an item `[block_access_index, post_balance]` of EIP-7928 holds. -/
def BalanceChange.ofItem (item : Item) : Except RlpError BalanceChange :=
  Codec.ofItem item

/-- The nonce of an account after a position in the block. -/
structure NonceChange where
  /-- The position in the block. -/
  blockAccessIndex : BlockAccessIndex
  /-- The nonce after that position. -/
  nonce : UInt64
  deriving DecidableEq, Repr

instance : Codec NonceChange := .ofFieldTuple
  -- The position in the block and the new nonce.
  (fun c => (c.blockAccessIndex, c.nonce))
  (fun (blockAccessIndex, nonce) => { blockAccessIndex, nonce })

/-- The item `[block_access_index, new_nonce]` of EIP-7928. -/
def NonceChange.toItem (c : NonceChange) : Item :=
  Codec.toItem c

/-- The change that an item `[block_access_index, new_nonce]` of EIP-7928 holds. -/
def NonceChange.ofItem (item : Item) : Except RlpError NonceChange :=
  Codec.ofItem item

/-- The code of an account after a position in the block. -/
structure CodeChange where
  /-- The position in the block. -/
  blockAccessIndex : BlockAccessIndex
  /-- The code after that position. -/
  code : ByteArray
  deriving DecidableEq

instance : Codec CodeChange := .ofFieldTuple
  -- The position in the block and the new code as a byte string.
  (fun c => (c.blockAccessIndex, c.code))
  (fun (blockAccessIndex, code) => { blockAccessIndex, code })

/-- The item `[block_access_index, new_code]` of EIP-7928. -/
def CodeChange.toItem (c : CodeChange) : Item :=
  Codec.toItem c

/-- The change that an item `[block_access_index, new_code]` of EIP-7928 holds. -/
def CodeChange.ofItem (item : Item) : Except RlpError CodeChange :=
  Codec.ofItem item

/-- The changes of one storage slot of an account. -/
structure SlotChanges where
  /-- The key of the slot. -/
  slot : U256
  /-- Its new values, by position in the block. -/
  changes : List StorageChange
  deriving DecidableEq, Repr

instance : Codec SlotChanges := .ofFieldTuple
  -- The storage key and the list of changes to that slot.
  (fun s => (s.slot, s.changes))
  (fun (slot, changes) => { slot, changes })

/-- The item `[slot, [changes]]` of EIP-7928. -/
def SlotChanges.toItem (s : SlotChanges) : Item :=
  Codec.toItem s

/-- The slot changes that an item `[slot, [changes]]` of EIP-7928 holds. -/
def SlotChanges.ofItem (item : Item) : Except RlpError SlotChanges :=
  Codec.ofItem item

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

instance : Codec AccountChanges := .ofFieldTuple
  (fun a => (
    -- The address of the account.
    a.address,
    -- The slots that the block writes, with their new values.
    a.storageChanges,
    -- The storage keys that the block reads and does not change.
    a.storageReads,
    -- The changes of the balance.
    a.balanceChanges,
    -- The changes of the nonce.
    a.nonceChanges,
    -- The changes of the code.
    a.codeChanges))
  (fun (address, storageChanges, storageReads, balanceChanges, nonceChanges, codeChanges) =>
    { address, storageChanges, storageReads, balanceChanges, nonceChanges, codeChanges })

/-- The item of an account in EIP-7928: its address, then its five lists, in order. -/
def AccountChanges.toItem (a : AccountChanges) : Item :=
  Codec.toItem a

/-- The account that an item of six fields holds, in the order of EIP-7928. -/
def AccountChanges.ofItem (item : Item) : Except RlpError AccountChanges :=
  Codec.ofItem item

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
  /-- The list has more items than the gas limit allows. -/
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

/-- The gas that each item of the list stands for, 2000 in [EIP-7928][size].

The items are the accounts, and the distinct storage keys of each account.

A block may have at most its gas limit divided by this cost as items.

[size]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#block-access-list-size-constraint -/
def ITEM_COST : Nat :=
  -- Below 2100, the cold storage read of EIP-2929 that is the cheapest item.
  --
  -- The EIP leaves this margin for the items of system calls and withdrawals, which use no gas.
  2000

/-- The items of a list: its accounts, and the written and read keys of each.

Once the checks of each account pass, no key of an account appears twice.

So this counts the accounts and the distinct storage keys of each account, as EIP-7928 does. -/
def itemCount (bal : BlockAccessList) : Nat :=
  -- The items are the addresses plus the storage keys.
  (bal.map fun a => 1 + a.storageChanges.length + a.storageReads.length).sum

/-- Check a block access list alone, in a block with the gas limit `gasLimit`.

The order and uniqueness rules are in [EIP-7928][order].

The [size rule][size] allows at most `gasLimit / 2000` items.

[order]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#ordering-uniqueness-and-determinism
[size]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#block-access-list-size-constraint -/
def check (bal : BlockAccessList) (gasLimit : Nat) : Except Error Unit := do
  -- The order and the uniqueness of each account, then of the accounts.
  bal.forM checkAccount
  checkAddresses bal
  -- EIP-7928: there are at most `floor(H_l / ITEM_COST)` items.
  let limit := gasLimit / ITEM_COST
  ensure (itemCount bal ≤ limit) (.tooManyItems (itemCount bal) limit)

end BlockAccessList

end EthLib.Execution.Blocks
