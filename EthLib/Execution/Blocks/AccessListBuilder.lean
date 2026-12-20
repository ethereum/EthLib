module

public import EthLib.Execution.Blocks.BlockAccessList
public import EthLib.Execution.State.Tracker

/-!
# `Blocks.AccessListBuilder`

The builder of the block access list of a block, from Glamsterdam on.

Source: [EIP-7928][eip7928], in three sections:

- "Recording Semantics by Change Type";
- "BlockAccessIndex Assignment";
- "Ordering, Uniqueness and Determinism".

The EIP is in Last Call, so its rules may still change.

[eip7928]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#recording-semantics-by-change-type
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.State (Account BlockState EMPTY_ACCOUNT StateError TransactionState)

/-- What a block has recorded so far for one account. -/
structure AccountRecord where
  /-- The new value of each written slot, at each position that changed it. -/
  storageChanges : Std.ExtTreeMap Bytes32 (Std.ExtTreeMap BlockAccessIndex U256) := ∅
  /-- The slots that the block read. -/
  storageReads : Std.ExtTreeSet Bytes32 := ∅
  /-- The new balance at each position that changed it. -/
  balanceChanges : Std.ExtTreeMap BlockAccessIndex U256 := ∅
  /-- The new nonce at each position that changed it. -/
  nonceChanges : Std.ExtTreeMap BlockAccessIndex Nat := ∅
  /-- The new code at each position that changed it. -/
  codeChanges : Std.ExtTreeMap BlockAccessIndex ByteArray := ∅

/-- The builder of a block access list, while the body of the block runs. -/
structure AccessListBuilder where
  /-- The block access index of the current position in the body, as [EIP-7928][eip7928] assigns it.

  Position 0 holds the system calls before the transactions, and `i + 1` holds transaction `i`.

  After the `n` transactions, position `n + 1` holds the withdrawals, then the system calls.

  [eip7928]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#blockaccessindex-assignment -/
  blockAccessIndex : BlockAccessIndex
  /-- The block state at the start of the current position, before its first write. -/
  positionStartState : BlockState
  /-- What the block has recorded for each account. -/
  accounts : Std.ExtTreeMap Address AccountRecord

namespace AccessListBuilder

/-- The builder of a block whose body starts from the block state `blockState`, at position 0. -/
def init (blockState : BlockState) : AccessListBuilder :=
  { blockAccessIndex := 0, positionStartState := blockState, accounts := ∅ }

/-- Begin the position `blockAccessIndex`, from the block state `positionStartState` before it. -/
def beginBlockAccessIndex (accessListBuilder : AccessListBuilder)
    (blockAccessIndex : BlockAccessIndex) (positionStartState : BlockState) : AccessListBuilder :=
  -- EIP-7928 compares each write with the value just before the current block access index.
  --
  -- So the position keeps the state before it.
  { accessListBuilder with blockAccessIndex, positionStartState }

/-- The account at an address when the current position began, or the empty account. -/
def positionStartAccount (accessListBuilder : AccessListBuilder) (address : Address) : Account :=
  (TransactionState.ofBlock accessListBuilder.positionStartState).getAccount address

/-- The value at the storage key `storageKey` of the account at `address`, when the position began.

A storage key is the 32-byte index of a slot in the storage of the account. -/
def positionStartStorage (accessListBuilder : AccessListBuilder) (address : Address)
    (storageKey : Bytes32) : U256 :=
  -- The block state at the start of the position, read as the state of a transaction.
  (TransactionState.ofBlock accessListBuilder.positionStartState).getStorage address storageKey

/-- Apply `change` to the record of an account, which joins the list if it is not there yet. -/
def modifyRecord (accessListBuilder : AccessListBuilder) (address : Address)
    (change : AccountRecord → AccountRecord) : AccessListBuilder :=
  -- An account that is not in the list starts from the empty record.
  { accessListBuilder with
    accounts := accessListBuilder.accounts.insert address
      (change (accessListBuilder.accounts.getD address {})) }

/-- Apply `change` to the record of an account that the list holds, and to no other account. -/
def modifyExistingRecord (accessListBuilder : AccessListBuilder) (address : Address)
    (change : AccountRecord → AccountRecord) : AccessListBuilder :=
  { accessListBuilder with accounts := accessListBuilder.accounts.modify address change }

/-- Record the new `value` of a field of an account at the current position, if it `changed`. -/
def setField {α : Type} (accessListBuilder : AccessListBuilder) (address : Address)
    (changed : Bool) (value : α) (field : AccountRecord → Std.ExtTreeMap BlockAccessIndex α)
    (update : AccountRecord → Std.ExtTreeMap BlockAccessIndex α → AccountRecord) :
    AccessListBuilder :=
  -- Only a change brings the account into the list.
  if changed then
    accessListBuilder.modifyRecord address fun record =>
      update record ((field record).insert accessListBuilder.blockAccessIndex value)
  -- When it did not change, drop any value that the position recorded earlier.
  else
    accessListBuilder.modifyExistingRecord address fun record =>
      update record ((field record).erase accessListBuilder.blockAccessIndex)

/-- Drop the value of a slot at a position, and the slot once it has no value left. -/
def dropSlotChange (changes : Std.ExtTreeMap Bytes32 (Std.ExtTreeMap BlockAccessIndex U256))
    (key : Bytes32) (blockAccessIndex : BlockAccessIndex) :
    Std.ExtTreeMap Bytes32 (Std.ExtTreeMap BlockAccessIndex U256) :=
  match changes[key]? with
  | none => changes
  | some values =>
    let values := values.erase blockAccessIndex
    if values.isEmpty then changes.erase key else changes.insert key values

/-- Record a write of `value` at a key of the storage of an address. -/
def recordStorageWrite (accessListBuilder : AccessListBuilder) (address : Address) (key : Bytes32)
    (value : U256) : AccessListBuilder :=
  -- A write is any change of value: the value after differs from the value before.
  --
  -- The pre-value is the value of the slot at the start of the position.
  if accessListBuilder.positionStartStorage address key ≠ value then
    accessListBuilder.modifyRecord address fun record =>
      { record with
        storageChanges := record.storageChanges.insert key
          ((record.storageChanges.getD key ∅).insert accessListBuilder.blockAccessIndex value) }
  -- A slot written with an unchanged value is a read.
  --
  -- A change that an earlier call recorded at this position is dropped, since the two cancel.
  --
  -- A write without a change must not remove the storage changes of earlier indices.
  else
    accessListBuilder.modifyRecord address fun record =>
      { record with
        storageChanges :=
          dropSlotChange record.storageChanges key accessListBuilder.blockAccessIndex
        storageReads := record.storageReads.insert key }

/-- Record the account `written` that a call ending with `callState` left at an address. -/
def recordAccountWrite (accessListBuilder : AccessListBuilder) (callState : TransactionState)
    (address : Address) (written : Option Account) : Except StateError AccessListBuilder := do
  -- Each written account was accessed, so it joins the list even when none of its fields changed.
  --
  -- An address with no change of state must still be present, with empty lists of changes.
  let accessListBuilder := accessListBuilder.modifyRecord address id
  let before := accessListBuilder.positionStartAccount address
  -- None stands for a deleted account, which has the fields of the empty account.
  let after := written.getD EMPTY_ACCOUNT
  -- A balance equal to the balance before the transaction is not recorded as a change.
  let accessListBuilder :=
    accessListBuilder.setField address (before.balance ≠ after.balance) after.balance
      (·.balanceChanges) fun record changes => { record with balanceChanges := changes }
  -- Record the post-transaction nonce, and no nonce equal to the pre-transaction nonce.
  --
  -- A creator's nonce rises even on a collision, an init code failure or a failed code deposit.
  let accessListBuilder :=
    accessListBuilder.setField address (before.nonce ≠ after.nonce) after.nonce
      (·.nonceChanges) fun record changes => { record with nonceChanges := changes }
  -- Record the post-transaction code of an account, when it differs from its code before.
  --
  -- That covers deployed runtime code, and a delegation indicator set, updated or cleared.
  --
  -- A cleared delegation is recorded as empty code.
  let codeChanged := before.codeHash ≠ after.codeHash
  -- The new code comes from the state that the call ends with.
  let code ← if codeChanged then callState.getCode after.codeHash else pure .empty
  return accessListBuilder.setField address codeChanged code (·.codeChanges)
    fun record changes => { record with codeChanges := changes }

/-- Record, at the current position, a transaction or a system call that ends with `callState`. -/
def recordCall (accessListBuilder : AccessListBuilder) (callState : TransactionState) :
    Except StateError AccessListBuilder := do
  -- The call has ended, and its writes have not yet joined the block.
  --
  -- Each account the call accessed joins the list, with empty changes if nothing else.
  let accessListBuilder := callState.accountReads.foldl
    (fun accessListBuilder address => accessListBuilder.modifyRecord address id) accessListBuilder
  -- A slot that `SLOAD` accessed and that is not written is a read.
  --
  -- A key that is also written with a change leaves the reads when the list is built.
  let accessListBuilder := callState.storageReads.foldl
    (fun accessListBuilder address keys => accessListBuilder.modifyRecord address fun record =>
      { record with storageReads := record.storageReads.insertMany keys.toList })
    accessListBuilder
  -- Each written account, compared with the state at the start of the position.
  let accessListBuilder ← callState.accountWrites.foldlM
    (fun accessListBuilder address written =>
      accessListBuilder.recordAccountWrite callState address written)
    accessListBuilder
  -- Each written slot, compared with the state at the start of the position.
  return callState.storageWrites.foldl
    (fun accessListBuilder address slots =>
      slots.foldl
        (fun accessListBuilder key value => accessListBuilder.recordStorageWrite address key value)
        accessListBuilder)
    accessListBuilder

end AccessListBuilder

/-- The entry of the account at `address` in the list, from its `record`. -/
def AccountRecord.toChanges (address : Address) (record : AccountRecord) : AccountChanges :=
  -- The changes of each slot hold at least one change.
  let slots := (record.storageChanges.toList.filter fun (_, values) => !values.isEmpty).map
    fun (key, values) =>
      ({ slot := U256.fromBeBytes key
         changes := values.toList.map fun (blockAccessIndex, value) =>
           ({ blockAccessIndex, value } : StorageChange) } : SlotChanges)
  -- A read key that is also written is left out of the reads.
  --
  -- So a storage key never appears both among the storage changes and among the storage reads.
  let reads :=
    (record.storageReads.toList.filter fun key => (record.storageChanges.getD key ∅).isEmpty).map
      U256.fromBeBytes
  { address
    -- The storage changes, by ascending storage key.
    storageChanges := slots.mergeSort fun s t => s.slot.toNat ≤ t.slot.toNat
    -- The storage reads, by ascending storage key.
    storageReads := reads.mergeSort fun s t => s.toNat ≤ t.toNat
    -- The other changes, by ascending block access index, the order of the keys of a tree map.
    balanceChanges := record.balanceChanges.toList.map fun (blockAccessIndex, balance) =>
      ({ blockAccessIndex, balance } : BalanceChange)
    -- EIP-2681 bounds a nonce by 2^64 - 1, so it fits its field.
    --
    -- A block that passes its transition keeps that bound when the state before it meets it.
    --
    -- So from a state that meets EIP-2681, no nonce wraps in this conversion to 64 bits.
    nonceChanges := record.nonceChanges.toList.map fun (blockAccessIndex, nonce) =>
      ({ blockAccessIndex, nonce := UInt64.ofNat nonce } : NonceChange)
    codeChanges := record.codeChanges.toList.map fun (blockAccessIndex, code) =>
      ({ blockAccessIndex, code } : CodeChange) }

/-- The block access list of the builder, with its accounts sorted by address. -/
def AccessListBuilder.build (accessListBuilder : AccessListBuilder) : BlockAccessList :=
  -- EIP-7928: the accounts, in lexicographic order of address.
  --
  -- Big-endian numbers order addresses as the lexicographic order of their bytes.
  (accessListBuilder.accounts.toList.map fun (address, record) =>
      record.toChanges address).mergeSort
    fun x y => x.address.toNat ≤ y.address.toNat

end EthLib.Execution.Blocks
