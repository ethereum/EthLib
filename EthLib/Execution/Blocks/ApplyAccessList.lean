module

public import EthLib.Execution.Blocks.BlockAccessList
public import EthLib.Execution.State.Tracker

/-!
# `Blocks.ApplyAccessList`

The state after a block, from the state before it and the block access list of the block.

No transaction runs, since the list of [EIP-7928][eip7928] holds the new values.

A node on snap/2 applies the list to the part of the state that it holds, by [EIP-8189][eip8189].

Where it has not downloaded the account yet, an entry starts from the empty account.

The result there may not be the account after the block, so the node fetches it from the new state.

[eip7928]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#recording-semantics-by-change-type
[eip8189]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8189.md#synchronization-algorithm
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Execution.State (Account BlockState EMPTY_ACCOUNT EMPTY_CODE_HASH State)

/-- The value of a field after its changes: the value of the last one, or `before` with none. -/
def valueAfter {α β : Type} (changes : List α) (value : α → β) (before : β) : β :=
  -- The changes come by ascending block access index, so the last one holds after the block.
  match changes.getLast? with
  | some change => value change
  -- A field with no change keeps its value.
  | none => before

namespace AccountChanges

/-- The account after the changes of its entry, from the account `before` the block. -/
def accountAfter (changes : AccountChanges) (before : Account) : Account :=
  { nonce := valueAfter changes.nonceChanges (·.nonce) before.nonce
    balance := valueAfter changes.balanceChanges (·.balance) before.balance
    -- The list holds the code, and the account its hash.
    --
    -- A cleared delegation is recorded as empty code, with the hash of an account with no code.
    codeHash := valueAfter changes.codeChanges (keccak256 ·.code) before.codeHash }

/-- Each storage key that the entry writes, with the word of its slot after the block. -/
def wordsAfter (changes : AccountChanges) : List (Bytes32 × U256) :=
  changes.storageChanges.filterMap fun slotChanges =>
    -- EIP-7928 allows no slot without a change here, and such a slot would write no word.
    --
    -- The key is a number in the list, and its 32 big-endian bytes in the state.
    slotChanges.changes.getLast?.map fun change => (slotChanges.slot.toBeBytes, change.value)

/-- Each code that the entry records and that is not empty, with its Keccak-256 hash. -/
def newCodes (changes : AccountChanges) : List (Hash32 × ByteArray) :=
  changes.codeChanges.filterMap fun change =>
    let codeHash : Hash32 := keccak256 change.code
    -- The empty code needs no entry, since every read knows its hash.
    if codeHash = EMPTY_CODE_HASH then none else some (codeHash, change.code)

end AccountChanges

/-- The state after the changes of one entry of a block access list.

The list records no deletion.

An account that its entry leaves empty is deleted, since [EIP-7523][eip7523] allows none.

[eip7523]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7523.md#specification -/
def applyAccountChanges (state : State) (changes : AccountChanges) : State :=
  -- An address with no account starts from the empty account.
  let before := (state.getAccountOptional changes.address).getD EMPTY_ACCOUNT
  let after := changes.accountAfter before
  -- The storage of a deleted account goes with it, and the entry writes no word there.
  let deleted := decide (after = EMPTY_ACCOUNT)
  -- The entry is written as the writes of a block that touches this account alone.
  BlockState.applyChanges
    { preState := state
      accountWrites := {(changes.address, if deleted then none else some after)}
      -- A word of 0 leaves the storage, and a slot that the entry does not write keeps its word.
      storageWrites := if deleted then ∅ else {(changes.address, .ofList changes.wordsAfter)}
      -- Each code is kept under its hash.
      codeWrites := .ofList changes.newCodes
      storageClears := if deleted then {changes.address} else ∅ }

/-- The state after a block, from the state before it and the block access list of the block.

It takes one pass over the list, and does not check the list. -/
def applyAccessList (state : State) (bal : BlockAccessList) : State :=
  bal.foldl applyAccountChanges state

end EthLib.Execution.Blocks
