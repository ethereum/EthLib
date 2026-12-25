module

public import EthLib.Execution.Blocks.BlockAccessList
public import EthLib.Execution.State.Tracker

/-!
# `Blocks.ApplyAccessList`

The state after a block, from the state before it and the block access list of the block.

No transaction runs, since the list of [EIP-7928][eip7928] holds the new values.

A node on snap/2 applies the lists while it downloads the state, by [EIP-8189][eip8189].

Here an entry at an address with no account starts from the empty account.

The result there need not be the account after the block.

After a reorganization past its pivot, the node fetches again some fields that the old fork wrote.

[eip7928]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#recording-semantics-by-change-type
[eip8189]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8189.md#synchronization-algorithm
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Execution.State (Account BlockState EMPTY_ACCOUNT EMPTY_CODE_HASH State)

/-- The value of a field after its changes: the value of the last one, or `before` with none.

The changes come by ascending block access index, by [EIP-7928][eip7928order].

[eip7928order]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#ordering-uniqueness-and-determinism -/
def valueAfter {α β : Type} (changes : List α) (value : α → β) (before : β) : β :=
  -- The last change holds after the block.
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

/-- Each storage key that the entry writes, with the word of its slot after the block.

[EIP-7928][eip7928order] gives each slot at least one change.

Its [encoding][eip7928rlp] holds the key as a number.

[eip7928order]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#ordering-uniqueness-and-determinism
[eip7928rlp]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#rlp-encoding -/
def wordsAfter (changes : AccountChanges) : List (Bytes32 × U256) :=
  changes.storageChanges.filterMap fun slotChanges =>
    -- EIP-7928 allows no slot without a change here, and such a slot would write no word.
    --
    -- The key is a number in the list, and its 32 big-endian bytes in the state.
    slotChanges.changes.getLast?.map fun change => (slotChanges.slot.toBeBytes, change.value)

/-- Each code that the entry records, with its Keccak-256 hash.

A code with the hash of the empty code is left out.

It keeps every recorded code, not only the last one. -/
def newCodes (changes : AccountChanges) : List (Hash32 × ByteArray) :=
  changes.codeChanges.filterMap fun change =>
    let codeHash : Hash32 := keccak256 change.code
    -- The empty code needs no entry, since every read knows its hash.
    if codeHash = EMPTY_CODE_HASH then none else some (codeHash, change.code)

end AccountChanges

/-- The state after the changes of one entry of a block access list.

The [encoding][eip7928rlp] of the list has no field for a deletion.

An account that its entry leaves empty is deleted, as [EIP-161][eip161] deletes a touched one.

[EIP-7523][eip7523] then leaves no empty account in the state.

[eip7928rlp]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#rlp-encoding
[eip161]: https://eips.ethereum.org/EIPS/eip-161#specification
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

/-- One field of a state, as the changes of a block access list name it. -/
inductive StateField where
  /-- The nonce of an account. -/
  | nonce (address : Address)
  /-- The balance of an account. -/
  | balance (address : Address)
  /-- The code of an account. -/
  | code (address : Address)
  /-- The word at a key of the storage of an account. -/
  | slot (address : Address) (key : Bytes32)
  deriving DecidableEq, Repr

/-- Whether a list writes a field, so that the first entry of its address holds a change of it.

A key that the entry only reads is not written. -/
def BlockAccessList.writes (bal : BlockAccessList) : StateField → Bool
  | .nonce address => (bal.find? (·.address = address)).any (!·.nonceChanges.isEmpty)
  | .balance address => (bal.find? (·.address = address)).any (!·.balanceChanges.isEmpty)
  | .code address => (bal.find? (·.address = address)).any (!·.codeChanges.isEmpty)
  -- The key is a number in the list, and its 32 big-endian bytes in the state.
  | .slot address key => ((bal.find? (·.address = address)).bind fun changes =>
      changes.storageChanges.find? (·.slot = U256.fromBeBytes key)).any (!·.changes.isEmpty)

/-- Whether EthLib has a node on snap/2 fetch a field again after a reorganization past its pivot.

The lists of each fork start after the common ancestor, and those of the old fork end at the pivot.

[EIP-8189][eip8189] fetches the entries that the old fork mutated and the new one did not.

[snap][snap] takes accounts and slots as those entries, and EthLib takes one field instead.

[eip8189]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8189.md#synchronization-algorithm
[snap]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/snap.md#reorg-past-the-current-pivot -/
def needsFetch (old new : List BlockAccessList) (field : StateField) : Bool :=
  -- With a whole account as the entry, an account that both forks write is not fetched.
  --
  -- A field there that only the old fork writes then keeps its value at the old pivot.
  --
  -- The node fetches the account of a named nonce, balance or code, and a named slot.
  old.any (·.writes field) && !new.any (·.writes field)

/-- The accounts and the slots that EthLib has a node on snap/2 fetch again after a reorganization.

A node deletes each slot before it fetches, and an account only when the new pivot lacks it.

An account stands for its nonce, balance and code, since [snap][snap] serves whole accounts.

Each entry comes once, in the order in which the lists of the old fork name them.

[snap]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/snap.md#accountrange-0x01 -/
def entriesToFetch (old new : List BlockAccessList) : List Address × List (Address × Bytes32) :=
  let accounts := old.flatten.map (·.address)
  let slots := old.flatten.flatMap fun changes =>
    -- The key is a number in the list, and its 32 big-endian bytes in the state.
    changes.storageChanges.map fun slotChanges => (changes.address, slotChanges.slot.toBeBytes)
  -- A list names each field that it writes, so the rule holds for no other account or slot.
  (accounts.eraseDups.filter fun address =>
      [StateField.nonce address, .balance address, .code address].any (needsFetch old new),
    slots.eraseDups.filter fun (address, key) => needsFetch old new (.slot address key))

end EthLib.Execution.Blocks
