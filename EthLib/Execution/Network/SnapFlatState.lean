module

public import EthLib.Execution.Blocks.ApplyAccessList

/-!
# `Execution.Network.SnapFlatState`

The flat state of a node on snap/2, and a block access list applied to it.

A range of snap has accounts and slots under hashes, and a full node need not know the addresses.

EthLib takes these hashes as the keys of the flat state, and writes each list under them.

Sources: Synchronization Algorithm of [EIP-8189][eip8189], and of [snap][snap-sync] (steps 2 and 3).

The keys are hashes, as in [GetAccountRange][snap-accounts] and [StorageRanges][snap-slots].

[snap-sync]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/snap.md#synchronization-algorithm
[snap-accounts]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/snap.md#getaccountrange-0x00
[snap-slots]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/snap.md#storageranges-0x03
[eip8189]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8189.md#synchronization-algorithm
-/

@[expose] public section

namespace EthLib.Execution.Network

open EthLib.Base
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Execution.Blocks (AccountChanges BlockAccessList)
open EthLib.Execution.State (Account BlockState EMPTY_ACCOUNT State)

/-- The state that a node on snap/2 holds: accounts and slots under hashes, and codes.

It leaves out the storage root that snap sends with each account, since a list does not carry it. -/
structure FlatState where
  /-- The account at the hash of each address that has one. -/
  accounts : Std.ExtTreeMap Hash32 Account
  /-- The storage at the hash of each address, from the hashes of slot keys to words. -/
  storage : Std.ExtTreeMap Hash32 (Std.ExtTreeMap Hash32 U256)
  /-- The code with each code hash. -/
  code : Std.ExtTreeMap Hash32 ByteArray

namespace FlatState

/-- The Keccak-256 hash of an address or of a slot key, under which snap sends its entry. -/
def keyHash {n : Nat} (key : Vector UInt8 n) : Hash32 :=
  keccak256 ⟨key.toArray⟩

/-- The entries of a map, each under the hash of its key.

Of two keys with one hash, only the entry of the greater key stays. -/
def underHashes {n : Nat} {β : Type} (entries : Std.ExtTreeMap (Vector UInt8 n) β) :
    Std.ExtTreeMap Hash32 β :=
  .ofList (entries.toList.map fun (key, value) => (keyHash key, value))

/-- The flat state of a state: each account and each slot under its hash. -/
def ofState (state : State) : FlatState where
  accounts := underHashes state.accounts
  -- The slots of each address go under the hashes of their keys too.
  storage := underHashes (state.storage.map fun _ slots => underHashes slots)
  code := state.code

/-- The flat state after the changes of one entry of a block access list.

It writes under hashes what the same entry writes to a state by address and key. -/
def applyAccountChanges (flat : FlatState) (changes : AccountChanges) : FlatState :=
  -- The list gives the address, and the node writes under its hash.
  let hash := keyHash changes.address
  -- EthLib chooses to apply an entry where the node has no account too, from the empty account.
  let after := changes.accountAfter (flat.accounts[hash]?.getD EMPTY_ACCOUNT)
  -- A word of 0 leaves the storage, and a slot that the entry does not write keeps its word.
  let slots := BlockState.applySlots (flat.storage.getD hash ∅)
    (underHashes (.ofList changes.wordsAfter))
  { -- An account that the entry leaves empty goes.
    accounts :=
      if after = EMPTY_ACCOUNT then flat.accounts.erase hash else flat.accounts.insert hash after
    -- Its storage goes with it, and so does a storage with no slot left.
    storage :=
      if after = EMPTY_ACCOUNT ∨ slots.isEmpty then flat.storage.erase hash
      else flat.storage.insert hash slots
    -- Each new code is kept under its hash.
    code := (Std.ExtTreeMap.ofList changes.newCodes).foldl
      (fun acc codeHash code => acc.insert codeHash code) flat.code }

/-- The flat state after a block, from the one before it and the block access list of the block.

It takes one pass over the list, and does not check the list. -/
def applyAccessList (flat : FlatState) (bal : BlockAccessList) : FlatState :=
  bal.foldl applyAccountChanges flat

end FlatState

end EthLib.Execution.Network
