module

public import EthLib.Execution.Blocks.ApplyAccessList
public import EthLib.Execution.Network.Snap

/-!
# `Execution.Network.SnapFlatState`

A node on snap/2 applies block access lists, writes downloads and computes its state root.

A range of snap has accounts and slots under hashes, and a full node need not know the addresses.

EthLib takes these hashes as the keys of the flat state, and writes lists and parts under them.

See Synchronization Algorithm in [EIP-8189][eip8189] (steps 3 to 7) and [snap][snap-sync] (2 to 5).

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
open EthLib.Execution.State (Account BlockState EMPTY_ACCOUNT State encodeAccount storageEntries)
open EthLib.Execution.Trie (TrieError root)
open EthLib.Serialization.Rlp (Item)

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

/-! ## Reconstruct the tries

The node computes the state root and compares it with the last header.

This is snap step 5 and EIP-8189 step 7.

Both tries take Keccak-256 hashes as keys, as in [Yellow Paper §4.1][yp].

[yp]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex#L257-L299
-/

/-- The storage root from slot hashes and words, omitting zero words. -/
def storageRoot (slots : Std.ExtTreeMap Hash32 U256) : Except TrieError Hash32 := do
  -- In `L_I(k, v) = (KEC(k), RLP(v))`, the key is already `KEC(k)`.
  let entries ← (storageEntries slots).mapError TrieError.rlp
  root keccak256 { secured := false, data := entries }

/-- The [slim accounts][format] of the flat state in hash order.

[format]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/snap.md#data-format -/
def accountsByHash (flat : FlatState) : Except TrieError (List (RangeEntry Item)) :=
  -- The account map already orders the hashes by their bytes.
  flat.accounts.toList.mapM fun (hash, account) => do
    -- Rebuild the storage root from the words under the slot hashes; no slots give the empty root.
    let storageHash ← storageRoot (flat.storage.getD hash ∅)
    return { hash, data := slimAccount account storageHash }

/-- The full account entries under their hashes, each storage root computed from its slots. -/
def trieEntries (flat : FlatState) : Except TrieError (List (ByteArray × ByteArray)) :=
  -- Each account contributes one entry, even when it has no storage.
  flat.accounts.toList.mapM fun (hash, account) => do
    -- `sigma[a]_s = TRIE(L_I*(S))` for the storage `S` at `KEC(a)`, or the empty trie.
    let storageHash ← storageRoot (flat.storage.getD hash ∅)
    -- `p(a) = (KEC(a), RLP((sigma[a]_n, sigma[a]_b, sigma[a]_s, sigma[a]_c)))`.
    let encoded ← (encodeAccount account storageHash).mapError TrieError.rlp
    return (⟨hash.toArray⟩, encoded)

/-- The state root from the accounts and their storage, without the preimages of the keys. -/
def stateRoot (flat : FlatState) : Except TrieError Hash32 := do
  let entries ← flat.trieEntries
  -- `TRIE(L_S(sigma))` with each address already hashed.
  root keccak256 { secured := false, data := entries }

/-! ## Apply block access lists -/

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

/-- Write a downloaded part over the flat state, keeping every entry that the part omits.

Each supplied account replaces the one held, since a range gives the whole account at the pivot.

EthLib chooses to merge the storage of an account one slot at a time. -/
def writePart (held part : FlatState) : FlatState where
  -- A downloaded account gives the code hash even if the code has yet to arrive.
  accounts := held.accounts ∪ part.accounts
  storage := part.storage.foldl (fun acc hash slots =>
    -- A zero word removes its slot.
    let merged := BlockState.applySlots (acc.getD hash ∅) slots
    -- Drop the storage at this hash if no slots remain.
    if merged.isEmpty then acc.erase hash else acc.insert hash merged) held.storage
  -- Keep each supplied code under its hash, without checking it here.
  code := part.code.foldl (fun acc hash code => acc.insert hash code) held.code

/-- The flat state after the pivot moves, given each list and the part downloaded at its block. -/
def snapSync (held : FlatState) (moves : List (BlockAccessList × FlatState)) : FlatState :=
  -- Each list comes decoded and checked against its header, as the catch-up of EIP-8189 does.
  --
  -- Step 3 of EIP-8189 gives the initial part, and steps 4 to 6 repeat in block order.
  moves.foldl (fun flat (bal, part) =>
    -- Apply the list to the partial state before writing the part at the new pivot.
    (flat.applyAccessList bal).writePart part) held

end FlatState

end EthLib.Execution.Network
