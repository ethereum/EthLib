module

public import EthLib.Execution.Network.Snap
public import EthLib.Execution.Network.SnapFlatState
public import EthLib.Execution.State.Root
public import EthLib.Execution.State.Tracker

/-!
# `Execution.Network.SnapServing`

A node answers requests for accounts, storage slots and bytecodes from its state or flat state.

For accounts see [GetAccountRange (0x00)][get] and [AccountRange (0x01)][range].

The limit on the response size in bytes is soft, and EthLib chooses how to count against it.

[get]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/snap.md#getaccountrange-0x00
[range]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/snap.md#accountrange-0x01
-/

@[expose] public section

namespace EthLib.Execution.Network

open EthLib.Base
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Execution.State
open EthLib.Execution.Trie
open EthLib.Serialization.Rlp

/-- The accounts of a state, sorted by the hash of the address, each with its body in slim form. -/
def accountsByHash (state : State) : Except TrieError (List (RangeEntry Item)) := do
  let accounts ← state.accounts.toList.mapM fun (address, account) => do
    -- An address without storage has the root of the empty trie.
    let storageHash ← storageRoot keccak256 (state.storage.getD address ∅)
    return { hash := keccak256 ⟨address.toArray⟩, data := slimAccount account storageHash }
  -- The comparison of the bytes, from the first, is the order of the keys in the trie.
  return accounts.mergeSort fun a b => decide (a.hash.toList ≤ b.hash.toList)

/-- The size of an account in an answer.

EthLib chooses the size of an account: the 32 bytes of its hash, and the encoding of its body. -/
def accountEntryBytes (entry : RangeEntry Item) : Nat :=
  -- The slim body of an account from a state never fails to encode, so it never counts 0.
  32 + (encode entry.data).toOption.elim 0 ByteArray.size

/-- The first accounts, up to the one that brings their total size to `limit` bytes or more.

EthLib chooses to keep the account that reaches the limit. -/
def accountsUpToBytes (limit : Nat) : List (RangeEntry Item) → List (RangeEntry Item)
  | [] => []
  | entry :: rest =>
    -- GetAccountRange: the node must return at least one account, so the first one always stays.
    let size := accountEntryBytes entry
    entry :: if limit ≤ size then [] else accountsUpToBytes (limit - size) rest

/-- The accounts and the proof of a GetAccountRange answer, from the complete list of slim accounts.

The caller passes slim bodies that decode, in strictly increasing hash order, after the root check.

EthLib's reading: the first account past the limit hash may follow others, when the bytes allow it.

EthLib chooses to prove the starting hash of an empty state, and not to leave out the proof. -/
def accountRangeOfAccounts (stored : List (RangeEntry Item)) (root start limit : Hash32)
    (responseBytes : Nat) : Except TrieError (List (RangeEntry Item) × List ByteArray) := do
  -- The limit hash is the account hash after which to stop serving data.
  --
  -- With none between the hashes, the node must send the first account past the limit hash, if any.
  --
  -- EthLib's reading: that account may follow others too, as no MUST of the section forbids it.
  let wanted := (accountRangeWanted (fun _ => some stored) root start limit).getD []
  -- GetAccountRange caps the response size in bytes, with a soft limit.
  --
  -- EthLib chooses to count the accounts alone, and not the proof.
  let sent := accountsUpToBytes responseBytes wanted
  -- AccountRange: an answer with the entire state, from the zero hash on, should carry no proof.
  --
  -- For an empty state, no account and no proof would be the empty reply: the state is missing.
  if start = Vector.replicate 32 0 ∧ sent = stored ∧ sent ≠ [] then return (sent, [])
  -- The state trie, with each hash as the key and the full form of the account as the value.
  let trie ← prepareProof keccak256
    { secured := false
      data := stored.filterMap fun entry =>
        (fullAccount entry.data).map fun value => (⟨entry.hash.toArray⟩, value) }
  -- GetAccountRange: the node must prove the starting hash, and the last account that it sends.
  let ends := start :: (sent.getLast?.map (·.hash)).toList
  let paths ← ends.mapM fun hash => trie.proof keccak256 ⟨hash.toArray⟩
  -- The two paths share their upper nodes, and each node goes once.
  return (sent, paths.flatten.eraseDups)

/-- The accounts and the proof with which a node answers a GetAccountRange request from its state.

The byte cut, the proof and EthLib's two choices are those of the shared cut. -/
def accountRangeOfState (state : State) (root start limit : Hash32) (responseBytes : Nat) :
    Except TrieError (List (RangeEntry Item) × List ByteArray) := do
  -- GetAccountRange: a node without the state of the root must send the empty reply.
  if (← stateRoot keccak256 state) ≠ root then return ([], [])
  accountRangeOfAccounts (← accountsByHash state) root start limit responseBytes

/-- The accounts and the proof of a GetAccountRange answer from a flat state, without preimages.

It serves [snap/1 and snap/2][unchanged] alike.

The byte cut, the proof and EthLib's two choices are those of the shared cut.

[unchanged]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-8189.md#unchanged-messages -/
def accountRangeOfFlatState (flat : FlatState) (root start limit : Hash32) (responseBytes : Nat) :
    Except TrieError (List (RangeEntry Item) × List ByteArray) := do
  -- GetAccountRange: a node without the state of the root must send the empty reply.
  if (← flat.stateRoot) ≠ root then return ([], [])
  accountRangeOfAccounts (← flat.accountsByHash) root start limit responseBytes

/-! ## Storage ranges

See [GetStorageRanges (0x02)][get-storage] and [StorageRanges (0x03)][storage].

[get-storage]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/snap.md#getstorageranges-0x02
[storage]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/snap.md#storageranges-0x03
-/

/-- The slots of a storage trie with hashed keys, as a StorageRanges answer sends them. -/
def storageRangeEntries (data : List (ByteArray × ByteArray)) : List (RangeEntry ByteArray) :=
  data.map fun entry => { hash := keccak256 entry.1, data := entry.2 }

/-- The slots of the account under this hash, in trie order, or none for a missing account. -/
def slotsByHash (state : State) (account : Hash32) : Option (List (RangeEntry ByteArray)) := do
  -- Find the address whose hash is the requested account hash.
  let address ← state.accounts.keys.find? fun (a : Address) => keccak256 ⟨a.toArray⟩ == account
  -- An account without storage has an empty range, and a word always encodes.
  let entries ← (storageEntries (state.storage.getD address ∅)).toOption
  -- Sort the hashes, keeping each encoded word with its hash.
  return (storageRangeEntries entries).mergeSort fun a b => decide (a.hash.toList ≤ b.hash.toList)

/-- The whole ranges before the last one, its full trie and the bytes left for it. -/
def splitStorageRanges (bytes : Nat) (range : List (RangeEntry ByteArray)) :
    List (List (RangeEntry ByteArray)) →
      List (List (RangeEntry ByteArray)) × List (RangeEntry ByteArray) × Nat
  | [] => ([], range, bytes)
  | next :: rest =>
    -- EthLib counts the 32 bytes of each slot hash and the encoded word alone.
    let size := (range.map fun entry => 32 + entry.data.size).sum
    -- Even at a limit of zero, continue past empty ranges to reach a slot if one exists.
    if range.isEmpty || size < bytes then
      let (whole, last, left) := splitStorageRanges (bytes - size) next rest
      (range :: whole, last, left)
    else ([], range, bytes)

/-- The first slots through the slot that reaches or exceeds the soft byte limit. -/
def slotsUpToBytes (bytes : Nat) : List (RangeEntry ByteArray) → List (RangeEntry ByteArray)
  | [] => []
  | entry :: rest =>
    -- A node must send at least one slot if one exists.
    let size := 32 + entry.data.size
    entry :: if bytes ≤ size then [] else slotsUpToBytes (bytes - size) rest

/-- The boundary proofs of the last storage range, empty for the whole trie. -/
def storageRangeProof (first : Hash32) (stored sent : List (RangeEntry ByteArray)) :
    Except TrieError (List ByteArray) := do
  -- StorageRanges omits the proof for the entire storage trie.
  if sent = stored then return []
  -- The slot keys are already hashed.
  let trie ← prepareProof keccak256
    { secured := false, data := stored.map fun entry => (⟨entry.hash.toArray⟩, entry.data) }
  -- Prove the starting hash even for an empty suffix, and the last slot if one was sent.
  let ends := first :: (sent.getLast?.map (·.hash)).toList
  let paths ← ends.mapM fun hash => trie.proof keccak256 ⟨hash.toArray⟩
  return paths.flatten.eraseDups

/-- The ranges and proof with which a node answers GetStorageRanges from its state.

As in the serving rule, the caller passes the zero hash for an empty start.

EthLib reads the limit hash as binding no answer, so it takes no argument for it. -/
def storageRangesOfState (state : State) (root : Hash32) (accounts : List Hash32)
    (start : Hash32) (responseBytes : Nat) :
    Except TrieError (List (List (RangeEntry ByteArray)) × List ByteArray) := do
  -- A node without the state of the requested root must send the empty reply.
  if (← stateRoot keccak256 state) ≠ root then return ([], [])
  -- Check every account before the cut, since even one missing account requires the empty reply.
  let some (range :: rest) := accounts.mapM (slotsByHash state) | return ([], [])
  -- Serve whole ranges in request order up to the last account that fits, possibly in part.
  let (whole, last, bytes) := splitStorageRanges responseBytes range rest
  -- Only a request for one account uses the requested start, and the start is inclusive.
  let first := if accounts.length = 1 then start else Vector.replicate 32 0
  let wanted := last.filter fun entry => !decide (entry.hash.toList < first.toList)
  let sent := slotsUpToBytes bytes wanted
  -- Only the last range can need a proof.
  return (whole ++ [sent], ← storageRangeProof first last sent)

/-! ## ByteCodes

[GetByteCodes (0x04)][get] asks for bytecodes by hash in request order.

[ByteCodes (0x05)][reply] allows gaps for missing codes and a shorter answer at a soft limit.

[get]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/snap.md#getbytecodes-0x04
[reply]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/snap.md#bytecodes-0x05
-/

/-- The available bytecodes of a state, up to the one that brings their size to `limit` or more.

EthLib chooses to keep the code that reaches the limit. -/
def byteCodesOfState (state : State) (limit : Nat) : List Hash32 → List ByteArray
  | [] => []
  | hash :: rest =>
    -- GetByteCodes: skip a missing code and continue with the same budget.
    match state.getCode hash with
    | .error _ => byteCodesOfState state limit rest
    | .ok code =>
      -- The peer must send at least one available code, even at a limit of zero.
      --
      -- EthLib counts the code bytes alone and stops before looking up another hash.
      code :: if limit ≤ code.size then [] else byteCodesOfState state (limit - code.size) rest

end EthLib.Execution.Network
