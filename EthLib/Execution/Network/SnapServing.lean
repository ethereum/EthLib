module

public import EthLib.Execution.Network.Snap
public import EthLib.Execution.State.Root

/-!
# `Execution.Network.SnapServing`

The AccountRange answer that a node gives to a GetAccountRange request, from a state that it has.

The sources are the sections [GetAccountRange (0x00)][get] and [AccountRange (0x01)][range].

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

/-- The first accounts, up to the one that brings their total size to `limit` bytes or more.

EthLib chooses the size of an account: the 32 bytes of its hash, and the encoding of its body.

EthLib chooses to keep the account that reaches the limit. -/
def accountsUpToBytes (limit : Nat) : List (RangeEntry Item) → List (RangeEntry Item)
  | [] => []
  | entry :: rest =>
    -- GetAccountRange: the node must return at least one account, so the first one always stays.
    --
    -- The slim body of an account from a state never fails to encode, so it never counts 0.
    let size := 32 + (encode entry.data).toOption.elim 0 ByteArray.size
    entry :: if limit ≤ size then [] else accountsUpToBytes (limit - size) rest

/-- The accounts and the proof with which a node that has `state` answers a GetAccountRange request.

EthLib's reading: the first account past the limit hash may follow others, when the bytes allow it.

EthLib chooses to prove the starting hash of an empty state, and not to leave out the proof. -/
def accountRangeOfState (state : State) (root start limit : Hash32) (responseBytes : Nat) :
    Except TrieError (List (RangeEntry Item) × List ByteArray) := do
  -- GetAccountRange: a node without the state of the root must send the empty reply.
  if (← stateRoot keccak256 state) ≠ root then return ([], [])
  let stored ← accountsByHash state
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

end EthLib.Execution.Network
