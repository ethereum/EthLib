module

public import EthLib.Execution.Network.SnapFlatState
public import EthLib.Execution.Network.SnapRange

/-!
# Flat state from decoded snap ranges at one pivot

The caller matches request IDs and supplies both starting hashes as in the range checks.

See [snap, Data format and messages 0x00 to 0x03][snap] and [EIP-8189, Unchanged Messages][eip].

[snap]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/snap.md#L110-L274
[eip]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8189.md#unchanged-messages
-/

@[expose] public section

namespace EthLib.Execution.Network

open EthLib.Base
open EthLib.Serialization.Rlp

/-- An AccountRange reply and a StorageRanges reply for accounts in it. -/
structure SnapRanges where
  /-- The starting account hash. -/
  accountOrigin : Hash32
  /-- The accounts in slim form. -/
  accounts : List (RangeEntry Item)
  /-- The boundary proof for the accounts. -/
  accountProof : List ByteArray
  /-- The account hashes of GetStorageRanges, in request order. -/
  requested : List Hash32
  /-- The starting slot hash for a single account. -/
  slotOrigin : Hash32
  /-- The ranges of slots in reply order. -/
  slots : List (List (RangeEntry ByteArray))
  /-- The boundary proof for the last range of slots. -/
  slotProof : List ByteArray

namespace SnapRanges

/-- Why a node cannot take a flat part from the replies. -/
inductive Error where
  /-- A range failed its check. -/
  | range (error : SnapRangeError)
  /-- A requested storage root is missing from the accounts. -/
  | missingAccount
  /-- An entry failed to decode. -/
  | rlp (error : RlpError)
  deriving DecidableEq

/-- Decode values under their hashes, keeping the first value at a repeated hash. -/
def decodeByHash {α β : Type} (decode : α → Except RlpError β) (entries : List (Hash32 × α)) :
    Except RlpError (Std.ExtTreeMap Hash32 β) :=
  entries.foldrM (fun (hash, data) acc => do return acc.insert hash (← decode data)) ∅

/-- The account hashes that need storage roots.

A reply with neither slots nor proof needs no root. -/
def storageAccounts (r : SnapRanges) : List Hash32 :=
  if r.slots.isEmpty && r.slotProof.isEmpty then [] else r.requested

/-- A proof alone gives an empty range for the first account. -/
def slotRanges (r : SnapRanges) : List (List (RangeEntry ByteArray)) :=
  if r.slots.isEmpty then [[]] else r.slots

/-- The slot hashes and encoded words that enter the trie check. -/
def slotEntries (slots : List (RangeEntry ByteArray)) : List (Hash32 × ByteArray) :=
  slots.map fun slot => (slot.hash, slot.data)

/-- Check both replies at the pivot root and return their two answers and the flat part.

For accounts alone, pass no slots and no slot proof.

The part supplies no code and makes no write for a missing word. -/
def receive (r : SnapRanges) (pivot : Hash32) :
    Except Error (RangeAnswer × RangeAnswer × FlatState) := do
  -- AccountRange authenticates the full encoding of each slim account.
  let a ← (verifyAccountRange pivot r.accountOrigin r.accounts r.accountProof).mapError Error.range
  let accounts ← (decodeByHash ofSlimAccount
    (r.accounts.map fun entry => (entry.hash, entry.data))).mapError Error.rlp
  -- GetStorageRanges names the accounts in the order of their storage roots.
  let some roots := r.storageAccounts.mapM (fun hash => accounts[hash]?.map Prod.snd)
    | throw .missingAccount
  let s ← (verifyStorageRanges roots r.slotOrigin r.slots r.slotProof).mapError Error.range
  -- Each range but the last is complete, so the first occurrence suffices for a repeated hash.
  let storage ← (decodeByHash (fun slots => decodeByHash Codec.decode (slotEntries slots))
    (r.storageAccounts.zip r.slotRanges)).mapError Error.rlp
  -- The flat state keeps the code hash and omits the storage root.
  return (a, s, { accounts := accounts.map fun _ pair => pair.1, storage, code := ∅ })

end SnapRanges

end EthLib.Execution.Network
