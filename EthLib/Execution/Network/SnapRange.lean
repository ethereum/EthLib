module

public import EthLib.Execution.Network.Snap
public import EthLib.Execution.Trie.Range

/-!
# `Execution.Network.SnapRange`

When an AccountRange or StorageRanges answer of a snap peer is valid.

The source is [`execution/snap.md`][snap] of the devp2p specifications.

[snap]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/snap.md

The checks do not read the limit hash.

A peer may answer past it, as the section GetAccountRange (0x00) says.
-/

@[expose] public section

namespace EthLib.Execution.Network

open EthLib.Base
open EthLib.Execution.Trie
open EthLib.Serialization.Rlp (Item)

/-- Why an AccountRange or StorageRanges answer is rejected. -/
inductive SnapRangeError where
  /-- A range fails the range check of its trie. -/
  | range (error : RangeError)
  /-- The body of the account with hash `hash` is not the slim form of an account itself. -/
  | slimAccount (hash : Hash32)
  /-- A StorageRanges answer proves `ranges` ranges, more than the `accounts` its request names.

  A proof with no range counts as one range. -/
  | tooManyRanges (ranges accounts : Nat)
  deriving DecidableEq

/-- The form of the error in Lean syntax, with each value named and the hash in hex. -/
def SnapRangeError.reprPrec : SnapRangeError → Nat → Std.Format
  | .range error, p =>
    constructorFormat "EthLib.Execution.Network.SnapRangeError.range" [reprArg error] p
  | .slimAccount hash, p =>
    constructorFormat "EthLib.Execution.Network.SnapRangeError.slimAccount" [namedArg "hash" hash] p
  | .tooManyRanges ranges accounts, p =>
    constructorFormat "EthLib.Execution.Network.SnapRangeError.tooManyRanges"
      [namedArg "ranges" ranges, namedArg "accounts" accounts] p

instance : Repr SnapRangeError := ⟨SnapRangeError.reprPrec⟩

/-- The stable code of an error.

A failed range check keeps the code of its own error, from 201 on.

The two other codes, 3 and 4, are not codes of a snap message error, so the two kinds never meet.

A new constructor takes a new code, so that each code keeps its meaning. -/
def SnapRangeError.code : SnapRangeError → UInt32
  | .range error => error.code
  | .slimAccount _ => 3
  | .tooManyRanges .. => 4

/-- What a valid AccountRange or StorageRanges answer says. -/
inductive RangeAnswer where
  /-- The empty reply of a peer without the state of the root, or of a requested account. -/
  | noState
  /-- The range reaches the end of its trie. -/
  | toEnd
  /-- The trie holds keys after the range. -/
  | more
  deriving Repr, DecidableEq

/-- The answer of a valid range, from whether its trie holds keys after it. -/
def RangeAnswer.ofMore (more : Bool) : RangeAnswer :=
  -- No signal says that a range reaches the end of its trie, as the section GetAccountRange says.
  --
  -- The proof shows it instead.
  if more then .more else .toEnd

/-- Check the accounts of an AccountRange answer from `start`, in the state trie of `root`.

Each account is a hash of an address and the account in slim form.

The account must be the slim form itself, and its value in the trie is its full form.

No account and no proof is the empty reply of a peer without the state. -/
def verifyAccountRange (root start : Hash32) (accounts : List (RangeEntry Item))
    (proof : List ByteArray) : Except SnapRangeError RangeAnswer := do
  -- GetAccountRange: a peer without the state of the root answers with no account and no proof.
  --
  -- The check reads no entry and no proof as that reply, never as an empty range.
  if accounts.isEmpty && proof.isEmpty then return .noState
  -- Each slim body as its full value in the state trie.
  let entries ← accounts.mapM fun entry => do
    let some value := fullAccount entry.data | throw (.slimAccount entry.hash)
    return (entry.hash, value)
  -- Each range must pass the range check of the trie against its proof.
  --
  -- AccountRange: the accounts from the starting hash, proved there and at the last account.
  let more ← (verifyRange Cryptography.Hash.Keccak.keccak256 root start entries proof).mapError
    .range
  return .ofMore more

/-- Check the ranges of a StorageRanges answer, one for each account from the first.

`roots` holds the storage root of each requested account, in the order of the request.

The starting hash crosses the wire with no fixed length.

The caller passes it on 32 bytes, and an empty one as the zero hash.

No range and no proof is the empty reply of a peer without the state.

A proof with no range shows that the first account holds no slot from the start on.

Otherwise the answer is that of the last range. -/
def verifyStorageRanges (roots : List Hash32) (start : Hash32)
    (slots : List (List (RangeEntry ByteArray))) (proof : List ByteArray) :
    Except SnapRangeError RangeAnswer := do
  -- GetStorageRanges: a peer without the state of the root or of a requested account sends neither.
  --
  -- The check reads no range and no proof as that reply, never as an empty range.
  if slots.isEmpty && proof.isEmpty then return .noState
  -- A proof with no range proves an empty range of the first account.
  let slots := if slots.isEmpty then [[]] else slots
  -- No more ranges than requested accounts.
  if roots.length < slots.length then throw (.tooManyRanges slots.length roots.length)
  -- GetStorageRanges starts at the starting hash for one account.
  --
  -- It asks for whole ranges for several accounts.
  --
  -- So with several accounts, each range starts at the zero hash.
  --
  -- EthLib's reading: the starting hash serves one account; with several, each range starts at 0.
  let first := if roots.length = 1 then start else Vector.replicate 32 0
  -- Each range must pass the range check of the trie against its proof.
  --
  -- The data of a slot is its value in the storage trie.
  let check (root : Hash32) (range : List (RangeEntry ByteArray)) (proof : List ByteArray) :=
    (verifyRange Cryptography.Hash.Keccak.keccak256 root first
      (range.map fun entry => (entry.hash, entry.data)) proof).mapError .range
  let ranges := roots.zip slots
  -- Each range but the last must be the whole storage of its account, so it takes no proof.
  --
  -- A range with no proof must be the whole trie, as the section GetStorageRanges (0x02) says.
  for (root, range) in ranges.dropLast do
    discard <| check root range []
  match ranges.getLast? with
  -- The proof is that of the last range, as the section GetStorageRanges (0x02) says.
  | some (root, range) => return .ofMore (← check root range proof)
  -- The answer holds a range, so this case never occurs.
  | none => return .noState

end EthLib.Execution.Network
