module

public import EthLib.Execution.Exports.Snap
public import EthLib.Execution.Exports.Transition
public import EthLib.Execution.Network.SnapCatchUp

/-!
# `Exports.SnapCatchUp`

The C-ABI exports of the catch-up on snap/2, and of what to fetch after a reorganization.

The state takes the form of the state root export, and the answer is its BlockAccessLists data.

A request or reply of the wrong form has code 2.

A refused answer or list has the code of its fault.

Any other argument that does not read has code 0.
-/

public section

namespace EthLib.Execution.Network.Snap.Exports

open EthLib.Exports (ExportError Result PyValue UnreadArgument oneLine pyExport toResult)

/-- A refused answer or list reaches Python with its code, on one line. -/
instance : ExportError CatchUpError where
  code := CatchUpError.code
  message := oneLine

/-- Apply the lists of a snap/2 answer to a state, up to the first absent one.

It gives the state root, the state after these lists, and their number.

The state must hold no empty account ([EIP-7523][eip7523]): a list can delete one its block keeps.

On a part of the state, the result need not be right at an account or a slot that the part lacks.

[eip7523]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7523.md#specification -/
def catchUpOf (args : ByteArray × ByteArray × List Base.Hash32) :
    Result (ByteArray × ByteArray × Nat) := do
  let (state, response, expected) := args
  -- A state that does not read has code 0, since the export reads it itself.
  let pre ← toResult none
    ((State.Exports.ofInput state).mapError fun e => UnreadArgument.mk e.message)
  -- The request is no argument, so the caller checks the request ID of the answer.
  let answer ← run (SnapMessage.decode .snap2 0x09 response)
  let (post, count) ← toResult "access lists rejected" (catchUp pre expected answer.encodedItems)
  let (root, accounts) ← Blocks.Exports.encodeState post
  -- The node asks again from the block after the last list applied.
  return (root, accounts, count)

/-- Apply the block access lists of a snap/2 answer to a state, up to the first absent one.

It takes the state before the first requested block, the BlockAccessLists data, and the list hashes.

A part of that state gives its own root, and any other state can give a wrong root with no error.

It returns the state root, the accounts of the state as RLP, and the number of lists applied. -/
@[export eth_snap_catch_up]
def catchUpExport (args : PyValue) : Result PyValue :=
  pyExport catchUpOf args

/-- Check a snap/2 exchange against the local headers and apply the lists before the first gap. -/
def catchUpResponseOf (args : ByteArray × ByteArray × ByteArray × List ByteArray) :
    Result (ByteArray × ByteArray × Nat) := do
  let (state, request, response, headers) := args
  let pre ← toResult none
    ((State.Exports.ofInput state).mapError fun e => UnreadArgument.mk e.message)
  let req ← run (SnapMessage.decode .snap2 0x08 request)
  let resp ← run (SnapMessage.decode .snap2 0x09 response)
  let localHeaders ← readAccessListHeaders headers
  let (post, count) ← toResult "access lists rejected" (catchUpResponse pre localHeaders req resp)
  let (root, accounts) ← Blocks.Exports.encodeState post
  return (root, accounts, count)

/-- Apply a snap/2 reply checked against its request and authenticated Glamsterdam headers.

Give the state before the first block and one RLP header per requested hash, in request order.

It returns the updated root of the supplied state, its accounts and the number of lists applied. -/
@[export eth_snap_catch_up_response]
def catchUpResponseExport (args : PyValue) : Result PyValue :=
  pyExport catchUpResponseOf args

/-- Give the accounts and the slots that a node on snap/2 fetches after a reorganization.

It takes the block access lists of the old fork and of the new fork. -/
def entriesToFetchOf (args : List ByteArray × List ByteArray) :
    Result (List Base.Address × List (Base.Address × Base.Bytes32)) := do
  let (old, new) := args
  -- A list that does not decode has the error code of such an entry in an answer.
  let decoded (lists : List ByteArray) : Result (List Blocks.BlockAccessList) :=
    toResult "access lists rejected" <| lists.mapM fun bal =>
      (Serialization.Rlp.Codec.decode bal).mapError CatchUpError.decoding
  return Blocks.entriesToFetch (← decoded old) (← decoded new)

/-- Give the accounts and the slots that a node on snap/2 fetches after a reorganization.

It returns the addresses of the accounts, then each slot as its address and its key.

The access lists of each fork start after the common ancestor, and end at the pivot of that fork.

The caller checks each list against its header, and fetches before the new fork's lists apply.

It can name a slot of an account that the new pivot lacks, and the caller drops that slot. -/
@[export eth_snap_entries_to_fetch]
def entriesToFetchExport (args : PyValue) : Result PyValue :=
  -- The caller deletes each slot first: one that is absent at the new pivot comes in no answer.
  --
  -- It checks a slot against the storage root of its account there, which no list holds.
  --
  -- An account that does not exist there goes with its storage, so its slots need no request.
  --
  -- An account holds the hash of its code, so a code that the node lacks needs its own request.
  pyExport entriesToFetchOf args

end EthLib.Execution.Network.Snap.Exports
