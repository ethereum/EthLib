module

public import EthLib.Execution.Exports.Snap
public import EthLib.Execution.Exports.Transition
public import EthLib.Execution.Network.SnapCatchUp

/-!
# `Exports.SnapCatchUp`

The C-ABI export of the catch-up on snap/2, callable from the Python C extension.

The state takes the form of the state root export, and the answer is its BlockAccessLists data.

Data of another form has code 2, and a refused answer has the code of its fault.

Any other argument that does not read has code 0.
-/

public section

namespace EthLib.Execution.Network.Snap.Exports

open EthLib.Exports (ExportError Result PyValue UnreadArgument oneLine pyExport toResult)

/-- A refused answer with block access lists reaches Python with its code, on one line. -/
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

end EthLib.Execution.Network.Snap.Exports
