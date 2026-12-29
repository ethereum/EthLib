module

public import EthLib.Base.Exports
public import EthLib.Base.Exports.PyValue
public import EthLib.Execution.Network.SnapRange

/-!
# `Exports.Snap`

C-ABI exports for the messages of the snap capability, callable from the Python C extension.

A version crosses the boundary as its number, 1 or 2.

A message crosses it as its ID and the RLP encoding of its data.

A refused answer returns false, and a malformed input has code 0.
-/

public section

namespace EthLib.Execution.Network.Snap.Exports

open EthLib.Exports (ExportError Result PyValue UnreadArgument oneLine pyExport rejectArgument
  toResult)
open EthLib.Execution.Network

/-- A message for a rejected message, phrased for someone reading a Python traceback. -/
def snapMessage : SnapError → String
  | .unknownId id => s!"message ID {id} is not used by this snap version"
  | .rlp _ => "message data is not RLP of the expected shape"
  | .pathLength size => s!"a trie node path has {size} bytes, more than 32"
  | .compactPath _ => "a trie node path is not a valid compact encoding"
  | .emptyPathGroup => "a list of trie node paths is empty"
  | .accountHashLength size =>
    s!"the account hash of a storage path list is not 32 bytes long (it has {size})"

/-- A rejected message reaches Python with its code, and its message names the fault. -/
instance : ExportError SnapError where
  code := SnapError.code
  message := snapMessage

/-- The version with a number, or code 0 when EthLib does not specify it. -/
def readVersion (number : UInt64) : Result SnapVersion :=
  match SnapVersion.ofNumber? number.toNat with
  | some v => pure v
  | none => rejectArgument none s!"snap/{number} is not a version that EthLib specifies"

/-- Run a fallible computation of a message, with its error as a code and a message. -/
def run {α : Type} (act : Except SnapError α) : Result α :=
  toResult none act

/-- The canonical data of the message with the ID `id` and the data `data`, on a version.

It reads the message, and returns the data once the message reads.

The decoder takes only the canonical encoding of a message, so the data is that encoding. -/
@[export eth_snap_message_decode]
def decodeExport (version id : UInt64) (data : ByteArray) : Result ByteArray := do
  let v ← readVersion version
  let _ ← run (SnapMessage.decode v id.toNat data)
  return data

/-- Whether the ByteCodes data `response` answers the GetByteCodes data `request`.

It must repeat the request ID, and the codes must hash to requested hashes, in order. -/
@[export eth_snap_codes_answer]
def codesAnswerExport (version : UInt64) (request response : ByteArray) : Result Bool := do
  let v ← readVersion version
  let req ← run (SnapMessage.decode v 0x04 request)
  let resp ← run (SnapMessage.decode v 0x05 response)
  match req, resp with
  | .getByteCodes _ hashes _, .byteCodes _ codes =>
    return SnapMessage.answers req resp && codesAnswer hashes codes
  | _, _ => return false

/-- Whether `response` answers a GetBlockAccessLists `request`, given each block's access list hash.

The request is GetBlockAccessLists data, and the response BlockAccessLists data. -/
@[export eth_snap_access_lists_answer]
def accessListsAnswerExport (request response : ByteArray) (expected : Array ByteArray) :
    Result Bool := do
  let req ← run (SnapMessage.decode .snap2 0x08 request)
  let resp ← run (SnapMessage.decode .snap2 0x09 response)
  let hashes ← expected.toList.mapM fun b =>
    toResult none (Base.exactBytes 32 b fun _ =>
      UnreadArgument.mk "an access list hash is not 32 bytes")
  match resp with
  | .blockAccessLists _ lists =>
    return SnapMessage.answers req resp && accessListsAnswer hashes lists
  | _ => return false

/-- Read the Glamsterdam headers that the caller has authenticated, one per requested block. -/
def readAccessListHeaders (headers : List ByteArray) : Result (List (Blocks.Header .glamsterdam)) :=
  headers.mapM fun header =>
    toResult none ((Serialization.Rlp.Codec.decode header).mapError fun _ =>
      UnreadArgument.mk "header does not decode at Glamsterdam")

/-- Read the snap/2 request and reply and check them against the local headers. -/
def checkAccessListsResponseOf (args : ByteArray × ByteArray × List ByteArray) : Result Bool := do
  let (request, response, headers) := args
  let req ← run (SnapMessage.decode .snap2 0x08 request)
  let resp ← run (SnapMessage.decode .snap2 0x09 response)
  return SnapMessage.checkAccessListsResponse (← readAccessListHeaders headers) req resp

/-- Check a snap/2 BlockAccessLists reply against its request and authenticated Glamsterdam headers.

Give one RLP header per requested hash, in request order. -/
@[export eth_snap_check_access_lists_response]
def checkAccessListsResponseExport (args : PyValue) : Result PyValue :=
  pyExport checkAccessListsResponseOf args

/-- Whether the snap/1 TrieNodes data `response` answers the GetTrieNodes data `request`.

It must repeat the request ID, and hold at most one node per requested node.

A path that cannot be read is an error. -/
@[export eth_snap_trie_nodes_answer]
def trieNodesAnswerExport (request response : ByteArray) : Result Bool := do
  let req ← run (SnapMessage.decode .snap1 0x06 request)
  let resp ← run (SnapMessage.decode .snap1 0x07 response)
  match req, resp with
  | .getTrieNodes _ _ paths _, .trieNodes _ nodes =>
    return SnapMessage.answers req resp && trieNodesAnswer (← run (readGroups paths)) nodes
  | _, _ => return false

/-- The full RLP form of an account, from the RLP encoding of its slim form. -/
@[export eth_snap_full_account]
def fullAccountExport (slim : ByteArray) : Result ByteArray := do
  let some bytes := (Serialization.Rlp.decode slim).toOption.bind fullAccount
    | rejectArgument none "account is not in slim form"
  return bytes

/-- An answer as a Python value: `None` for the empty reply, else whether keys remain. -/
def answerToOption : RangeAnswer → Option Bool
  | .noState => none
  | .toEnd => some false
  | .more => some true

/-- A range answer that does not verify reaches Python with its code, on one line. -/
instance : ExportError SnapRangeError where
  code := SnapRangeError.code
  message := oneLine

/-- A slot of a range from a pair of a key hash and its data. -/
def toRangeEntry (pair : Base.Hash32 × ByteArray) : RangeEntry ByteArray :=
  { hash := pair.1, data := pair.2 }

/-- An account of a range from a pair of a key hash and the RLP encoding of its body.

Bytes that are not RLP stay a byte string, which is never the body of an account.

So the check reports the first account whose body is not the slim form, in order. -/
def toAccountEntry (pair : Base.Hash32 × ByteArray) : RangeEntry Serialization.Rlp.Item :=
  { hash := pair.1, data := (Serialization.Rlp.decode pair.2).toOption.getD (.bytes pair.2) }

/-- Check the accounts of an AccountRange answer, from a root and a start of 32 bytes each.

`None` means the empty reply of a peer without the state.

Otherwise it says whether the state trie holds an account after the last one. -/
def verifyAccountRangeOf
    (args : Base.Hash32 × Base.Hash32 × List (Base.Hash32 × ByteArray) × List ByteArray) :
    Result (Option Bool) := do
  let (root, start, accounts, proof) := args
  answerToOption <$> toResult "range answer does not verify"
    (verifyAccountRange root start (accounts.map toAccountEntry) proof)

/-- Check the accounts of an AccountRange answer, from a root and a start of 32 bytes each.

The arguments are the state root, the start, the accounts and the encodings of the proof nodes.

Each account is a pair of the hash of its address and the RLP encoding of its slim form.

`None` means the empty reply of a peer without the state.

Otherwise it says whether the state trie holds an account after the last one.

An argument of the wrong shape has code 0.

An answer that does not verify has the code of its fault. -/
@[export eth_snap_verify_account_range]
def verifyAccountRangeExport (args : PyValue) : Result PyValue :=
  pyExport verifyAccountRangeOf args

/-- Check the ranges of a StorageRanges answer, against the storage roots of the request.

An empty start is the zero hash.

`None` means the empty reply of a peer without the state.

Otherwise it says whether the last account holds a slot after its range. -/
def verifyStorageRangesOf
    (args : List Base.Hash32 × ByteArray × List (List (Base.Hash32 × ByteArray)) ×
      List ByteArray) : Result (Option Bool) := do
  let (roots, start, slots, proof) := args
  let start ← if start.size = 0 then pure (Vector.replicate 32 0)
    else toResult none (Base.exactBytes 32 start fun size =>
      UnreadArgument.mk s!"bad start size: {size}, expected 0 or 32")
  answerToOption <$> toResult "range answer does not verify"
    (verifyStorageRanges roots start (slots.map (·.map toRangeEntry)) proof)

/-- Check the ranges of a StorageRanges answer, against the storage roots of the request.

The arguments are the storage roots, the start, the ranges and the encodings of the proof nodes.

Each range lists pairs of the hash of a slot and its value in the storage trie.

An empty start is the zero hash, and any other start has 32 bytes.

`None` means the empty reply of a peer without the state.

Otherwise it says whether the last account holds a slot after its range.

An argument of the wrong shape has code 0.

An answer that does not verify has the code of its fault. -/
@[export eth_snap_verify_storage_ranges]
def verifyStorageRangesExport (args : PyValue) : Result PyValue :=
  pyExport verifyStorageRangesOf args

end EthLib.Execution.Network.Snap.Exports
