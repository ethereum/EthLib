module

public import EthLib.Base.Exports
public import EthLib.Base.Exports.PyValue
public import EthLib.Execution.History.E2hs

/-!
# `Exports.E2hs`

C-ABI exports for e2hs files, callable from the Python C extension.

A rejected file comes back as the code of its error, and a message that names the fault.
-/

public section

namespace EthLib.Execution.History.Exports

open EthLib.Exports (ExportError Result PyValue oneLine pyExport rejectArgument toResult)
open EthLib.Serialization.E2store (Record)

/-- A rejected file reaches Python with its code, and its message prints the error on one line. -/
instance : ExportError E2hsError where
  code := E2hsError.code
  message := oneLine

/-- The contents of an e2hs file, as plain values.

They are the first block number, the blocks and the other records.

Each block is its header, the SSZ of the proof of its header, its body and its receipts.

Each other record is its type and its data. -/
def decodeE2hsOf (bytes : ByteArray) :
    Result (Nat × List (ByteArray × ByteArray × ByteArray × ByteArray) × List (Nat × ByteArray)) :=
  do
  let e2hs ← toResult "e2hs file rejected" (decodeE2hs bytes)
  return (e2hs.startingNumber, e2hs.blocks.map fun b => (b.header, b.proof, b.body, b.receipts),
    e2hs.others.map fun r => (r.type.toNat, r.data))

/-- The contents of an e2hs file.

They are the first block number, the blocks and the other records.

An argument of the wrong shape has code 0.

A file that is not a valid e2hs file has the code of its fault. -/
@[export eth_e2hs_decode]
def decodeE2hsExport (args : PyValue) : Result PyValue :=
  pyExport decodeE2hsOf args

/-- The bytes of an e2hs file with the given contents, or why they make no file.

The arguments are those that the reader gives back: first number, blocks, other records. -/
def encodeE2hsOf
    (args : Nat × List (ByteArray × ByteArray × ByteArray × ByteArray) ×
      List (UInt16 × ByteArray)) : Result ByteArray := do
  let (startingNumber, blocks, others) := args
  -- A first number of at least `2^64` has code 0, since the index holds it in 8 bytes.
  unless startingNumber < 2 ^ 64 do
    rejectArgument none s!"a starting number of {startingNumber}, not below 2^64"
  let blocks := blocks.map fun (header, proof, body, receipts) =>
    ({ header, proof, body, receipts } : E2hsBlock)
  -- A record of a type of the e2hs document would break the file, so it has code 0.
  if let some (type, _) := others.find? (E2HS_TYPES.contains ·.1) then
    rejectArgument none s!"an other record of the type {type}, a type of the e2hs document"
  let others := others.map fun (type, data) => ({ type, data } : Record)
  toResult "e2hs file not written" (encodeE2hs { startingNumber, offsets := [], blocks, others })

/-- The bytes of an e2hs file with the given contents.

The arguments are those that the reader gives back.

The e2hs format is deprecated in favour of ere, so the writer is meant for existing archives.

An argument of the wrong shape, or a first number of at least `2^64`, has code 0.

So does an other record with a type of the e2hs document.

A header or a proof over its SSZ limit has the code of that fault.

So does a record of `2^32` bytes or more. -/
@[export eth_e2hs_encode]
def encodeE2hsExport (args : PyValue) : Result PyValue :=
  pyExport encodeE2hsOf args

/-- The name of an e2hs file on a network, or the fault of the file. -/
def e2hsFileNameOf (args : String × ByteArray) : Result String := do
  let (network, bytes) := args
  let e2hs ← toResult "e2hs file rejected" (decodeE2hs bytes)
  return e2hsFileName network e2hs

/-- The name of an e2hs file on a network, or the fault of the file.

An argument of the wrong shape has code 0. -/
@[export eth_e2hs_file_name]
def e2hsFileNameExport (args : PyValue) : Result PyValue :=
  pyExport e2hsFileNameOf args

end EthLib.Execution.History.Exports
