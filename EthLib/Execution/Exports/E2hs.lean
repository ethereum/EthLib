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

open EthLib.Exports (ExportError Result PyValue oneLine pyExport toResult)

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
