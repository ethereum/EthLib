module

public import EthLib.Base.Exports
public import EthLib.Base.Exports.PyValue
public import EthLib.Execution.History.Ere

/-!
# `Exports.Ere`

C-ABI exports for ere files, callable from the Python C extension.

A rejected file comes back as the code of its error, and a message that names the fault.
-/

public section

namespace EthLib.Execution.History.Exports

open EthLib.Exports (ExportError Result PyValue oneLine pyExport toResult)

/-- A rejected file reaches Python with its code, and its message prints the error on one line. -/
instance : ExportError EreError where
  code := EreError.code
  message := oneLine

/-- The contents of an ere file, as plain values.

They are the first number, the types of the parts, the blocks, the other records, the accumulator.

Each block is its header and body as RLP, and its difficulty.

It also has its receipts, total difficulty and proof, or none if the file does not hold them.

A proof is its type and the SSZ bytes of its object, or no type and the unread data at block 0.

Each other record is its type and its data. -/
def decodeEreOf (bytes : ByteArray) :
    Result (Nat × List Nat ×
      List (ByteArray × ByteArray × Option ByteArray × Option Nat ×
        Option (Option Nat × ByteArray) × Nat) ×
      List (Nat × ByteArray) × Option ByteArray) := do
  let ere ← toResult "ere file rejected" (decodeEre bytes)
  return (ere.startingNumber, ere.components.map (·.toNat),
    ere.blocks.map fun b =>
      (b.header, b.body, b.receipts, b.totalDifficulty.map (·.toNat),
        b.proof.map fun
          | .typed proofType object => (some proofType.toNat, object)
          | .genesis data => (none, data),
        b.difficulty),
    ere.others.map fun r => (r.type.toNat, r.data),
    ere.accumulator.map fun a => ⟨a.toArray⟩)

/-- The contents of an ere file.

They are the first number, the types of the parts, the blocks, the other records, the accumulator.

Each block is its header and body as RLP, and its difficulty.

It also has its receipts, total difficulty and proof, or none if the file does not hold them.

A proof is its type and the SSZ bytes of its object, or no type and the unread data at block 0.

Each other record is its type and its data.

An argument of the wrong shape has code 0.

A file that is not a valid ere file has the code of its fault. -/
@[export eth_ere_decode]
def decodeEreExport (args : PyValue) : Result PyValue :=
  pyExport decodeEreOf args

/-- The name of an ere file on the network `network`, or the fault of the file.

It gives the era, the short hash of the last block and the profile of the parts it holds. -/
def ereFileNameOf (args : String × ByteArray) : Result String := do
  let (network, bytes) := args
  let ere ← toResult "ere file rejected" (decodeEre bytes)
  return ereFileName network ere

/-- The name of an ere file on a network, or the fault of the file.

An argument of the wrong shape has code 0. -/
@[export eth_ere_file_name]
def ereFileNameExport (args : PyValue) : Result PyValue :=
  pyExport ereFileNameOf args

end EthLib.Execution.History.Exports
