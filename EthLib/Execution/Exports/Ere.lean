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
open EthLib.Exports (rejectArgument)
open EthLib.Base (Bytes32 U256)
open EthLib.Serialization.E2store (Record)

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

/-- The bytes of an ere file with the given contents, or why they make no file.

The arguments are the reader's, without the list of the parts and the difficulty of each block.

The blocks tell which parts the file holds, and the header of a block holds its difficulty. -/
def encodeEreOf
    (args : Nat × List (ByteArray × ByteArray × Option ByteArray × Option Nat ×
        Option (Option Nat × ByteArray)) ×
      List (UInt16 × ByteArray) × Option Bytes32) : Result ByteArray := do
  let (startingNumber, blocks, others, accumulator) := args
  -- A first number of at least `2^64` has code 0, since the index holds it in 8 bytes.
  unless startingNumber < 2 ^ 64 do
    rejectArgument none s!"a starting number of {startingNumber}, not below 2^64"
  let blocks ← blocks.mapM fun (header, body, receipts, td, proof) => do
    let totalDifficulty ← td.mapM fun td => match U256.ofNat? td with
      | some td => pure td
      -- A total difficulty of at least `2^256` has code 0.
      | none => rejectArgument none s!"a total difficulty of {td}, not below 2^256"
    let proof ← proof.mapM fun
      -- A proof without a type is the record of block 0, written back as it was read.
      | (none, data) => pure (EreProof.genesis data)
      | (some type, object) => match ProofType.ofNat? type with
        | some proofType => pure (EreProof.typed proofType object)
        -- A proof type outside 0 to 4 has code 0.
        | none => rejectArgument none s!"a proof type of {type}, not 0 to 4"
    -- The writer does not read the difficulty, which the header holds.
    return ({ header, body, receipts, totalDifficulty, proof, difficulty := 0 } : EreBlock)
  let others := others.map fun (type, data) => ({ type, data } : Record)
  -- The writer finds the parts from the blocks, so the list of the parts is left empty.
  toResult "ere file not written"
    (encodeEre { startingNumber, components := [], offsets := [], blocks, others, accumulator })

/-- The bytes of an ere file with the given contents.

The arguments are the reader's, without the list of the parts and the difficulty of each block.

An argument of the wrong shape has code 0.

So do a first number of `2^64` or more and a total difficulty of `2^256` or more.

So does an unknown proof type.

A proof object that RLP cannot hold has the code of that fault.

So does a record of `2^32` bytes or more. -/
@[export eth_ere_encode]
def encodeEreExport (args : PyValue) : Result PyValue :=
  pyExport encodeEreOf args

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
