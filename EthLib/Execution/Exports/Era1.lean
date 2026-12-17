module

public import EthLib.Base.Exports
public import EthLib.Base.Exports.PyValue
public import EthLib.Execution.History.Era1

/-!
# `Exports.Era1`

C-ABI exports for era1 files, callable from the Python C extension.

A rejected file comes back as the code of its error, and a message that names the fault.
-/

public section

namespace EthLib.Execution.History.Exports

open EthLib.Exports (ExportError Result PyValue oneLine pyExport toResult)
open EthLib.Exports (rejectArgument)
open EthLib.Base (Bytes32 U256)
open EthLib.Serialization.E2store (Record)

/-- A rejected file reaches Python with its code, and its message prints the error on one line. -/
instance : ExportError Era1Error where
  code := Era1Error.code
  message := oneLine

/-- The contents of an era1 file, as plain values.

They are the first block number, the blocks, the other records and the accumulator.

Each block is its header, body and receipts as RLP, and its total difficulty.

Each other record is its type and its data. -/
def decodeEra1Of (bytes : ByteArray) :
    Result (Nat × List (ByteArray × ByteArray × ByteArray × Nat) × List (Nat × ByteArray) ×
      ByteArray) := do
  let era1 ← toResult "era1 file rejected" (decodeEra1 bytes)
  return (era1.startingNumber,
    era1.blocks.map fun b => (b.header, b.body, b.receipts, b.totalDifficulty.toNat),
    era1.others.map fun r => (r.type.toNat, r.data),
    ⟨era1.accumulator.toArray⟩)

/-- The contents of an era1 file.

They are the first block number, the blocks, the other records and the accumulator.

Each block is its header, body and receipts as RLP, and its total difficulty.

Each other record is its type and its data.

An argument of the wrong shape has code 0.

A file that is not a valid era1 file has the code of its fault. -/
@[export eth_era1_decode]
def decodeEra1Export (args : PyValue) : Result PyValue :=
  pyExport decodeEra1Of args

/-- The bytes of an era1 file with the given contents, or why they make no file.

The arguments are what the reader gives back: first number, blocks, others and accumulator. -/
def encodeEra1Of
    (args : Nat × List (ByteArray × ByteArray × ByteArray × Nat) × List (UInt16 × ByteArray) ×
      Bytes32) : Result ByteArray := do
  let (startingNumber, blocks, others, accumulator) := args
  -- A first number of at least `2^64` has code 0, since the index holds it in 8 bytes.
  unless startingNumber < 2 ^ 64 do
    rejectArgument none s!"a starting number of {startingNumber}, not below 2^64"
  let blocks ← blocks.mapM fun (header, body, receipts, td) => do
    let some totalDifficulty := U256.ofNat? td
      -- A total difficulty of at least `2^256` has code 0.
      | rejectArgument none s!"a total difficulty of {td}, not below 2^256"
    return ({ header, body, receipts, totalDifficulty } : Era1Block)
  -- A record of a type of the era1 document would break the file, so it has code 0.
  if let some (type, _) := others.find? (ERA1_TYPES.contains ·.1) then
    rejectArgument none s!"an other record of the type {type}, a type of the era1 document"
  let others := others.map fun (type, data) => ({ type, data } : Record)
  toResult "era1 file not written"
    (encodeEra1 { startingNumber, offsets := [], blocks, others, accumulator })

/-- The bytes of an era1 file with the given contents.

The arguments are those that the reader gives back.

An argument of the wrong shape has code 0.

So do a first number of `2^64` or more and a total difficulty of `2^256` or more.

So does an other record with a type of the era1 document.

A record of `2^32` bytes or more has the code of that fault. -/
@[export eth_era1_encode]
def encodeEra1Export (args : PyValue) : Result PyValue :=
  pyExport encodeEra1Of args

/-- The accumulator root of the blocks of an era1 file, or why they give none.

Each block is its header as RLP and its total difficulty. -/
def era1AccumulatorRootOf (blocks : List (ByteArray × Nat)) : Result Bytes32 := do
  let blocks ← blocks.mapM fun (header, td) => do
    let some totalDifficulty := U256.ofNat? td
      -- A total difficulty of at least `2^256` has code 0.
      | rejectArgument none s!"a total difficulty of {td}, not below 2^256"
    -- The root reads only the hash of the header and the total difficulty.
    return ({ header, body := .empty, receipts := .empty, totalDifficulty } : Era1Block)
  toResult "accumulator root not computed" (accumulatorRoot blocks)

/-- The accumulator root of the blocks of an era1 file.

Each block is its header as RLP and its total difficulty.

An argument of the wrong shape, or a total difficulty of `2^256` or more, has code 0.

More than 8192 blocks have the code of that fault. -/
@[export eth_era1_accumulator_root]
def era1AccumulatorRootExport (args : PyValue) : Result PyValue :=
  pyExport era1AccumulatorRootOf args

end EthLib.Execution.History.Exports
