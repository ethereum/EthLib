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

/-- One block of the ere writer, from its plain values, or why they make no block.

It is the block at index `i` of a file that starts at block `startingNumber`. -/
def ereBlockOfArgs (startingNumber i : Nat)
    (args : ByteArray × ByteArray × Option ByteArray × Option Nat ×
      Option (Option Nat × ByteArray)) : Result EreBlock := do
  let (header, body, receipts, td, proof) := args
  let totalDifficulty ← td.mapM fun td => match U256.ofNat? td with
    | some td => pure td
    -- A total difficulty of at least `2^256` has code 0.
    | none => rejectArgument none s!"a total difficulty of {td}, not below 2^256"
  -- The reader keeps the Proof record of block 0 unread in a file that starts at 0.
  let genesis := startingNumber + i = 0
  let proof ← proof.mapM fun
    -- A proof without a type is that record, written back as it was read.
    | (none, data) =>
      if genesis then pure (EreProof.genesis data)
      -- Elsewhere the reader reads a proof with its type, so one without a type has code 0.
      else rejectArgument none
        s!"a proof without a type at block {i}, not block 0 of a file that starts at 0"
    | (some type, object) =>
      -- There a typed proof would read back as its record, so it has code 0.
      if genesis then
        rejectArgument none "a proof with a type at block 0 of a file that starts at 0"
      else match ProofType.ofNat? type with
        | some proofType => pure (EreProof.typed proofType object)
        -- A proof type outside 0 to 4 has code 0.
        | none => rejectArgument none s!"a proof type of {type}, not 0 to 4"
  -- The writer does not read the difficulty, which the header holds.
  return ({ header, body, receipts, totalDifficulty, proof, difficulty := 0 } : EreBlock)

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
  let blocks ← blocks.mapIdxM (ereBlockOfArgs startingNumber)
  -- The index has one column for each part, so blocks that hold different parts have code 0.
  let parts (block : EreBlock) :=
    (block.receipts.isSome, block.totalDifficulty.isSome, block.proof.isSome)
  if let some first := blocks.head? then
    if let some i := blocks.findIdx? (parts · != parts first) then
      rejectArgument none s!"block {i} holds other parts than block 0"
  -- A record of a type of the ere document would break the file, so it has code 0.
  if let some (type, _) := others.find? (ERE_TYPES.contains ·.1) then
    rejectArgument none s!"an other record of the type {type}, a type of the ere document"
  let others := others.map fun (type, data) => ({ type, data } : Record)
  -- The writer finds the parts from the blocks, so the list of the parts is left empty.
  toResult "ere file not written"
    (encodeEre { startingNumber, components := [], offsets := [], blocks, others, accumulator })

/-- The bytes of an ere file with the given contents.

The arguments are the reader's, without the list of the parts and the difficulty of each block.

An argument of the wrong shape has code 0.

So do a first number of `2^64` or more and a total difficulty of `2^256` or more.

So does an unknown proof type, and an other record with a type of the ere document.

So do blocks that hold different parts.

So does a proof without a type, except at block 0 of a file that starts at block 0.

So does a proof with a type there, since the reader keeps that record unread.

A proof object that RLP cannot hold has the code of that fault.

So does a record of `2^32` bytes or more. -/
@[export eth_ere_encode]
def encodeEreExport (args : PyValue) : Result PyValue :=
  pyExport encodeEreOf args

/-- The accumulator root of the blocks of an ere file, or why they give none.

Each block is its header as RLP and its total difficulty.

Only the blocks before the Merge, of nonzero difficulty in their headers, are in the root. -/
def ereAccumulatorRootOf (blocks : List (ByteArray × Option Nat)) : Result Bytes32 := do
  let blocks ← blocks.mapIdxM fun i (header, td) => do
    -- The root needs the total difficulty of each block.
    let some td := td | rejectArgument none s!"no total difficulty at block {i}"
    let some totalDifficulty := U256.ofNat? td
      | rejectArgument none s!"a total difficulty of {td}, not below 2^256"
    -- The difficulty of a block is the one that its header holds, as the reader takes it.
    let difficulty ← toResult "accumulator root not computed"
      ((ereRlpItem i header).bind fun item =>
        (Execution.Network.headerDifficulty item).mapError (.rlp i))
    let block : EreBlock :=
      { header
        body := .empty
        receipts := none
        totalDifficulty := some totalDifficulty
        proof := none
        difficulty }
    return block
  toResult "accumulator root not computed" (preMergeRoot blocks)

/-- The accumulator root of the blocks of an ere file.

Each block is its header as RLP and its total difficulty.

An argument of the wrong shape has code 0.

So do a block without a total difficulty and a total difficulty of `2^256` or more.

A header that does not read, or more than 8192 blocks before the Merge, has the code of that fault.
-/
@[export eth_ere_accumulator_root]
def ereAccumulatorRootExport (args : PyValue) : Result PyValue :=
  pyExport ereAccumulatorRootOf args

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
