module

public import EthLib.Base.U256
public import EthLib.Execution.ErrorFormat
public import EthLib.Cryptography.Hash.Keccak
public import EthLib.Execution.Network.Blocks
public import EthLib.Execution.Network.Bodies
public import EthLib.Execution.Network.Receipts
public import EthLib.Networking.Snappy.FrameEncode
public import EthLib.Serialization.E2store
public import EthLib.Serialization.Rlp.Decode
public import EthLib.Serialization.Ssz.Typed.Collections
public import EthLib.Serialization.Ssz.Typed.Container

/-!
# `Execution.History.Era1`

Era1 files: the execution blocks of up to 8192 numbers in a row, before the Merge.

The [era1 document][era1] defines them on top of e2store records.

[era1]: https://github.com/eth-clients/e2store-format-specs/blob/09453d5c20b769042492a7a19bca9d73ada3d5ad/formats/era1.md
-/

@[expose] public section

namespace EthLib.Execution.History

open EthLib.Base
open EthLib.Serialization
open EthLib.Serialization.E2store (Record)

/-- The type `0x0300` of a CompressedHeader record in the [era1 document][era1].

[era1]: https://github.com/eth-clients/e2store-format-specs/blob/09453d5c20b769042492a7a19bca9d73ada3d5ad/formats/era1.md -/
def COMPRESSED_HEADER : UInt16 := 0x0300

/-- The type `0x0400` of a CompressedBody record in the [era1 document][era1].

[era1]: https://github.com/eth-clients/e2store-format-specs/blob/09453d5c20b769042492a7a19bca9d73ada3d5ad/formats/era1.md -/
def COMPRESSED_BODY : UInt16 := 0x0400

/-- The type `0x0500` of a CompressedReceipts record in the [era1 document][era1].

[era1]: https://github.com/eth-clients/e2store-format-specs/blob/09453d5c20b769042492a7a19bca9d73ada3d5ad/formats/era1.md -/
def COMPRESSED_RECEIPTS : UInt16 := 0x0500

/-- The type `0x0600` of a TotalDifficulty record in the [era1 document][era1].

[era1]: https://github.com/eth-clients/e2store-format-specs/blob/09453d5c20b769042492a7a19bca9d73ada3d5ad/formats/era1.md -/
def TOTAL_DIFFICULTY : UInt16 := 0x0600

/-- The type `0x0700` of an Accumulator record in the [era1 document][era1].

[era1]: https://github.com/eth-clients/e2store-format-specs/blob/09453d5c20b769042492a7a19bca9d73ada3d5ad/formats/era1.md -/
def ACCUMULATOR : UInt16 := 0x0700

/-- The type `0x6632`, ASCII `f2`, of a BlockIndex record in the [era1 document][era1].

[era1]: https://github.com/eth-clients/e2store-format-specs/blob/09453d5c20b769042492a7a19bca9d73ada3d5ad/formats/era1.md -/
def BLOCK_INDEX : UInt16 := 0x6632

/-- The record types of the era1 document: the seven entries that the [era1 document][era1] lists.

EthLib reads its grammar so that no other record of a file takes one of them.

So a second Version record, as in two files put together, is not an era1 file.

[era1]: https://github.com/eth-clients/e2store-format-specs/blob/09453d5c20b769042492a7a19bca9d73ada3d5ad/formats/era1.md -/
def ERA1_TYPES : List UInt16 :=
  [E2store.VERSION, COMPRESSED_HEADER, COMPRESSED_BODY, COMPRESSED_RECEIPTS, TOTAL_DIFFICULTY,
    ACCUMULATOR, BLOCK_INDEX]

/-- The most blocks a file holds, the limit of the list under the accumulator.

The [era1 document][era1] limits the accumulator to 8192 header records, and so the file.

[era1]: https://github.com/eth-clients/e2store-format-specs/blob/09453d5c20b769042492a7a19bca9d73ada3d5ad/formats/era1.md -/
def MAX_ERA1_BLOCKS : Nat := 8192

/-- What the accumulator holds for one block. -/
structure HeaderRecord where
  /-- The hash of the block, the Keccak-256 hash of the RLP of its header. -/
  blockHash : Hash32
  /-- The total difficulty of the chain up to and including the block. -/
  totalDifficulty : U256
  deriving DecidableEq, Repr

instance : Ssz.SszType HeaderRecord :=
  .container ["block_hash", "total_difficulty"]
    (fun r => (r.blockHash, r.totalDifficulty))
    (fun (blockHash, totalDifficulty) => ⟨blockHash, totalDifficulty⟩)

/-- One block of a file: its header, body and receipts as RLP, and its total difficulty. -/
structure Era1Block where
  /-- The RLP of the header. -/
  header : ByteArray
  /-- The RLP of the body. -/
  body : ByteArray
  /-- The RLP of the receipts. -/
  receipts : ByteArray
  /-- The total difficulty of the chain up to and including the block. -/
  totalDifficulty : U256

/-- What an era1 file holds. -/
structure Era1 where
  /-- The number of the first block. -/
  startingNumber : Nat
  /-- Where the header of each block starts, from the start of the BlockIndex record. -/
  offsets : List Int
  /-- The blocks, by number. -/
  blocks : List Era1Block
  /-- The records between the blocks and the accumulator, of types the document leaves open. -/
  others : List Record
  /-- The root of the list of each block's hash and total difficulty. -/
  accumulator : Bytes32

/-- Why bytes are not an era1 file. -/
inductive Era1Error where
  /-- The bytes are not an e2store file, or the block index does not read. -/
  | e2store (e : E2store.E2storeError)
  /-- The last two records are not an Accumulator and a BlockIndex. -/
  | noTrailer
  /-- A record between the blocks and the accumulator has a type of the era1 document.

  So a block is cut short, out of order, or after another record. -/
  | misplacedRecord (type : UInt16)
  /-- The file holds more than 8192 blocks. -/
  | tooManyBlocks (count : Nat)
  /-- A TotalDifficulty or Accumulator record does not hold 32 bytes. -/
  | wrongSize (type : UInt16) (size : Nat)
  /-- The block index counts another number of blocks than the file holds. -/
  | blockCount (counted held : Nat)
  /-- The block index points the block `i` elsewhere than at its header. -/
  | blockOffset (i : Nat)
  /-- A compressed record of the block `i` is not a valid Snappy framed stream. -/
  | frame (i : Nat) (e : Networking.Snappy.FrameError)
  /-- A record of the block `i` is not one RLP item, or its header lacks a field. -/
  | rlp (i : Nat) (e : Rlp.RlpError)
  /-- The header of the block `i` has the number `actual`, not `expected`, the one of the index. -/
  | blockNumber (i expected actual : Nat)
  /-- The header of the block `i` names the parent `actual`, not `expected`, the block before. -/
  | parentHash (i : Nat) (expected actual : Hash32)
  /-- The total difficulty `actual` of the block `i` is not `expected`.

  It is the one before plus the difficulty of the block, or for the genesis block its difficulty.
  -/
  | totalDifficulty (i expected actual : Nat)
  /-- The SSZ root of the header records fails. -/
  | ssz (e : Ssz.Err)
  /-- The accumulator `actual` of the file is not `expected`, the root of its header records. -/
  | accumulator (expected actual : Bytes32)
  deriving ErrorRepr

/-- The stable code of an error, one per constructor.

A new constructor takes a new code, so that each code keeps its meaning. -/
def Era1Error.code : Era1Error → UInt32
  | .e2store _ => 1
  | .noTrailer => 2
  | .misplacedRecord _ => 3
  | .tooManyBlocks _ => 4
  | .wrongSize _ _ => 5
  | .blockCount _ _ => 6
  | .blockOffset _ => 7
  | .frame _ _ => 8
  | .rlp _ _ => 9
  | .blockNumber .. => 10
  | .parentHash .. => 11
  | .totalDifficulty .. => 12
  | .ssz _ => 13
  | .accumulator .. => 14

/-- The blocks at the front of the records, four records each, and the records after them.

A block is a header, a body, receipts and a total difficulty, in that order. -/
def takeBlocks (records : List Record) : List (Record × Record × Record × Record) × List Record :=
  go records #[]
where
  /-- The loop, after the blocks `blocks` taken before.

  It calls itself last, so a file of millions of blocks takes no stack. -/
  go : List Record → Array (Record × Record × Record × Record) →
      List (Record × Record × Record × Record) × List Record
    -- `block-tuple := CompressedHeader | CompressedBody | CompressedReceipts | TotalDifficulty`.
    | h :: b :: r :: t :: rest, blocks =>
      if h.type = COMPRESSED_HEADER ∧ b.type = COMPRESSED_BODY ∧
          r.type = COMPRESSED_RECEIPTS ∧ t.type = TOTAL_DIFFICULTY then
        go rest (blocks.push (h, b, r, t))
      else
        (blocks.toList, h :: b :: r :: t :: rest)
    | rest, blocks => (blocks.toList, rest)

/-- The records before the last two, and the last two, if there are two.

The records are read from the back, so the work takes no stack. -/
def splitLastTwo (records : List Record) : Option (List Record × Record × Record) :=
  match records.reverse with
  | b :: a :: front => some (front.reverse, a, b)
  | _ => none

/-- The 32 bytes of a TotalDifficulty or Accumulator record. -/
def bytes32Of (record : Record) : Except Era1Error Bytes32 :=
  exactBytes 32 record.data (.wrongSize record.type)

/-- The data of the compressed record of the block `i`. -/
def decompressRecord (i : Nat) (record : Record) : Except Era1Error ByteArray :=
  (Networking.Snappy.decodeFrames record.data).mapError (.frame i)

/-- The one RLP item of the bytes of a record of the block `i`. -/
def rlpItem (i : Nat) (bytes : ByteArray) : Except Era1Error Rlp.Item :=
  (Rlp.decode bytes).mapError (.rlp i)

/-- The block `i` of a file whose first block has the number `start`, checked alone.

Each compressed record must decompress to one RLP item.

The header must carry the number of its place.

The result also gives the difficulty and the parent hash of the header. -/
def readBlock (start i : Nat) (records : Record × Record × Record × Record) :
    Except Era1Error (Era1Block × Nat × Hash32) := do
  let (h, b, r, t) := records
  -- Each compressed record holds the RLP of its part, in the framing format of Snappy.
  let header ← decompressRecord i h
  let body ← decompressRecord i b
  let receipts ← decompressRecord i r
  -- Each part must be one RLP item; only the header is read further.
  let item ← rlpItem i header
  discard <| rlpItem i body
  discard <| rlpItem i receipts
  -- EthLib's check: block `i` of the file has the number `starting-number + i`.
  let number ← (Execution.Network.headerNumber item).mapError (.rlp i)
  unless number = start + i do throw (.blockNumber i (start + i) number)
  -- The difficulty and the parent hash of the header, for the chain checks.
  let difficulty ← (Execution.Network.headerDifficulty item).mapError (.rlp i)
  let parent ← (Execution.Network.headerParent item).mapError (.rlp i)
  -- TotalDifficulty holds the total difficulty of the chain up to and including the block.
  --
  -- It is 32 bytes little-endian.
  let td := BitVec.ofNat 256 (Base.ByteOrder.ofLE (← bytes32Of t))
  return (⟨header, body, receipts, td⟩, difficulty, parent)

/-- The blocks of a file, from the block `i` on, after the block before them.

The block before is its hash and total difficulty, or none at the first block.

The blocks must form a chain. -/
def readBlocks (start : Nat) :
    Nat → Option (Hash32 × Nat) → List (Record × Record × Record × Record) →
      Except Era1Error (List Era1Block)
  | _, _, [] => .ok []
  | i, before, records :: rest => do
    let (block, difficulty, parent) ← readBlock start i records
    let td := block.totalDifficulty.toNat
    -- The era1 document asks none of the checks below, which EthLib adds for the chain.
    match before with
    -- EthLib's check after a block: the parent hash is the hash of the block before.
    --
    -- And the total difficulty is the one before plus the difficulty of this block.
    | some (hash, tdBefore) =>
      unless parent = hash do throw (.parentHash i hash parent)
      unless td = tdBefore + difficulty do throw (.totalDifficulty i (tdBefore + difficulty) td)
    -- EthLib's check at the genesis block: its total difficulty is its difficulty.
    --
    -- A first block numbered 0 is the genesis block.
    --
    -- A first block with another number has no block before it in the file, so it is not checked.
    | none =>
      if start = 0 ∧ td ≠ difficulty then throw (.totalDifficulty i difficulty td)
    -- The hash of the block, the Keccak-256 hash of the RLP of its header.
    let hash := Cryptography.Hash.Keccak.keccak256 block.header
    return block :: (← readBlocks start (i + 1) (some (hash, td)) rest)

/-- The root of a list of header records, which holds at most 8192 of them. -/
def headerRecordsRoot (records : Array HeaderRecord) (bound : records.size ≤ MAX_ERA1_BLOCKS) :
    Except Ssz.Err Bytes32 :=
  -- The accumulator is the hash tree root of the list of header records, at most 8192 long.
  Ssz.SszType.hashTreeRoot (⟨records, bound⟩ : Ssz.SszList HeaderRecord MAX_ERA1_BLOCKS)

/-- The root of the list of each block's hash and total difficulty.

The list holds at most 8192 records. -/
def accumulatorRoot (blocks : List Era1Block) : Except Era1Error Bytes32 := do
  -- `header-record := { block-hash: Bytes32, total-difficulty: Uint256 }`, for each block.
  let records := blocks.toArray.map fun block =>
    (⟨Cryptography.Hash.Keccak.keccak256 block.header, block.totalDifficulty⟩ : HeaderRecord)
  -- The hash tree root of the list of header records, at most 8192 long.
  if bound : records.size ≤ MAX_ERA1_BLOCKS then
    (headerRecordsRoot records bound).mapError .ssz
  else
    throw (.tooManyBlocks records.size)

/-- The era1 file that the bytes hold, or why they hold none.

The records must follow the order of the era1 document, and the blocks must form a chain. -/
def decodeEra1 (bytes : ByteArray) : Except Era1Error Era1 := do
  let records ← (E2store.decodeFile bytes).mapError .e2store
  -- `era1 := Version | block-tuple* | other-entries* | Accumulator | BlockIndex`.
  --
  -- A file is a Version record, four records per block, other records, the Accumulator, the index.
  --
  -- The Version record comes first, as decoding the file checks.
  let (tuples, after) := takeBlocks (records.drop 1)
  -- The last two records are the Accumulator and the BlockIndex.
  let some (others, acc, idx) := splitLastTwo after | throw .noTrailer
  unless acc.type = ACCUMULATOR ∧ idx.type = BLOCK_INDEX do throw .noTrailer
  -- EthLib's reading: no other entry takes a type of the era1 document.
  if let some other := others.find? (ERA1_TYPES.contains ·.type) then
    throw (.misplacedRecord other.type)
  -- At most 8192 blocks, the limit of the accumulator.
  unless tuples.length ≤ MAX_ERA1_BLOCKS do throw (.tooManyBlocks tuples.length)
  -- The position of each record, computed once the count of blocks is known to be within bounds.
  let starts := (E2store.recordStarts 0 records).toArray
  -- `block-index := starting-number | index | index | index ... | count`.
  --
  -- The block index gives the first block number and where the header of each block starts.
  --
  -- The era1 document gives the order of its fields, but not their width or sign.
  --
  -- EthLib takes the layout of a SlotIndex record: 8 bytes each, little-endian, offsets signed.
  let index ← (E2store.readIndex idx.data).mapError .e2store
  -- The count is the number of blocks.
  unless index.offsets.length = tuples.length do
    throw (.blockCount index.offsets.length tuples.length)
  -- Every index is the offset of a block's entry, counted from the start of the BlockIndex entry.
  --
  -- Index `i` must point at the CompressedHeader record of block `i`, the record `1 + 4 i`.
  let indexStart := bytes.size - 8 - idx.data.size
  let offsets := index.offsets.toArray
  let misplaced := (List.range tuples.length).find? fun i =>
    (indexStart : Int) + offsets.getD i 0 ≠ starts.getD (1 + 4 * i) 0
  if let some i := misplaced then throw (.blockOffset i)
  -- The blocks, numbered from `starting-number`, each checked against the one before by EthLib.
  --
  -- They must form a chain from the first number of the index, with their total difficulties.
  let blocks ← readBlocks index.startingNumber 0 none tuples
  -- The Accumulator record is the root of the header records of the blocks.
  --
  -- That is the SSZ root of the list of each block's hash and total difficulty.
  let accumulator ← bytes32Of acc
  let root ← accumulatorRoot blocks
  unless root = accumulator do throw (.accumulator root accumulator)
  return ⟨index.startingNumber, index.offsets, blocks, others, accumulator⟩

/-! ### The body and the receipts against the header -/

/-- Why the body or the receipts of a block do not match its header. -/
inductive Era1BodyReceiptsError where
  /-- The header of the block `i` is not one RLP item, or does not decode at its fork. -/
  | header (i : Nat) (e : Rlp.RlpError)
  /-- The body of the block `i` is not one RLP item, or fails the check against its header. -/
  | body (i : Nat) (e : Network.BodyError)
  /-- The receipts of the block `i` do not read, or do not have the receipts root of the header. -/
  | receipts (i : Nat)

/-- Check the body and the receipts of the block `i` against its header.

`forkOf` is the fork that the caller's chain gives to a block number.

[EIP-2718][eip-2718] gives the consensus form of a receipt, the one that the receipts root covers.

[eip-2718]: https://eips.ethereum.org/EIPS/eip-2718#receipts -/
def checkEra1BodyReceipts (forkOf : Nat → Fork) (i : Nat) (block : Era1Block) :
    Except Era1BodyReceiptsError Unit := do
  -- The header, decoded at the fork of its own number.
  let ⟨fork, header⟩ ← (Rlp.decode block.header >>= Blocks.Header.ofItemAtNumber forkOf).mapError
    (.header i)
  let body ← (Rlp.decode block.body).mapError (.body i ∘ .decoding)
  -- The body check of eth.md: the roots and the ommers hash, the ommers and the transactions.
  (Network.checkBody header { item := body, bytes := block.body }).mapError (.body i)
  -- EthLib's reading: `rlp(receipts)` lists the receipts in their consensus form.
  let receipts ← (Rlp.decode block.receipts >>= Rlp.Item.toItems).mapError fun _ => .receipts i
  -- eth/68 sends that form, and the receipts root of the header is the trie root over it.
  unless Network.receiptsMatch .eth68 fork header.receiptRoot receipts do throw (.receipts i)

/-- Check the body and the receipts of each block of a file against its header.

The accumulator covers only the headers, so it does not tie a body or receipts to their header.

This check does, with a fork for each block number. -/
def checkEra1BodiesReceipts (forkOf : Nat → Fork) (era1 : Era1) :
    Except Era1BodyReceiptsError Unit :=
  era1.blocks.zipIdx.forM fun (block, i) => checkEra1BodyReceipts forkOf i block

/-! ### The writer -/

/-- The records of a block: its three parts in Snappy framing, then its total difficulty. -/
def era1BlockRecords (block : Era1Block) : List Record :=
  -- `block-tuple := CompressedHeader | CompressedBody | CompressedReceipts | TotalDifficulty`.
  [⟨COMPRESSED_HEADER, Networking.Snappy.encodeFrames block.header⟩,
    ⟨COMPRESSED_BODY, Networking.Snappy.encodeFrames block.body⟩,
    ⟨COMPRESSED_RECEIPTS, Networking.Snappy.encodeFrames block.receipts⟩,
    -- The total difficulty is 32 bytes, little-endian.
    ⟨TOTAL_DIFFICULTY, ⟨(ByteOrder.toLE 32 block.totalDifficulty.toNat).toArray⟩⟩]

/-- The records of a file before its index: Version, the blocks, the others, the Accumulator. -/
def era1FrontRecords (era1 : Era1) : List Record :=
  -- `era1 := Version | block-tuple* | other-entries* | Accumulator | BlockIndex`.
  (⟨E2store.VERSION, .empty⟩ :: era1.blocks.flatMap era1BlockRecords) ++ era1.others ++
    [⟨ACCUMULATOR, ⟨era1.accumulator.toArray⟩⟩]

/-- The offsets of the index of an era1 file, for the records that the writer makes.

Each counts from the start of the index record to the header record of its block. -/
def era1Offsets (era1 : Era1) : List Int :=
  -- The index record starts where the records before it end.
  let indexStart := E2store.encodedSize (era1FrontRecords era1)
  -- The header of a block starts its four records, after the 8 bytes of the Version record.
  (E2store.groupStarts 8 (era1.blocks.map era1BlockRecords)).map fun (start : Nat) =>
    (start : Int) - indexStart

/-- The bytes of an era1 file, with the index of its blocks.

The writer compresses each part anew, so it computes the offsets of the index from the new records.

It copies the accumulator, which the reader checks against the root of the blocks.

It fails only on a first number of `2^64` or more, or on a record of `2^32` bytes or more. -/
def encodeEra1 (era1 : Era1) : Except Era1Error ByteArray := do
  -- The index holds the first number in 8 bytes.
  unless era1.startingNumber < 2 ^ 64 do throw (.e2store (.startTooLarge era1.startingNumber))
  -- `block-index := starting-number | index | index | index ... | count`.
  let index := E2store.encodeIndex ⟨era1.startingNumber, era1Offsets era1⟩
  (E2store.encode (era1FrontRecords era1 ++ [⟨BLOCK_INDEX, index⟩])).mapError .e2store

end EthLib.Execution.History
