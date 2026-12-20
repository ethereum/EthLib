module

public import EthLib.Base.Hex
public import EthLib.Execution.History.Era1

/-!
# `Execution.History.E2hs`

E2HS files: the execution blocks of one batch of 8192 numbers, each header with its proof.

The [e2hs document][e2hs] defines them on top of e2store records, and deprecates them for ere.

Each header comes with the proof of the Portal network, as its [block header type][portal] says.

[e2hs]: https://github.com/eth-clients/e2store-format-specs/blob/09453d5c20b769042492a7a19bca9d73ada3d5ad/formats/e2hs.md
[portal]: https://github.com/ethereum/portal-network-specs/blob/650b65f5893930bbf4b0f08edd53fae19f0938ba/history/history-network.md#block-header
-/

@[expose] public section

namespace EthLib.Execution.History

open EthLib.Base
open EthLib.Serialization
open EthLib.Serialization.E2store (Record)

/-- The type of a CompressedHeaderWithProof record.

It is the type `[0x03, 0x01]` that the [e2hs document][e2hs] gives that entry.

[e2hs]: https://github.com/eth-clients/e2store-format-specs/blob/09453d5c20b769042492a7a19bca9d73ada3d5ad/formats/e2hs.md -/
def COMPRESSED_HEADER_WITH_PROOF : UInt16 := 0x0301

/-- The record types of the e2hs document.

They are the five entries of the structure of the [e2hs document][e2hs].

[e2hs]: https://github.com/eth-clients/e2store-format-specs/blob/09453d5c20b769042492a7a19bca9d73ada3d5ad/formats/e2hs.md -/
def E2HS_TYPES : List UInt16 :=
  [E2store.VERSION, COMPRESSED_HEADER_WITH_PROOF, COMPRESSED_BODY, COMPRESSED_RECEIPTS,
    BLOCK_INDEX]

/-- The number of blocks of a file.

The [e2hs document][e2hs] asks every file to hold a contiguous section of 8192 blocks.

[e2hs]: https://github.com/eth-clients/e2store-format-specs/blob/09453d5c20b769042492a7a19bca9d73ada3d5ad/formats/e2hs.md -/
def E2HS_BLOCKS : Nat := 8192

/-- The most bytes of the RLP of a header.

It is `MAX_HEADER_LENGTH`, `2^11`, of the constants of the [Portal history network][portal].

[portal]: https://github.com/ethereum/portal-network-specs/blob/650b65f5893930bbf4b0f08edd53fae19f0938ba/history/history-network.md#constants -/
def MAX_HEADER_LENGTH : Nat := 2048

/-- The most bytes of the proof of a header.

It is `MAX_HEADER_PROOF_LENGTH` of the constants of the [Portal history network][portal].

[portal]: https://github.com/ethereum/portal-network-specs/blob/650b65f5893930bbf4b0f08edd53fae19f0938ba/history/history-network.md#constants -/
def MAX_HEADER_PROOF_LENGTH : Nat := 1024

/-- A header with its proof, as the Portal network sends it. -/
structure HeaderWithProof where
  /-- The RLP of the header. -/
  header : Ssz.SszList UInt8 MAX_HEADER_LENGTH
  /-- The SSZ bytes of the proof, which the reader does not decode. -/
  proof : Ssz.SszList UInt8 MAX_HEADER_PROOF_LENGTH

instance : Ssz.SszType HeaderWithProof :=
  .container ["header", "proof"]
    (fun h => (h.header, h.proof))
    (fun (header, proof) => ⟨header, proof⟩)

/-- One block of a file: its header, body and receipts as RLP, and the proof of its header. -/
structure E2hsBlock where
  /-- The RLP of the header. -/
  header : ByteArray
  /-- The SSZ bytes of the proof of the header. -/
  proof : ByteArray
  /-- The RLP of the body. -/
  body : ByteArray
  /-- The RLP of the receipts. -/
  receipts : ByteArray

/-- What an e2hs file holds. -/
structure E2hs where
  /-- The number of the first block. -/
  startingNumber : Nat
  /-- Where the header of each block starts, from the start of the file. -/
  offsets : List Int
  /-- The blocks, by number. -/
  blocks : List E2hsBlock
  /-- The records between the blocks and the index, of types that the document leaves open. -/
  others : List Record

/-- Why bytes are not an e2hs file. -/
inductive E2hsError where
  /-- The bytes are not an e2store file, or the block index does not read. -/
  | e2store (e : E2store.E2storeError)
  /-- The last record is not a BlockIndex. -/
  | noIndex
  /-- A record between the blocks and the index has a type of the e2hs document.

  So a block is cut short, out of order, or after another record. -/
  | misplacedRecord (type : UInt16)
  /-- The file holds `count` blocks, not 8192. -/
  | blockTotal (count : Nat)
  /-- The block index counts another number of blocks than the file holds. -/
  | blockCount (counted held : Nat)
  /-- The first block number is not a multiple of 8192. -/
  | startingNumber (number : Nat)
  /-- The block index points the block `i` elsewhere than at its header. -/
  | blockOffset (i : Nat)
  /-- A compressed record of the block `i` is not a valid Snappy framed stream. -/
  | frame (i : Nat) (e : Networking.Snappy.FrameError)
  /-- The header with proof of the block `i` is not the SSZ of one. -/
  | ssz (i : Nat) (e : Ssz.Err)
  /-- A part of the block `i` is not one RLP item, or its header lacks a field. -/
  | rlp (i : Nat) (e : Rlp.RlpError)
  /-- The header of the block `i` has the number `actual`, not `expected`, the one of the index. -/
  | blockNumber (i expected actual : Nat)
  /-- The header of the block `i` names the parent `actual`, not `expected`, the block before. -/
  | parentHash (i : Nat) (expected actual : Hash32)
  deriving ErrorRepr

/-- The stable code of an error, one per constructor.

A new constructor takes a new code, so that each code keeps its meaning. -/
def E2hsError.code : E2hsError → UInt32
  | .e2store _ => 1
  | .noIndex => 2
  | .misplacedRecord _ => 3
  | .blockTotal _ => 4
  | .blockCount .. => 5
  | .startingNumber _ => 6
  | .blockOffset _ => 7
  | .frame .. => 8
  | .ssz .. => 9
  | .rlp .. => 10
  | .blockNumber .. => 11
  | .parentHash .. => 12

/-- The blocks at the front of the records, three records each, and the records after them.

A block is a header with its proof, a body and receipts, in that order. -/
def takeTriples (records : List Record) : List (Record × Record × Record) × List Record :=
  go records #[]
where
  /-- The loop, after the blocks `blocks` taken before.

  It calls itself last, so a file of many blocks takes no stack. -/
  go : List Record → Array (Record × Record × Record) →
      List (Record × Record × Record) × List Record
    -- `block-tuple := CompressedHeaderWithProof | CompressedBody | CompressedReceipts`.
    | h :: b :: r :: rest, blocks =>
      if h.type = COMPRESSED_HEADER_WITH_PROOF ∧ b.type = COMPRESSED_BODY ∧
          r.type = COMPRESSED_RECEIPTS then
        go rest (blocks.push (h, b, r))
      else
        (blocks.toList, h :: b :: r :: rest)
    | rest, blocks => (blocks.toList, rest)

/-- The block `i` of a file whose first block has the number `start`, checked alone.

Each compressed record must decompress, the header with its proof as SSZ, the others as RLP.

The header must carry the number of its place.

The result also gives the parent hash of the header. -/
def readE2hsBlock (start i : Nat) (records : Record × Record × Record) :
    Except E2hsError (E2hsBlock × Hash32) := do
  let (h, b, r) := records
  let frames (record : Record) := (Networking.Snappy.decodeFrames record.data).mapError (.frame i)
  let rlpItem (bytes : ByteArray) := (Rlp.decode bytes).mapError (.rlp i)
  -- The header record holds the SSZ of the header with its proof, in Snappy framing.
  let withProof ← (Ssz.SszType.decode (α := HeaderWithProof) (← frames h)).mapError (.ssz i)
  let header : ByteArray := ⟨withProof.header.data⟩
  -- The body and the receipts: `snappyFramed(rlp(body))` and `snappyFramed(rlp(receipts))`.
  let body ← frames b
  let receipts ← frames r
  -- Each part must be one RLP item; only the header is read further.
  let item ← rlpItem header
  discard <| rlpItem body
  discard <| rlpItem receipts
  -- EthLib's check: block `i` of the file has the number `starting-number + i`.
  let number ← (Execution.Network.headerNumber item).mapError (.rlp i)
  unless number = start + i do throw (.blockNumber i (start + i) number)
  let parent ← (Execution.Network.headerParent item).mapError (.rlp i)
  return (⟨header, ⟨withProof.proof.data⟩, body, receipts⟩, parent)

/-- The blocks of a file, from the block `i` on, after the hash of the block before, if any.

The blocks must form a chain. -/
def readE2hsBlocks (start : Nat) :
    Nat → Option Hash32 → List (Record × Record × Record) → Except E2hsError (List E2hsBlock)
  | _, _, [] => .ok []
  | i, before, records :: rest => do
    let (block, parent) ← readE2hsBlock start i records
    -- EthLib's check after a block: the parent hash is the hash of the block before.
    if let some hash := before then
      unless parent = hash do throw (.parentHash i hash parent)
    let hash := Cryptography.Hash.Keccak.keccak256 block.header
    return block :: (← readE2hsBlocks start (i + 1) (some hash) rest)

/-- The e2hs file that the bytes hold, or why they hold none.

The records must follow the order of the e2hs document, and the blocks must form a chain. -/
def decodeE2hs (bytes : ByteArray) : Except E2hsError E2hs := do
  let records ← (E2store.decodeFile bytes).mapError .e2store
  -- A file is the Version record, three records per block, other records, and the index.
  let (triples, after) := takeTriples (records.drop 1)
  let some (others, idx) := E2store.splitLast after | throw .noIndex
  unless idx.type = BLOCK_INDEX do throw .noIndex
  -- EthLib's reading: no other entry takes a type of the e2hs document.
  --
  -- So the blocks end at the first record that does not continue a block.
  if let some other := others.find? (E2HS_TYPES.contains ·.type) then
    throw (.misplacedRecord other.type)
  -- Every E2HS file must contain a contiguous section of 8192 blocks.
  unless triples.length = E2HS_BLOCKS do throw (.blockTotal triples.length)
  -- `block-index := starting-number | index | index | index ... | count`, 8 bytes each.
  let index ← (E2store.readIndex idx.data).mapError .e2store
  unless index.offsets.length = triples.length do
    throw (.blockCount index.offsets.length triples.length)
  -- EthLib's check, where the document is silent: the first number is a multiple of 8192.
  --
  -- The published files start so, and the era of the name of a file is its first number / 8192.
  unless index.startingNumber % E2HS_BLOCKS = 0 do throw (.startingNumber index.startingNumber)
  -- The index of block `i` is the position of its header record, the record `1 + 3 i`.
  --
  -- EthLib's choice: it counts from the start of the file, as the published files do.
  --
  -- The BlockIndex text counts from the start of the index record instead.
  let starts := (E2store.recordStarts 0 records).toArray
  let offsets := index.offsets.toArray
  let misplaced := (List.range triples.length).find? fun i =>
    offsets.getD i 0 ≠ (starts.getD (1 + 3 * i) 0 : Int)
  if let some i := misplaced then throw (.blockOffset i)
  let blocks ← readE2hsBlocks index.startingNumber 0 none triples
  return ⟨index.startingNumber, index.offsets, blocks, others⟩

/-- The name of a file: the network, the era, and the short hash of its last block. -/
def e2hsFileName (network : String) (e2hs : E2hs) : String :=
  -- `era-number`: the batch of 8192 blocks of the file.
  let era := e2hs.startingNumber / E2HS_BLOCKS
  -- `short-hash`: the first 4 bytes of the hash of the last header.
  --
  -- EthLib's choice, as the published files: lower-case hex, and an era of 5 digits.
  let last := (e2hs.blocks.getLast?.map (·.header)).getD .empty
  let short :=
    String.ofList ((Cryptography.Hash.Keccak.keccak256 last).toList.take 4 |>.flatMap byteHexDigits)
  -- `<config-name>-<era-number>-<short-hash>.e2hs`.
  s!"{network}-{E2store.eraDigits era}-{short}.e2hs"

/-! ### The writer -/

/-- The records of the block `i`: its header with its proof, its body and its receipts.

Each is in Snappy framing, and the header with its proof is written as its SSZ. -/
def e2hsBlockRecords (i : Nat) (block : E2hsBlock) : Except E2hsError (List Record) := do
  let frames := Networking.Snappy.encodeFrames
  -- The header and its proof must fit the limits of their SSZ lists.
  if h : block.header.data.size ≤ MAX_HEADER_LENGTH then
    if p : block.proof.data.size ≤ MAX_HEADER_PROOF_LENGTH then
      let withProof : HeaderWithProof := ⟨⟨block.header.data, h⟩, ⟨block.proof.data, p⟩⟩
      let withProof ← (Ssz.SszType.encode withProof).mapError (.ssz i)
      -- `block-tuple := CompressedHeaderWithProof | CompressedBody | CompressedReceipts`.
      return [⟨COMPRESSED_HEADER_WITH_PROOF, frames withProof⟩,
        ⟨COMPRESSED_BODY, frames block.body⟩, ⟨COMPRESSED_RECEIPTS, frames block.receipts⟩]
    else throw (.ssz i (.overLimit MAX_HEADER_PROOF_LENGTH block.proof.size))
  else throw (.ssz i (.overLimit MAX_HEADER_LENGTH block.header.size))

/-- The records of the blocks from the block `i` on, three per block. -/
def e2hsBlocksRecords : Nat → List E2hsBlock → Except E2hsError (List (List Record))
  | _, [] => .ok []
  | i, block :: rest => return (← e2hsBlockRecords i block) :: (← e2hsBlocksRecords (i + 1) rest)

/-- The offsets of the index of an e2hs file, for the records that the writer makes of its blocks.

Each counts from the start of the file to the header record of its block, as the reader counts. -/
def e2hsOffsets (groups : List (List Record)) : List Int :=
  -- The header of a block starts its three records, after the 8 bytes of the Version record.
  (E2store.groupStarts 8 groups).map fun (start : Nat) => (start : Int)

/-- The bytes of an e2hs file, with the index of its blocks.

The e2hs format is deprecated in favour of ere, so the writer is meant for existing archives.

It compresses each part anew, so it computes the offsets of the index from the new records.

It returns an error for a first number of `2^64` or more, which the index cannot hold.

It also returns one for a header or a proof over its SSZ limit or a record of `2^32` bytes or more.
-/
def encodeE2hs (e2hs : E2hs) : Except E2hsError ByteArray := do
  -- The index holds the first number in 8 bytes.
  unless e2hs.startingNumber < 2 ^ 64 do throw (.e2store (.startTooLarge e2hs.startingNumber))
  -- A file is the Version record, three records per block, the other records, and the index.
  let groups ← e2hsBlocksRecords 0 e2hs.blocks
  let front := (⟨E2store.VERSION, .empty⟩ :: groups.flatten) ++ e2hs.others
  -- `block-index := starting-number | index | index | index ... | count`.
  let index := E2store.encodeIndex ⟨e2hs.startingNumber, e2hsOffsets groups⟩
  (E2store.encode (front ++ [⟨BLOCK_INDEX, index⟩])).mapError .e2store

end EthLib.Execution.History
