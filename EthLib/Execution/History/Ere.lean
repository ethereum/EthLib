module

public import EthLib.Base.Hex
public import EthLib.Execution.History.Era1
public import EthLib.Serialization.Rlp.Encode

/-!
# `Execution.History.Ere`

Ere files: the execution blocks of one batch of 8192 numbers, before or after the Merge.

The [ere document][ere] defines them on top of e2store records.

Its [DynamicBlockIndex][index] finds each part of each block, and a reader names a part by its type.

[ere]: https://github.com/eth-clients/e2store-format-specs/blob/09453d5c20b769042492a7a19bca9d73ada3d5ad/formats/ere.md
[index]: https://github.com/eth-clients/e2store-format-specs/blob/09453d5c20b769042492a7a19bca9d73ada3d5ad/types/0x6732.md
-/

@[expose] public section

namespace EthLib.Execution.History

open EthLib.Base
open EthLib.Serialization
open EthLib.Serialization.E2store (Record)

/-- The type `[0x0a, 0x00]` of a CompressedSlimReceipts record in the [ere document][ere].

[ere]: https://github.com/eth-clients/e2store-format-specs/blob/09453d5c20b769042492a7a19bca9d73ada3d5ad/formats/ere.md#specification -/
def COMPRESSED_SLIM_RECEIPTS : UInt16 := 0x0a00

/-- The type `[0x0b, 0x00]` of a Proof record in the [ere document][ere].

[ere]: https://github.com/eth-clients/e2store-format-specs/blob/09453d5c20b769042492a7a19bca9d73ada3d5ad/formats/ere.md#specification -/
def PROOF : UInt16 := 0x0b00

/-- The type `[0x67, 0x32]`, ASCII `g2`, of a DynamicBlockIndex record in the [ere document][ere].

[ere]: https://github.com/eth-clients/e2store-format-specs/blob/09453d5c20b769042492a7a19bca9d73ada3d5ad/formats/ere.md#specification -/
def DYNAMIC_BLOCK_INDEX : UInt16 := 0x6732

/-- The record types of the ere document: the eight entries of its [specification][ere].

EthLib reads its grammar so that no other record of a file takes one of them.

So a second Version record, as in two files put together, is not an ere file.

[ere]: https://github.com/eth-clients/e2store-format-specs/blob/09453d5c20b769042492a7a19bca9d73ada3d5ad/formats/ere.md#specification -/
def ERE_TYPES : List UInt16 :=
  [E2store.VERSION, COMPRESSED_HEADER, COMPRESSED_BODY, COMPRESSED_SLIM_RECEIPTS, PROOF,
    TOTAL_DIFFICULTY, ACCUMULATOR, DYNAMIC_BLOCK_INDEX]

/-- The types of the parts of each block, in the order of the index.

The header and the body come first.

Then come the receipts, the total difficulty and the proof, of those that the file holds. -/
def componentTypes (receipts totalDifficulty proof : Bool) : List UInt16 :=
  -- `indexes := header-index | body-index | receipts-index? | difficulty-index? | proof-index?`.
  [COMPRESSED_HEADER, COMPRESSED_BODY] ++ (if receipts then [COMPRESSED_SLIM_RECEIPTS] else []) ++
    (if totalDifficulty then [TOTAL_DIFFICULTY] else []) ++ (if proof then [PROOF] else [])

/-- The object that a proof of a block holds, by the number of its type. -/
inductive ProofType where
  /-- Type 0: the block against the accumulator of the hashes before the Merge. -/
  | historicalHashesAccumulator
  /-- Type 1: the block against the historical roots of the beacon chain. -/
  | historicalRoots
  /-- Type 2: the block against the historical summaries, as Capella proves it. -/
  | historicalSummariesCapella
  /-- Type 3: the block against the historical summaries, as Deneb proves it. -/
  | historicalSummariesDeneb
  /-- Type 4: the block against the historical summaries, as Gloas proves it. -/
  | historicalSummariesGloas
  deriving DecidableEq, Repr

/-- The type that the number `n` names, if any. -/
def ProofType.ofNat? : Nat → Option ProofType
  -- The table of proof types: 0 to 4.
  | 0 => some .historicalHashesAccumulator
  | 1 => some .historicalRoots
  | 2 => some .historicalSummariesCapella
  | 3 => some .historicalSummariesDeneb
  | 4 => some .historicalSummariesGloas
  | _ => none

/-- The number of a type. -/
def ProofType.toNat : ProofType → Nat
  | .historicalHashesAccumulator => 0
  | .historicalRoots => 1
  | .historicalSummariesCapella => 2
  | .historicalSummariesDeneb => 3
  | .historicalSummariesGloas => 4

/-- The proof of a block, as its record holds it. -/
inductive EreProof where
  /-- A proof of the type `proofType`, and the SSZ bytes of its object, unread by the reader. -/
  | typed (proofType : ProofType) (object : ByteArray)
  /-- The proof record of block 0, unread, since a file does not name its network: its data. -/
  | genesis (data : ByteArray)

/-- One block of a file, with the parts that the file holds. -/
structure EreBlock where
  /-- The RLP of the header. -/
  header : ByteArray
  /-- The RLP of the body. -/
  body : ByteArray
  /-- The RLP of the receipts, without their Bloom filters, if the file holds receipts. -/
  receipts : Option ByteArray
  /-- The total difficulty of the chain up to and including the block, if the file holds it. -/
  totalDifficulty : Option U256
  /-- The proof of the block, if the file holds proofs. -/
  proof : Option EreProof
  /-- The difficulty that the header carries: zero after the Merge. -/
  difficulty : Nat

/-- What an ere file holds. -/
structure Ere where
  /-- The number of the first block. -/
  startingNumber : Nat
  /-- The types of the parts of each block, in the order of the index. -/
  components : List UInt16
  /-- For each block, where each of its parts starts, from the start of the index record. -/
  offsets : List (List Int)
  /-- The blocks, by number. -/
  blocks : List EreBlock
  /-- The records after the parts of the blocks, of types that the document leaves open. -/
  others : List Record
  /-- The root of the list of each block's hash and total difficulty before the Merge, if any. -/
  accumulator : Option Bytes32

/-- Why bytes are not an ere file. -/
inductive EreError where
  /-- The bytes are not an e2store file. -/
  | e2store (e : E2store.E2storeError)
  /-- The last record is not a DynamicBlockIndex. -/
  | noIndex
  /-- A record after the parts of the blocks has a type of the ere document.

  So a part is out of order, or after another record. -/
  | misplacedRecord (type : UInt16)
  /-- The file holds no header. -/
  | noBlocks
  /-- The file holds more than 8192 blocks. -/
  | tooManyBlocks (count : Nat)
  /-- The file holds `count` records of the type `type` for `blocks` blocks.

  The body is a part of each block, and the other parts are in each block or in none. -/
  | partCount (type : UInt16) (count blocks : Nat)
  /-- The data of the index, of `size` bytes, is not 24 bytes plus 8 for each of its offsets. -/
  | indexSize (size : Nat)
  /-- The index counts `count` parts per block, not 2 to 5. -/
  | componentRange (count : Nat)
  /-- The index counts `counted` parts per block, but the file holds `held` parts per block. -/
  | componentCount (counted held : Nat)
  /-- The index counts another number of blocks than the file holds. -/
  | blockCount (counted held : Nat)
  /-- The first block number is not a multiple of 8192. -/
  | startingNumber (number : Nat)
  /-- The index points the part `k` of the block `i` elsewhere than at the record of that part. -/
  | componentOffset (i k : Nat)
  /-- A TotalDifficulty or AccumulatorRoot record does not hold 32 bytes. -/
  | wrongSize (type : UInt16) (size : Nat)
  /-- A compressed record of the block `i` is not a valid Snappy framed stream. -/
  | frame (i : Nat) (e : Networking.Snappy.FrameError)
  /-- A record of the block `i` is not one RLP item, or lacks a field. -/
  | rlp (i : Nat) (e : Rlp.RlpError)
  /-- The proof of the block `i` names the type `type`, which is not 0 to 4. -/
  | proofType (i type : Nat)
  /-- The header of the block `i` has the number `actual`, not `expected`, the one of the index. -/
  | blockNumber (i expected actual : Nat)
  /-- The header of the block `i` names the parent `actual`, not `expected`, the block before. -/
  | parentHash (i : Nat) (expected actual : Hash32)
  /-- The total difficulty `actual` of the block `i` is not `expected`.

  It is the one before plus the difficulty of the block, or for the genesis block its difficulty.
  -/
  | totalDifficulty (i expected actual : Nat)
  /-- The file holds total difficulties, but no history before the Merge. -/
  | totalDifficultyAfterMerge
  /-- The file holds an accumulator, but no total difficulties. -/
  | accumulatorWithoutTotalDifficulty
  /-- The SSZ root of the header records fails. -/
  | ssz (e : Ssz.Err)
  /-- The accumulator `actual` of the file is not `expected`, the root of its header records. -/
  | accumulator (expected actual : Bytes32)
  /-- The block `i` has a nonzero difficulty, after a block of zero difficulty. -/
  | difficultyAfterMerge (i : Nat)
  /-- The file holds history before the Merge, but no total difficulty. -/
  | totalDifficultyMissing
  deriving ErrorRepr

/-- The stable code of an error, one per constructor.

A new constructor takes a new code, so that each code keeps its meaning. -/
def EreError.code : EreError → UInt32
  | .e2store _ => 1
  | .noIndex => 2
  | .misplacedRecord _ => 3
  | .noBlocks => 4
  | .tooManyBlocks _ => 5
  | .partCount .. => 6
  | .indexSize _ => 7
  | .componentRange _ => 8
  | .componentCount .. => 9
  | .blockCount .. => 10
  | .startingNumber _ => 11
  | .componentOffset .. => 12
  | .wrongSize .. => 13
  | .frame .. => 14
  | .rlp .. => 15
  | .proofType .. => 16
  | .blockNumber .. => 17
  | .parentHash .. => 18
  | .totalDifficulty .. => 19
  | .totalDifficultyAfterMerge => 20
  | .accumulatorWithoutTotalDifficulty => 21
  | .ssz _ => 22
  | .accumulator .. => 23
  | .difficultyAfterMerge _ => 24
  | .totalDifficultyMissing => 25

/-! ### The index -/

/-- What a DynamicBlockIndex record holds. -/
structure DynamicIndex where
  /-- The number of the first block. -/
  startingNumber : Nat
  /-- The number of parts of each block that the index finds. -/
  componentCount : Nat
  /-- For each block, the offset of each of its parts from the start of the index record. -/
  offsets : List (List Int)
  deriving Repr, DecidableEq

/-- The index that the data of a DynamicBlockIndex record holds. -/
def readDynamicIndex (data : ByteArray) : Except EreError DynamicIndex :=
  -- `block-index := starting-number | indexes | indexes | indexes ... | component-count | count`.
  --
  -- Each value is 8 bytes: the numbers are `uint64` and the indexes `int64`, all little-endian.
  if short : data.size < 24 then
    .error (.indexSize data.size)
  else
    let count := Ssz.readUint data (data.size - 8) 8 (by omega)
    let components := Ssz.readUint data (data.size - 16) 8 (by omega)
    -- `component-count` should be in the range of 2-5.
    --
    -- EthLib rejects any other count, which no file can match, before it reads the indexes.
    if components < 2 ∨ 5 < components then
      .error (.componentRange components)
    -- The data is the first number, `count` groups of `component-count` indexes, and two numbers.
    else if size : data.size = 24 + 8 * (components * count) then
      -- Index `k` of block `i`, both counted from 0, is at `8 + 8 (components i + k)` of the data.
      .ok {
        startingNumber := Ssz.readUint data 0 8 (by omega)
        componentCount := components
        offsets := List.ofFn fun i : Fin count =>
          List.ofFn fun k : Fin components =>
            E2store.readInt64 data (8 + 8 * (components * i.val + k.val)) (by
              -- The end of row `i` is at most the end of the table.
              have row := Nat.mul_le_mul_left components i.isLt
              rw [Nat.mul_succ] at row
              omega) }
    else
      .error (.indexSize data.size)

/-! ### The blocks -/

/-- The records at the front of the list that have the type `type`, and the records after them. -/
def takeRun (type : UInt16) (records : List Record) : List Record × List Record :=
  (records.takeWhile (·.type == type), records.dropWhile (·.type == type))

/-- The records of a part of each block, one per block, or none for each block. -/
def partOf (run : List Record) (count : Nat) : List (Option Record) :=
  if run.isEmpty then List.replicate count none else run.map some

/-- The records of one block: header, body, and the receipts, total difficulty and proof. -/
abbrev BlockRecords := Record × Record × Option Record × Option Record × Option Record

/-- The data of the compressed record of the block `i`. -/
def decompressPart (i : Nat) (record : Record) : Except EreError ByteArray :=
  (Networking.Snappy.decodeFrames record.data).mapError (.frame i)

/-- The one RLP item of the bytes of a record of the block `i`. -/
def ereRlpItem (i : Nat) (bytes : ByteArray) : Except EreError Rlp.Item :=
  (Rlp.decode bytes).mapError (.rlp i)

/-- The 32 bytes of a TotalDifficulty or AccumulatorRoot record. -/
def ereBytes32Of (record : Record) : Except EreError Bytes32 :=
  exactBytes 32 record.data (.wrongSize record.type)

/-- The proof that the Proof record of the block `i` holds. -/
def readProof (i : Nat) (record : Record) : Except EreError EreProof := do
  -- `snappyFramed(rlp([proof-type, ssz(...)]))`: a list of a number and a byte string.
  let item ← ereRlpItem i (← decompressPart i record)
  match ← (item.fields 2).mapError (.rlp i) with
  | [t, o] =>
    let type : Nat ← (t.field 0).mapError (.rlp i)
    let object : ByteArray ← (o.field 1).mapError (.rlp i)
    -- The proof type is one of the table, 0 to 4.
    let some proofType := ProofType.ofNat? type | throw (.proofType i type)
    return .typed proofType object
  | items => throw (.rlp i (.wrongFieldCount 2 items.length))

/-- The block `i` of a file whose first block has the number `start`, checked alone.

Each compressed record must decompress to one RLP item.

The header must carry the number of its place.

The result also gives the parent hash of the header. -/
def readEreBlock (start i : Nat) (records : BlockRecords) : Except EreError (EreBlock × Hash32) :=
  do
  let (h, b, r, t, p) := records
  -- Each compressed record holds the RLP of its part, in the framing format of Snappy.
  let header ← decompressPart i h
  let body ← decompressPart i b
  let receipts ← r.mapM (decompressPart i)
  -- Each part must be one RLP item; only the header is read further.
  let item ← ereRlpItem i header
  discard <| ereRlpItem i body
  if let some receipts := receipts then discard <| ereRlpItem i receipts
  -- EthLib's check: block `i` of the file has the number `starting-number + i`.
  let number ← (Execution.Network.headerNumber item).mapError (.rlp i)
  unless number = start + i do throw (.blockNumber i (start + i) number)
  let difficulty ← (Execution.Network.headerDifficulty item).mapError (.rlp i)
  let parent ← (Execution.Network.headerParent item).mapError (.rlp i)
  -- The total difficulty is 32 bytes, little-endian.
  let td ← t.mapM fun t => return BitVec.ofNat 256 (Base.ByteOrder.ofLE (← ereBytes32Of t))
  -- The Proof entry of block 0 MUST be ignored, on a network that starts with proof of stake.
  --
  -- The reader cannot tell such a network from the file, so it keeps that record unread.
  --
  -- The check of header proofs reads it, on a network that starts before the Merge.
  let proof ← p.mapM fun p => if start + i = 0 then pure (.genesis p.data) else readProof i p
  return (⟨header, body, receipts, td, proof, difficulty⟩, parent)

/-- The blocks of a file, from the block `i` on, after the block before them.

The block before is its hash and total difficulty, or none at the first block.

The blocks must form a chain. -/
def readEreBlocks (start : Nat) :
    Nat → Option (Hash32 × Option Nat) → List BlockRecords → Except EreError (List EreBlock)
  | _, _, [] => .ok []
  | i, before, records :: rest => do
    let (block, parent) ← readEreBlock start i records
    let td := block.totalDifficulty.map (·.toNat)
    -- The ere document asks none of the checks below, which EthLib adds for the chain.
    match before with
    -- EthLib's check after a block: the parent hash is the hash of the block before.
    | some (hash, tdBefore) =>
      unless parent = hash do throw (.parentHash i hash parent)
      -- The total difficulty is the one before plus the difficulty of this block.
      --
      -- After the Merge the difficulty is zero, so the total difficulty stays the final one.
      if let (some tb, some v) := (tdBefore, td) then
        unless v = tb + block.difficulty do throw (.totalDifficulty i (tb + block.difficulty) v)
    -- EthLib's check at the genesis block: its total difficulty is its difficulty.
    | none =>
      if let some v := td then
        if start = 0 ∧ v ≠ block.difficulty then throw (.totalDifficulty i block.difficulty v)
    -- The hash of the block, the Keccak-256 hash of the RLP of its header.
    let hash := Cryptography.Hash.Keccak.keccak256 block.header
    return block :: (← readEreBlocks start (i + 1) (some (hash, td)) rest)

/-- The root of the list of the hash and total difficulty of each block before the Merge. -/
def preMergeRoot (blocks : List EreBlock) : Except EreError Bytes32 := do
  -- Only the blocks before the Merge, those of nonzero difficulty, are in the accumulator.
  let records := (blocks.filter (·.difficulty ≠ 0)).toArray.map fun block =>
    (⟨Cryptography.Hash.Keccak.keccak256 block.header, block.totalDifficulty.getD 0⟩ :
      HeaderRecord)
  if bound : records.size ≤ MAX_ERA1_BLOCKS then
    (headerRecordsRoot records bound).mapError .ssz
  else
    throw (.tooManyBlocks records.size)

/-- That no block of nonzero difficulty comes after a block of zero difficulty.

The blocks start at the block `i`, and `merged` says whether a block before had zero difficulty.
-/
def checkMerge : Nat → Bool → List EreBlock → Except EreError Unit
  | _, _, [] => .ok ()
  | i, merged, block :: rest =>
    if merged ∧ block.difficulty ≠ 0 then .error (.difficultyAfterMerge i)
    else checkMerge (i + 1) (merged || block.difficulty == 0) rest

/-- Whether blocks from the number `start` hold history before the Merge, where the bytes tell.

The blocks have passed the check of the Merge.

A network that starts as proof of stake has no history before the Merge, as the document says.

EthLib's reading: its genesis block may carry a nonzero difficulty, so block 0 does not count. -/
def preMergeHistory (start : Nat) (blocks : List EreBlock) : Option Bool :=
  match (blocks.drop (if start = 0 then 1 else 0)).head?, blocks.head? with
  -- The blocks before the Merge come first, so the first block after block 0 decides.
  | some block, _ => some (block.difficulty != 0)
  -- Block 0 alone: of zero difficulty it starts as proof of stake, and otherwise nothing tells.
  | none, some first => if first.difficulty = 0 then some false else none
  | none, none => some false

/-- That a file holds total difficulties, `held`, exactly when it holds history before the Merge.

Where the blocks do not tell, either is accepted. -/
def checkTotalDifficulties (held : Bool) : Option Bool → Except EreError Unit
  | none => .ok ()
  | some preMerge =>
    -- `TotalDifficulty` MUST NOT be encoded for files that contain only post-merge blocks.
    if held ∧ !preMerge then .error .totalDifficultyAfterMerge
    -- `TotalDifficulty` MUST be encoded for every block of files that contain pre-merge blocks.
    else if !held ∧ preMerge then .error .totalDifficultyMissing
    else .ok ()

/-- That a part of each block has a record per block, or none. -/
def checkPart (type : UInt16) (run : List Record) (count : Nat) : Except EreError Unit :=
  unless run.length = 0 ∨ run.length = count do throw (.partCount type run.length count)

/-- The ere file that the bytes hold, or why they hold none.

The records must follow the order of the ere document.

The index must find each part of each block, and the blocks must form a chain. -/
def decodeEre (bytes : ByteArray) : Except EreError Ere := do
  let records ← (E2store.decodeFile bytes).mapError .e2store
  -- A file is the Version record, one run of records per part, other records, and the index.
  --
  -- The parts come in the order header, body, receipts, proofs, total difficulties.
  --
  -- The Version record comes first, as decoding the file checks, and the index comes last.
  let some (front, idx) := E2store.splitLast (records.drop 1) | throw .noIndex
  unless idx.type = DYNAMIC_BLOCK_INDEX do throw .noIndex
  -- An AccumulatorRoot record may come right before the index.
  let (front, acc) := match E2store.splitLast front with
    | some (rest, last) => if last.type = ACCUMULATOR then (rest, some last) else (front, none)
    | none => (front, none)
  -- The parts of the blocks, each in a run of its type, in the order of the grammar.
  let (headers, front) := takeRun COMPRESSED_HEADER front
  let (bodies, front) := takeRun COMPRESSED_BODY front
  let (receipts, front) := takeRun COMPRESSED_SLIM_RECEIPTS front
  let (proofs, front) := takeRun PROOF front
  let (tds, others) := takeRun TOTAL_DIFFICULTY front
  -- EthLib's reading: no other entry takes a type of the ere document.
  if let some other := others.find? (ERE_TYPES.contains ·.type) then
    throw (.misplacedRecord other.type)
  -- At least one block, and at most 8192, the limit of the accumulator.
  let count := headers.length
  unless 0 < count do throw .noBlocks
  unless count ≤ MAX_ERA1_BLOCKS do throw (.tooManyBlocks count)
  -- EthLib's reading: each block has one record of each part that the file holds.
  unless bodies.length = count do throw (.partCount COMPRESSED_BODY bodies.length count)
  checkPart COMPRESSED_SLIM_RECEIPTS receipts count
  checkPart PROOF proofs count
  checkPart TOTAL_DIFFICULTY tds count
  -- The parts that the file holds, by their types, in the order of the index.
  let components := componentTypes (!receipts.isEmpty) (!tds.isEmpty) (!proofs.isEmpty)
  -- The position among the records of the first record of each part, after the Version record.
  let first (type : UInt16) : Nat :=
    if type = COMPRESSED_HEADER then 1
    else if type = COMPRESSED_BODY then 1 + count
    else if type = COMPRESSED_SLIM_RECEIPTS then 1 + 2 * count
    else if type = PROOF then 1 + 2 * count + receipts.length
    else 1 + 2 * count + receipts.length + proofs.length
  let index ← readDynamicIndex idx.data
  -- `component-count` is the number of indexes stored by `indexes`.
  unless index.componentCount = components.length do
    throw (.componentCount index.componentCount components.length)
  -- `count` is the number of blocks.
  unless index.offsets.length = count do throw (.blockCount index.offsets.length count)
  -- The file's `starting-number` is `era-number * 8192`.
  unless index.startingNumber % MAX_ERA1_BLOCKS = 0 do throw (.startingNumber index.startingNumber)
  -- Every index is the offset of a part of a block, from the start of the index record.
  --
  -- The part `k` of the index is the part whose type is `k` of the parts the file holds.
  --
  -- So index `k` of block `i` points at the record `i` of the run of that type.
  let starts := (E2store.recordStarts 0 records).toArray
  let indexStart := bytes.size - 8 - idx.data.size
  let offsets := index.offsets.toArray.map List.toArray
  let types := components.toArray
  let misplaced := (List.range count).findSome? fun i =>
    ((List.range types.size).find? fun k =>
      (indexStart : Int) + (offsets.getD i #[]).getD k 0 ≠
        starts.getD (first (types.getD k 0) + i) 0).map (i, ·)
  if let some (i, k) := misplaced then throw (.componentOffset i k)
  -- The blocks, numbered from `starting-number`, each checked against the one before by EthLib.
  let parts := headers.zip (bodies.zip ((partOf receipts count).zip
    ((partOf tds count).zip (partOf proofs count))))
  let blocks ← readEreBlocks index.startingNumber 0 none parts
  -- EthLib's reading, from EIP-3675: a block after the Merge has zero difficulty.
  --
  -- So once a block has zero difficulty, every later block has zero difficulty too.
  checkMerge 0 false blocks
  -- Total difficulties in every block exactly when the file holds a block before the Merge.
  checkTotalDifficulties (!tds.isEmpty) (preMergeHistory index.startingNumber blocks)
  -- `AccumulatorRoot` is optional and only defined for epochs with pre-merge data.
  --
  -- A file holds total difficulties exactly when it holds pre-merge data, so the root needs them.
  --
  -- The header records need the total difficulties too.
  --
  -- The root covers only the blocks before the Merge, those of nonzero difficulty.
  let accumulator ← acc.mapM fun acc => do
    if tds.isEmpty then throw .accumulatorWithoutTotalDifficulty
    let accumulator ← ereBytes32Of acc
    let root ← preMergeRoot blocks
    unless root = accumulator do throw (.accumulator root accumulator)
    return accumulator
  return ⟨index.startingNumber, components, index.offsets, blocks, others, accumulator⟩

/-! ### The writer -/

/-- The data of a DynamicBlockIndex record that holds the index, 8 bytes per number.

Each offset is written as its two's complement, its value modulo `2^64`. -/
def encodeDynamicIndex (index : DynamicIndex) : ByteArray :=
  -- `block-index := starting-number | indexes | indexes ... | component-count | count`.
  ⟨(E2store.uint64Bytes index.startingNumber ++ index.offsets.flatten.flatMap E2store.int64Bytes ++
    E2store.uint64Bytes index.componentCount ++ E2store.uint64Bytes index.offsets.length).toArray⟩

/-- The Proof record of the block `i`.

The proof of block 0, which the reader keeps unread, is written back as it was read. -/
def ereProofRecord (i : Nat) : EreProof → Except EreError Record
  | .genesis data => .ok ⟨PROOF, data⟩
  -- `snappyFramed(rlp([proof-type, ssz(...)]))`.
  | .typed proofType object => do
    let bytes ← (Rlp.encode (.list [.scalar proofType.toNat, .bytes object])).mapError (.rlp i)
    return ⟨PROOF, Networking.Snappy.encodeFrames bytes⟩

/-- The Proof records of the blocks from the block `i` on, for the blocks that hold one. -/
def ereProofRecords : Nat → List EreBlock → Except EreError (List Record)
  | _, [] => .ok []
  | i, block :: rest => do
    let record ← block.proof.mapM (ereProofRecord i)
    return record.toList ++ (← ereProofRecords (i + 1) rest)

/-- The records of the parts of the blocks of an ere file, one run per part. -/
structure EreRuns where
  /-- The CompressedHeader records, one per block. -/
  headers : List Record
  /-- The CompressedBody records, one per block. -/
  bodies : List Record
  /-- The CompressedSlimReceipts records, of the blocks that hold receipts. -/
  receipts : List Record
  /-- The Proof records, of the blocks that hold a proof. -/
  proofs : List Record
  /-- The TotalDifficulty records, of the blocks that hold a total difficulty. -/
  totalDifficulties : List Record

/-- The runs of records that the writer makes of the blocks.

Each part is in Snappy framing, and each total difficulty is 32 bytes, little-endian. -/
def ereRuns (blocks : List EreBlock) : Except EreError EreRuns := do
  let frames := Networking.Snappy.encodeFrames
  return {
    headers := blocks.map fun block => ⟨COMPRESSED_HEADER, frames block.header⟩
    bodies := blocks.map fun block => ⟨COMPRESSED_BODY, frames block.body⟩
    receipts := blocks.filterMap fun block =>
      block.receipts.map fun receipts => ⟨COMPRESSED_SLIM_RECEIPTS, frames receipts⟩
    proofs := ← ereProofRecords 0 blocks
    totalDifficulties := blocks.filterMap fun block => block.totalDifficulty.map fun td =>
      ⟨TOTAL_DIFFICULTY, ⟨(ByteOrder.toLE 32 td.toNat).toArray⟩⟩ }

/-- The parts that the runs hold, by their types, in the order of the index, as the reader finds. -/
def EreRuns.components (runs : EreRuns) : List UInt16 :=
  componentTypes (!runs.receipts.isEmpty) (!runs.totalDifficulties.isEmpty) (!runs.proofs.isEmpty)

/-- The records of an ere file before its index, with these runs of the parts of its blocks. -/
def ereFrontRecords (ere : Ere) (runs : EreRuns) : List Record :=
  -- The AccumulatorRoot record, if any, comes right before the index.
  let acc := ere.accumulator.toList.map fun root => (⟨ACCUMULATOR, ⟨root.toArray⟩⟩ : Record)
  -- The runs come in the order header, body, receipts, proofs, total difficulties.
  (⟨E2store.VERSION, .empty⟩ :: runs.headers) ++ runs.bodies ++ runs.receipts ++ runs.proofs ++
    runs.totalDifficulties ++ ere.others ++ acc

/-- The offsets of the index of an ere file, for the runs of records that the writer makes.

Each offset of a block counts from the start of the index record to the record of a part.

It is meant for blocks that all hold the same parts, as the index has one column for each part. -/
def ereOffsets (ere : Ere) (runs : EreRuns) : List (List Int) :=
  let size := E2store.encodedSize
  -- The index record starts where the records before it end.
  let indexStart := size (ereFrontRecords ere runs)
  -- The position of each record of the run of a part, after the 8 bytes of the Version record.
  let run (type : UInt16) : List Nat :=
    if type = COMPRESSED_HEADER then E2store.recordStarts 8 runs.headers
    else if type = COMPRESSED_BODY then E2store.recordStarts (8 + size runs.headers) runs.bodies
    else if type = COMPRESSED_SLIM_RECEIPTS then
      E2store.recordStarts (8 + size runs.headers + size runs.bodies) runs.receipts
    else if type = PROOF then
      E2store.recordStarts (8 + size runs.headers + size runs.bodies + size runs.receipts)
        runs.proofs
    else
      E2store.recordStarts
        (8 + size runs.headers + size runs.bodies + size runs.receipts + size runs.proofs)
        runs.totalDifficulties
  -- Block `i` takes the record `i` of the run of each part, in the order of the parts.
  runs.components.foldr
    (fun type rows => List.zipWith (fun (start : Nat) row => ((start : Int) - indexStart) :: row)
      (run type) rows)
    (List.replicate ere.blocks.length [])

/-- The bytes of an ere file, with the index of the parts of its blocks.

The writer compresses each part anew, so it computes the offsets of the index from the new records.

The parts that the file holds are those that its blocks hold, so the writer reads no list of them.

It copies the accumulator, which the reader checks against the blocks before the Merge.

It returns an error for a first number of `2^64` or more, which the index cannot hold.

It also returns one for a proof object that RLP cannot hold or a record of `2^32` bytes or more. -/
def encodeEre (ere : Ere) : Except EreError ByteArray := do
  -- The index holds the first number in 8 bytes.
  unless ere.startingNumber < 2 ^ 64 do throw (.e2store (.startTooLarge ere.startingNumber))
  let runs ← ereRuns ere.blocks
  -- The index names the parts that the runs hold.
  let index := encodeDynamicIndex ⟨ere.startingNumber, runs.components.length, ereOffsets ere runs⟩
  (E2store.encode (ereFrontRecords ere runs ++ [⟨DYNAMIC_BLOCK_INDEX, index⟩])).mapError .e2store

/-! ### The name of a file -/

/-- The profile of a file: the parts of the default profile that it leaves out, by name. -/
def ereProfile (components : List UInt16) : List String :=
  -- `noproofs` omits Proof entries, and `noreceipts` omits CompressedSlimReceipts entries.
  --
  -- Profiles combine in alphabetical order, so `noproofs` comes first.
  (if components.contains PROOF then [] else ["noproofs"]) ++
    (if components.contains COMPRESSED_SLIM_RECEIPTS then [] else ["noreceipts"])

/-- The name of a file: the network, the era, the short hash of its last block, the profile. -/
def ereFileName (network : String) (ere : Ere) : String :=
  -- `era-number` is the batch of 8192 blocks: `starting-number` is `era-number * 8192`.
  let era := ere.startingNumber / MAX_ERA1_BLOCKS
  -- `short-block-hash`: the first 4 bytes of the hash of the last block, lower-case hex.
  let last := (ere.blocks.getLast?.map (·.header)).getD .empty
  let short :=
    String.ofList ((Cryptography.Hash.Keccak.keccak256 last).toList.take 4 |>.flatMap byteHexDigits)
  -- `<network-name>-<era-number>-<short-block-hash>(-<profile>)?.ere`.
  let profile := String.join ((ereProfile ere.components).map ("-" ++ ·))
  s!"{network}-{E2store.eraDigits era}-{short}{profile}.ere"

end EthLib.Execution.History
