module

public import EthLib.Base.Hex
public import EthLib.Consensus.Accessors
public import EthLib.Consensus.ForkSchedule
public import EthLib.Networking.Snappy.Frame
public import EthLib.Serialization.E2store

/-!
# `Consensus.History.Era`

Era files: the beacon blocks and states of the chain, one group of records per era.

The [era document][era] defines them on top of e2store records.

The documents of the [block][block] and [state][state] types give the format of their records.

[era]: https://github.com/eth-clients/e2store-format-specs/blob/09453d5c20b769042492a7a19bca9d73ada3d5ad/formats/era.md
[block]: https://github.com/eth-clients/e2store-format-specs/blob/09453d5c20b769042492a7a19bca9d73ada3d5ad/types/0x0100.md
[state]: https://github.com/eth-clients/e2store-format-specs/blob/09453d5c20b769042492a7a19bca9d73ada3d5ad/types/0x0200.md
-/

@[expose] public section

namespace EthLib.Consensus.History

open EthLib.Base
open EthLib.Serialization
open EthLib.Serialization.E2store (Record Index)

/-- The type of a CompressedSignedBeaconBlock record.

The [e2store type list][types] assigns it.

[types]: https://github.com/eth-clients/e2store-format-specs/blob/09453d5c20b769042492a7a19bca9d73ada3d5ad/types/README.md?plain=1#L7 -/
def COMPRESSED_SIGNED_BEACON_BLOCK : UInt16 := 0x0100

/-- The type of a CompressedBeaconState record.

The [e2store type list][types] assigns it.

[types]: https://github.com/eth-clients/e2store-format-specs/blob/09453d5c20b769042492a7a19bca9d73ada3d5ad/types/README.md?plain=1#L8 -/
def COMPRESSED_BEACON_STATE : UInt16 := 0x0200

/-- The type of a SlotIndex record, `i2` in ASCII.

The [e2store type list][types] assigns it.

[types]: https://github.com/eth-clients/e2store-format-specs/blob/09453d5c20b769042492a7a19bca9d73ada3d5ad/types/README.md?plain=1#L24 -/
def SLOT_INDEX : UInt16 := 0x6932

/-- The record types of the era document.

They are the four that the [grammar of a group and its slot indices][structure] name.

EthLib reads its grammar so that no other record of a group takes one of them.

[structure]: https://github.com/eth-clients/e2store-format-specs/blob/09453d5c20b769042492a7a19bca9d73ada3d5ad/formats/era.md?plain=1#L31-L43 -/
def ERA_TYPES : List UInt16 :=
  [E2store.VERSION, COMPRESSED_SIGNED_BEACON_BLOCK, COMPRESSED_BEACON_STATE, SLOT_INDEX]

/-- A record of a file, after the position in the file at which its header starts. -/
abbrev Located := Nat × Record

/-- One block of a group, at the fork of its slot. -/
structure EraBlock (preset : Preset) where
  /-- The slot of the block. -/
  slot : Slot
  /-- The fork of the slot. -/
  fork : Fork
  /-- The block, with the signature of its proposer. -/
  block : SignedBeaconBlock preset fork
  /-- The root of the block, which the state holds for its slot. -/
  root : Root

/-- What one group of an era file holds. -/
structure EraGroup (preset : Preset) where
  /-- The position of the Version record that starts the group in the file. -/
  versionAt : Nat
  /-- The era of the group: the slot of its state, over the length of the buffer of block roots. -/
  era : Nat
  /-- The blocks of the era, by slot. -/
  blocks : List (EraBlock preset)
  /-- The fork of the slot of the state. -/
  fork : Fork
  /-- The state at the slot where the era ends. -/
  state : BeaconState preset fork
  /-- The records between the state and the indices, of types the document leaves open. -/
  others : List Record
  /-- The position of the index of the blocks in the file, and the index, except in era 0. -/
  blockIndex : Option (Nat × Index)
  /-- The position of the index of the state in the file, and the index. -/
  stateIndex : Nat × Index

/-- Why bytes are not an era file. -/
inductive EraError where
  /-- The bytes are not an e2store file, or an index does not read. -/
  | e2store (e : E2store.E2storeError)
  /-- A group has no CompressedBeaconState record after its blocks.

  The error gives the type of the record after the blocks, or none when the group ends there. -/
  | noState (found : Option UInt16)
  /-- The last record of a group is not a SlotIndex record.

  The error gives the type of the last record, or none when the state is the last record. -/
  | noStateIndex (found : Option UInt16)
  /-- A record between the state and the indices has a type of the era document. -/
  | misplacedRecord (type : UInt16)
  /-- The index of the state does not have one entry, or it does not point at the state.

  The error gives the number of entries and the position that the first one points at, if any.

  It then gives the position of the state record. -/
  | stateIndex (entries : Nat) (pointed : Option Int) (statePosition : Nat)
  /-- The record of the slot is not a valid Snappy framed stream. -/
  | frame (slot : Nat) (e : Networking.Snappy.FrameError)
  /-- The record of the slot does not decode, or a root fails. -/
  | ssz (slot : Nat) (e : Ssz.Err)
  /-- The state is not at the slot of its index, or not at a slot where an era ends. -/
  | stateSlot (slot : Nat)
  /-- The current version of the state is not that of its fork in the configuration. -/
  | forkVersion (slot : Nat)
  /-- The group of era 0 holds a block or an index of blocks.

  The error gives the number of block records and whether an index of blocks is present. -/
  | genesisBlocks (blocks : Nat) (hasBlockIndex : Bool)
  /-- A group after era 0, whose era the error gives, has no index of blocks. -/
  | noBlockIndex (era : Nat)
  /-- The index of the blocks does not cover the slots of the era.

  The error gives the first slot and the number of entries of the index.

  It then gives the first slot and the number of slots of the era. -/
  | blockIndexRange (start entries expectedStart expectedEntries : Nat)
  /-- The index points the slot elsewhere than at the next block record. -/
  | blockOffset (slot : Nat)
  /-- The block record at the position is not pointed at by the index. -/
  | unindexedBlock (position : Nat)
  /-- The block that the index points at for the slot has another slot. -/
  | blockSlot (slot : Nat)
  /-- The root of the block of the slot is not the one the state holds for it. -/
  | blockRoot (slot : Nat)
  /-- The slot has no block, but the state holds another root for it than for the slot before. -/
  | emptySlot (slot : Nat)
  /-- The state holds no block root for a slot of the era. -/
  | accessor (e : AccessorError)
  /-- The state of the era holds no root to name the file by.

  Only the name of a file raises it, never the decoder. -/
  | eraRoot (era : Nat)
  deriving Repr

/-- The stable code of an error, one per constructor.

A new constructor takes a new code, so that each code keeps its meaning. -/
def EraError.code : EraError → UInt32
  | .e2store _ => 1
  | .noState _ => 2
  | .noStateIndex _ => 3
  | .misplacedRecord _ => 4
  | .stateIndex .. => 5
  | .frame _ _ => 6
  | .ssz _ _ => 7
  | .stateSlot _ => 8
  | .forkVersion _ => 9
  | .genesisBlocks .. => 10
  | .noBlockIndex _ => 11
  | .blockIndexRange .. => 12
  | .blockOffset _ => 13
  | .unindexedBlock _ => 14
  | .blockSlot _ => 15
  | .blockRoot _ => 16
  | .emptySlot _ => 17
  | .accessor _ => 18
  | .eraRoot _ => 19

/-- The groups of the records of a file, each with the position of its Version record, but not it.

A group starts at a Version record, and runs until the next one. -/
def groupsOf (records : List Located) : List (Nat × List Located) :=
  go records #[]
where
  /-- The loop, after the groups `groups` before.

  It calls itself last, so a file of millions of Version records takes no stack. -/
  go (records : List Located) (groups : Array (Nat × List Located)) :
      List (Nat × List Located) :=
    match records with
    | [] => groups.toList
    -- `era := group+`, and `group := Version | ...`: each Version record starts a group.
    --
    -- The section Structure of the era document gives this grammar, with one group per era.
    --
    -- In it, `|` separates records that follow one another, not alternatives.
    | (versionAt, _) :: rest =>
      go (rest.dropWhile (·.2.type != E2store.VERSION))
        (groups.push (versionAt, rest.takeWhile (·.2.type != E2store.VERSION)))
  termination_by records.length
  decreasing_by exact Nat.lt_succ_of_le (List.dropWhile_suffix _).length_le

/-- The records before the indices of a group, then the index of the blocks, then that of the state.

A group without an index of blocks has none. -/
def splitIndices (records : List Located) :
    Option (List Located × Option Located × Located) :=
  -- `... | other-entries* | slot-index(block)? | slot-index(state)`, read from the back.
  match records.reverse with
  -- The last record is `slot-index(state)`; a SlotIndex record before it is `slot-index(block)`.
  | last :: before :: rest =>
    if last.2.type ≠ SLOT_INDEX then none
    else if before.2.type = SLOT_INDEX then some (rest.reverse, some before, last)
    else some ((before :: rest).reverse, none, last)
  -- A lone `slot-index(state)`.
  | [last] => if last.2.type ≠ SLOT_INDEX then none else some ([], none, last)
  | [] => none

/-- Whether an offset of an index marks a slot without a block.

The index is at the position `indexAt`, in a group whose Version record is at `versionAt`. -/
abbrev IsEmptyOffset (versionAt indexAt : Nat) (offset : Int) : Prop :=
  -- SlotIndex: an offset of 0 indicates that no data is present for the slot.
  --
  -- EthLib's reading: so does an offset that points at the Version record of the group.
  --
  -- The published era files store an empty slot that way, as minus the position of the index.
  --
  -- In a file of one group, that record is the start of the file.
  --
  -- Measured from the group, the reading holds when groups are split and combined.
  --
  -- An offset of 0 points at the index record, and the other form at a Version record.
  --
  -- So neither form can point at a block.
  offset = 0 ∨ (indexAt : Int) + offset = versionAt

/-- The slots that an index at the position `indexAt` gives a block, with where each points.

The Version record of the group of the index is at `versionAt`. -/
def indexedSlots (versionAt indexAt : Nat) (index : Index) : List (Nat × Int) :=
  -- SlotIndex: entry `i` is for the slot `starting-slot + i`.
  --
  -- Another offset than that of an empty slot counts bytes from the beginning of the index record.
  index.offsets.zipIdx.filterMap fun (offset, i) =>
    if IsEmptyOffset versionAt indexAt offset then none
    else some (index.startingNumber + i, (indexAt : Int) + offset)

/-- The block records with their slots, if the index points each slot at the next block record. -/
def matchBlocks : List (Nat × Int) → List Located → Except EraError (List (Nat × Record))
  -- Every slot with a block and every block record are matched.
  | [], [] => .ok []
  -- The blocks are in slot order and empty slots are skipped.
  --
  -- So the slot points at the start of the next block record.
  | (slot, pos) :: slots, (start, record) :: records =>
    if pos = (start : Int) then
      (matchBlocks slots records).map ((slot, record) :: ·)
    else
      .error (.blockOffset slot)
  -- A slot with a block, but no block record left.
  | (slot, _) :: _, [] => .error (.blockOffset slot)
  -- A block record that no slot points at.
  | [], (start, _) :: _ => .error (.unindexedBlock start)

/-- The fork of a slot in a configuration. -/
def forkAtSlot (preset : Preset) (config : Config) (slot : Nat) : Fork :=
  -- The fork that the fork schedule of the configuration gives at the epoch of the slot.
  config.consensusForkAtEpoch (computeEpochAtSlot preset (UInt64.ofNat slot))

/-- The block of a record that the index gives the slot, checked against the state. -/
def readBlock {fork : Fork} (preset : Preset) (config : Config) (state : BeaconState preset fork)
    (slot : Nat) (record : Record) : Except EraError (EraBlock preset) := do
  -- `block := CompressedSignedBeaconBlock`, SSZ compressed with the Snappy framing format.
  --
  -- CompressedSignedBeaconBlock: the fork, and so the format of the block, is that of its slot.
  let blockFork := forkAtSlot preset config slot
  -- CompressedSignedBeaconBlock: `data: snappyFramed(ssz(SignedBeaconBlock))`.
  let bytes ← (Networking.Snappy.decodeFrames record.data).mapError (.frame slot)
  let block ← (Ssz.SszType.deserialize (SignedBeaconBlock preset blockFork) bytes).mapError
    (.ssz slot)
  -- EthLib's check: the block is at the slot that the index gives it.
  unless block.message.slot.toNat = slot do throw (.blockSlot slot)
  -- The root of each block matches the block root that the state holds for its slot.
  let root ← (Ssz.SszType.hashTreeRoot block.message).mapError (.ssz slot)
  let expected ← (getBlockRootAtSlot state block.message.slot).mapError .accessor
  unless root = expected do throw (.blockRoot slot)
  return { slot := block.message.slot, fork := blockFork, block, root }

/-- Check each slot without a block against the state, except the first slot of the era. -/
def checkEmptySlots {fork : Fork} {preset : Preset} (state : BeaconState preset fork)
    (versionAt indexAt : Nat) (index : Index) : Except EraError Unit :=
  index.offsets.zipIdx.forM fun (offset, i) => do
    -- The document asks to verify the first slot of the era against the era before, if possible.
    --
    -- A group holds no era before, so EthLib skips that slot.
    if IsEmptyOffset versionAt indexAt offset ∧ i ≠ 0 then
      let slot := index.startingNumber + i
      -- The state holds the same block root for the empty slot as for the slot before it.
      let before ← (getBlockRootAtSlot state (UInt64.ofNat (slot - 1))).mapError .accessor
      let root ← (getBlockRootAtSlot state (UInt64.ofNat slot)).mapError .accessor
      unless before = root do throw (.emptySlot slot)

/-- The group that the records after a Version record at `versionAt` hold, or why they hold none.

The signatures of the blocks are not checked, since they need the keys of the validators. -/
def readGroup (preset : Preset) (config : Config) (versionAt : Nat) (group : List Located) :
    Except EraError (EraGroup preset) := do
  -- The grammar of a group, in order, starts with `group := Version | block* | era-state`.
  --
  -- It goes on with `other-entries* | slot-index(block)? | slot-index(state)`.
  --
  -- After the Version record, `block*`.
  let isBlock (record : Located) := record.2.type == COMPRESSED_SIGNED_BEACON_BLOCK
  let blockRecords := group.takeWhile isBlock
  -- Then `era-state := CompressedBeaconState`, SSZ compressed with the Snappy framing format.
  let stateAt :: tail := group.dropWhile isBlock | throw (.noState none)
  unless stateAt.2.type = COMPRESSED_BEACON_STATE do throw (.noState (some stateAt.2.type))
  -- Then `other-entries* | slot-index(block)? | slot-index(state)`, which ends the group.
  let some (others, blockIndexAt, stateIndexAt) := splitIndices tail
    | throw (.noStateIndex (tail.getLast?.map (·.2.type)))
  -- EthLib's reading: no other entry takes a type of the era document.
  if let some other := others.find? (ERA_TYPES.contains ·.2.type) then
    throw (.misplacedRecord other.2.type)
  -- `slot-index(state)` has `count = 1`, and points out the offset where the state entry begins.
  --
  -- Each offset counts from the beginning of the index record.
  let stateIndex ← (E2store.readIndex stateIndexAt.2.data).mapError .e2store
  unless stateIndex.offsets.map ((stateIndexAt.1 : Int) + ·) = [(stateAt.1 : Int)] do
    throw (.stateIndex stateIndex.offsets.length
      (stateIndex.offsets.head?.map ((stateIndexAt.1 : Int) + ·)) stateAt.1)
  -- The start slot field of the state slot index identifies the era of the group.
  let slot := stateIndex.startingNumber
  -- CompressedBeaconState: the fork, and so the format of the state, is that of its slot.
  let fork := forkAtSlot preset config slot
  -- CompressedBeaconState: `data: snappyFramed(ssz(BeaconState))`.
  let bytes ← (Networking.Snappy.decodeFrames stateAt.2.data).mapError (.frame slot)
  let state ← (Ssz.SszType.deserialize (BeaconState preset fork) bytes).mapError (.ssz slot)
  -- The state is in the era transition slot, a multiple of the slots per historical root.
  --
  -- EthLib's check: the state is at the slot of its index.
  let slotsPerEra := preset.SLOTS_PER_HISTORICAL_ROOT.toNat
  unless state.slot.toNat = slot ∧ slot % slotsPerEra = 0 do throw (.stateSlot slot)
  -- The state is consistent with the given runtime configuration.
  --
  -- EthLib's reading: its current version is that of its fork, and no other field is checked.
  unless state.forkVersions.currentVersion = config.forkVersion fork do throw (.forkVersion slot)
  -- The era is identified by when it ends.
  --
  -- An era spans as many slots as a state holds block roots for.
  --
  -- The era `e` ends at the slot `e` times that span, and holds the blocks of the span before it.
  let era := slot / slotsPerEra
  let others := others.map (·.2)
  let stateIndex := (stateIndexAt.1, stateIndex)
  -- Era 0 ends at genesis.
  --
  -- The genesis group contains only the genesis state, and `slot-index(block)` is omitted.
  if era = 0 then
    unless blockRecords.isEmpty ∧ blockIndexAt.isNone do
      throw (.genesisBlocks blockRecords.length blockIndexAt.isSome)
    return { versionAt
             era := 0
             blocks := []
             fork
             state
             others
             blockIndex := none
             stateIndex }
  -- Any later group has `slot-index(block)`, with one entry per slot of the era.
  --
  -- EthLib's reading: its first slot is the first slot of the era, one era before the state.
  let some blockIndexAt := blockIndexAt | throw (.noBlockIndex era)
  let blockIndex ← (E2store.readIndex blockIndexAt.2.data).mapError .e2store
  unless blockIndex.startingNumber + slotsPerEra = slot ∧ blockIndex.offsets.length = slotsPerEra do
    throw (.blockIndexRange blockIndex.startingNumber blockIndex.offsets.length (slot - slotsPerEra)
      slotsPerEra)
  -- Offsets within indices point to entries of the correct kind, here each block record in turn.
  let slots ← matchBlocks (indexedSlots versionAt blockIndexAt.1 blockIndex) blockRecords
  -- Each block decompresses, deserializes, and has the root that the state holds for its slot.
  let blocks ← slots.mapM fun (slot, record) => readBlock preset config state slot record
  -- Each empty slot but the first has the block root of the slot before it in the state.
  checkEmptySlots state versionAt blockIndexAt.1 blockIndex
  return { versionAt
           era
           blocks
           fork
           state
           others
           blockIndex := some (blockIndexAt.1, blockIndex)
           stateIndex }

/-- The groups of an era file, or why the bytes are not one.

The era document leaves the order of the groups open, so EthLib asks none. -/
def decodeEra (preset : Preset) (config : Config) (bytes : ByteArray) :
    Except EraError (List (EraGroup preset)) := do
  -- An era file is an e2store file, so it starts with a Version record.
  let records ← (E2store.decodeFile bytes).mapError .e2store
  -- Each group is a full, independent era file, since groups can freely be split and combined.
  --
  -- So each group is read and checked on its own.
  --
  -- Each record goes with its position, paired by a loop that takes no stack.
  (groupsOf (List.zipWith Prod.mk (E2store.recordStarts 0 records) records)).mapM
    fun (versionAt, group) => readGroup preset config versionAt group

/-- Check the first slot of a decoded era against the preceding era of the same chain.

The caller supplies both groups, even when they come from separate files.

[Verifying era files][verify] asks for this check when the first slot is empty, if possible.

[verify]: https://github.com/eth-clients/e2store-format-specs/blob/09453d5c20b769042492a7a19bca9d73ada3d5ad/formats/era.md#verifying-era-files -/
def checkEraBoundary {preset : Preset} (previous current : EraGroup preset) : Bool :=
  -- The later group needs a block index with an entry for its first slot.
  match current.blockIndex with
  | none => false
  | some (indexAt, index) =>
    -- The eras must be consecutive, and the earlier state at the first slot of this era.
    let start := index.startingNumber
    if previous.era + 1 ≠ current.era ∨ previous.state.slot.toNat ≠ start then false
    else
      match index.offsets[0]? with
      | none => false
      | some offset =>
        -- For a decoded group, the group reader already checked the root of a block there.
        --
        -- Slot zero has no slot before it, so it has nothing to check.
        if IsEmptyOffset current.versionAt indexAt offset ∧ start ≠ 0 then
          -- Only the earlier state still holds the root of the slot before the empty one.
          match getBlockRootAtSlot previous.state (UInt64.ofNat (start - 1)),
              getBlockRootAtSlot current.state (UInt64.ofNat start) with
          | .ok before, .ok first => before == first
          | _, _ => false
        else true

/-! ### The name of a file -/

/-- The root that names a file whose last era is `era`, from the state at the end of that era.

For a later era than 0, it is the root of the historical batch of the slots of the era. -/
def eraRoot {preset : Preset} {fork : Fork} (state : BeaconState preset fork) (era : Nat) :
    Except EraError Root := do
  -- For the genesis era, the genesis validators root of the genesis state.
  if era = 0 then return state.genesisValidatorsRoot
  -- For eras that the historical roots cover, every era before Capella among them:
  --
  -- the last historical root of the state, at index `era - 1`.
  let roots := state.historicalRoots.data
  if h : era - 1 < roots.size then return roots[era - 1]
  -- For later eras: the hash tree root of the last historical summary.
  --
  -- That summary is at `era - 1` minus the root count.
  --
  -- Its root is the value that the historical roots would have held for the era.
  --
  -- It is also the root of the historical batch of the era.
  if capella : .shapella ≤ fork then
    let summaries := (state.historicalSummaries capella).data
    if h : era - 1 - roots.size < summaries.size then
      return ← (Ssz.SszType.hashTreeRoot summaries[era - 1 - roots.size]).mapError
        (.ssz state.slot.toNat)
  -- The state holds no root for the era.
  throw (.eraRoot era)

/-- The name of a file of groups: the configuration, the first era, and a short root. -/
def eraFileName {preset : Preset} (config : Config) (first : EraGroup preset)
    (rest : List (EraGroup preset)) : Except EraError String := do
  -- Era files with multiple eras use the era number of the lowest era stored in the file.
  let lowest := rest.foldl (fun era group => min era group.era) first.era
  -- And the root of the highest era; of two groups of that era, EthLib takes the later one.
  let highest := rest.foldl (fun top group => if top.era ≤ group.era then group else top) first
  let root ← eraRoot highest.state highest.era
  -- `short-era-root`: the first 4 bytes of the root, lower-case hex-encoded (8 characters).
  let short := String.ofList ((root.toList.take 4).flatMap byteHexDigits)
  -- `<config-name>-<era-number>-<short-era-root>.era`, with the name of the configuration.
  return s!"{config.CONFIG_NAME}-{E2store.eraDigits lowest}-{short}.era"

end EthLib.Consensus.History
