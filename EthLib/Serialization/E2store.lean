module

public import EthLib.Base.ByteOrder
public import EthLib.Base.Bytes
public import EthLib.Serialization.Ssz.Codec.Deserialize

/-!
# `Serialization.E2store`

The e2store container: a file of typed records, one after the other.

The history files of Ethereum, era1, e2hs, ere and era, are e2store files.

The [format documents][formats] build on it, and name each record type in their [type list][types].

[formats]: https://github.com/eth-clients/e2store-format-specs/tree/09453d5c20b769042492a7a19bca9d73ada3d5ad
[types]: https://github.com/eth-clients/e2store-format-specs/blob/09453d5c20b769042492a7a19bca9d73ada3d5ad/types/README.md
-/

@[expose] public section

namespace EthLib.Serialization.E2store

open EthLib.Base

/-- A record: its type, as its two bytes read in order, and its data. -/
structure Record where
  /-- The type, as its two bytes read in order: `0x6532` is the bytes `0x65 0x32`. -/
  type : UInt16
  /-- The data, which must have fewer than `2^32` bytes to be written. -/
  data : ByteArray

/-- The type of the Version record, `e2` in ASCII.

The [Version type][version] gives it: `[0x65, 0x32]`.

[version]: https://github.com/eth-clients/e2store-format-specs/blob/09453d5c20b769042492a7a19bca9d73ada3d5ad/types/0x6532.md -/
def VERSION : UInt16 := 0x6532

/-- Why bytes are not an e2store file, or records cannot be written. -/
inductive E2storeError where
  /-- The `available` bytes end before the end of the header at the position `offset`. -/
  | truncatedHeader (offset available : Nat)
  /-- The `available` bytes end inside the data of the record at the position `offset`.

  Its header announces `length` bytes of data. -/
  | truncatedData (offset length available : Nat)
  /-- A reserved byte of a header is not zero: the two reserved bytes are `first` and `second`. -/
  | reservedNotZero (first second : UInt8)
  /-- The data of a record has `length` bytes, `2^32` or more, which its length cannot write.

  Only the encoder raises it. -/
  | dataTooLong (length : Nat)
  /-- The first record is not a Version record: it has the type `type`, or there is none. -/
  | noVersion (type : Option UInt16)
  /-- The first Version record with data is at `index` among the records, counted from 0. -/
  | versionData (index : Nat)
  /-- The data of an index record, of `size` bytes, is not 16 bytes plus 8 for each entry. -/
  | indexSize (size : Nat)
  /-- The first number of an index is `start`, `2^64` or more, which its 8 bytes cannot write.

  Only the writers of era1, e2hs and ere files raise it, before they write the index. -/
  | startTooLarge (start : Nat)
  deriving Repr, DecidableEq

/-- The stable code of an error, one per constructor.

A new constructor takes a new code, so that each code keeps its meaning. -/
def E2storeError.code : E2storeError → UInt32
  | .truncatedHeader .. => 1
  | .truncatedData .. => 2
  | .reservedNotZero .. => 3
  | .dataTooLong _ => 4
  | .noVersion _ => 5
  | .versionData _ => 6
  | .indexSize _ => 7
  | .startTooLarge _ => 8

/-- The header of a record of the type `type` whose data has `length` bytes.

A length of `2^32` or more keeps only its value modulo `2^32`, so the encoder rejects it first. -/
def encodeHeader (type : UInt16) (length : Nat) : ByteArray :=
  -- The documents of the Version and SlotIndex types give the header 8 bytes.
  --
  -- They do not lay out those 8 bytes, so EthLib states the layout as its own definition.
  --
  -- EthLib's header layout: the type in 2 bytes, in the order that the type list writes them.
  --
  -- Then the length of the data in 4 bytes, little-endian, then 2 reserved zero bytes.
  ⟨((ByteOrder.toBE 2 type.toNat).toList ++ (ByteOrder.toLE 4 length).toList ++ [0, 0]).toArray⟩

/-- The bytes of the records, one after the other.

Each record goes straight onto the output, so its data is copied once. -/
def encode (records : List Record) : Except E2storeError ByteArray :=
  records.foldlM (init := .empty) fun out record =>
    -- The 4-byte length writes only a length below `2^32`.
    if record.data.size < 2 ^ 32 then
      -- Each record is its 8-byte header, then its data, right after the record before.
      .ok (out ++ encodeHeader record.type record.data.size ++ record.data)
    else
      .error (.dataTooLong record.data.size)

/-- The number of bytes that the records take: an 8-byte header and the data of each. -/
def encodedSize (records : List Record) : Nat :=
  (records.map fun record => 8 + record.data.size).sum

/-- What a header says: the type of its record and the length of its data. -/
structure Header where
  /-- The type of the record. -/
  type : UInt16
  /-- The number of bytes of data after the header. -/
  length : Nat
  deriving Repr, DecidableEq

/-- The header at the position `offset` of `bytes`.

An index of an era1 or era file points at such a position. -/
def readHeader (bytes : ByteArray) (offset : Nat) : Except E2storeError Header :=
  -- A header is 8 bytes, as the Version and SlotIndex documents say; the layout is EthLib's.
  if h : bytes.size < offset + 8 then
    .error (.truncatedHeader offset bytes.size)
  else
    -- The length check above proves that each of the 8 bytes exists.
    let byte (i : Nat) (hi : i < 8 := by decide) := bytes[offset + i]'(by omega)
    -- Bytes 6 and 7 are reserved, and zero.
    if byte 6 ≠ 0 ∨ byte 7 ≠ 0 then
      .error (.reservedNotZero (byte 6) (byte 7))
    else
      -- Bytes 0 and 1 are the type, in order, and bytes 2 to 5 the length, little-endian.
      .ok { type := UInt16.ofNat (ByteOrder.ofBE [byte 0, byte 1])
            length := ByteOrder.ofLE #v[byte 2, byte 3, byte 4, byte 5] }

/-- The records of `bytes` from the position `offset`, after the records `acc`. -/
def decodeFrom (bytes : ByteArray) (offset : Nat) (acc : Array Record) :
    Except E2storeError (List Record) :=
  if offset < bytes.size then
    -- A record starts with its header.
    match readHeader bytes offset with
    | .error e => .error e
    | .ok header =>
      -- Its data follows, of the length that the header gives, within the bytes.
      if bytes.size < offset + 8 + header.length then
        .error (.truncatedData offset header.length bytes.size)
      else
        let data := bytes.extract (offset + 8) (offset + 8 + header.length)
        -- The next record starts right after the data.
        decodeFrom bytes (offset + 8 + header.length) (acc.push { type := header.type, data })
  -- The bytes end where a record ends.
  else
    .ok acc.toList
termination_by bytes.size - offset

/-- The records of `bytes`, one after the other. -/
def decode (bytes : ByteArray) : Except E2storeError (List Record) :=
  decodeFrom bytes 0 #[]

/-- The records of an e2store file, which must start with a [Version][version] record.

Every Version record must have no data.

[version]: https://github.com/eth-clients/e2store-format-specs/blob/09453d5c20b769042492a7a19bca9d73ada3d5ad/types/0x6532.md
-/
def decodeFile (bytes : ByteArray) : Except E2storeError (List Record) := do
  let records ← decode bytes
  -- Version: the version type must be the first record in the file.
  let first := records.head?.map (·.type)
  unless first = some VERSION do throw (.noVersion first)
  -- Version: the length of its data field is always 0.
  --
  -- A later Version record applies to the records after it, as where two files are concatenated.
  unless records.all (fun record => record.type != VERSION || record.data.size == 0) do
    let index := records.findIdx fun record => record.type == VERSION && record.data.size != 0
    throw (.versionData index)
  return records

/-- The position of each record in the bytes that encode the records, from the position `pos`. -/
def recordStarts (pos : Nat) (records : List Record) : List Nat :=
  go pos records #[]
where
  /-- The loop, after the positions `starts` of the records before.

  It calls itself last, so a file of millions of records takes no stack. -/
  go (pos : Nat) : List Record → Array Nat → List Nat
    | [], starts => starts.toList
    -- The next record starts after the 8-byte header and the data of this one.
    | record :: rest, starts => go (pos + 8 + record.data.size) rest (starts.push pos)

/-- The decimal digits of a number, after zeros up to five digits.

The era and ere documents write the number of an era so in the name of a file. -/
def eraDigits (era : Nat) : String :=
  -- `era-number`: a 5-digit 0-filled decimal integer.
  --
  -- EthLib's choice, where the documents are silent: an era above 99999 keeps all its digits.
  String.ofList ((Nat.toDigits 10 era).leftpad 5 '0')

/-- The records before the last one, and the last one, if there is one.

The records are read from the back, so the work takes no stack. -/
def splitLast (records : List Record) : Option (List Record × Record) :=
  match records.reverse with
  | last :: front => some (front.reverse, last)
  | [] => none

/-! ### Index records -/

/-- An index record: the number of its first entry, then the offset of each entry of a file.

An offset counts bytes from the start of the index record, so it may be negative. -/
structure Index where
  /-- The number of the first entry, such as a block number or a slot. -/
  startingNumber : Nat
  /-- The offset of each entry from the start of the index record, in order. -/
  offsets : List Int
  deriving Repr, DecidableEq

/-- The 8 little-endian bytes at the position `pos` of `data`, as a signed integer.

The integer is in two's complement, so a top bit of 1 makes it negative. -/
def readInt64 (data : ByteArray) (pos : Nat) (room : pos + 8 ≤ data.size) : Int :=
  -- SlotIndex: each entry is a fixed-length 8-byte two's complement signed integer, little-endian.
  (BitVec.ofNat 64 (Ssz.readUint data pos 8 (Nat.le_sub_of_add_le' room))).toInt

/-- The index that the data of an index record holds.

The [SlotIndex][slotindex] document gives its layout.

[slotindex]: https://github.com/eth-clients/e2store-format-specs/blob/09453d5c20b769042492a7a19bca9d73ada3d5ad/types/0x6932.md
-/
def readIndex (data : ByteArray) : Except E2storeError Index :=
  -- SlotIndex: `data: starting-slot | index | index | index ... | count`, 8 bytes each.
  if short : data.size < 16 then
    .error (.indexSize data.size)
  else
    -- The count is the last 8 bytes, which EthLib reads unsigned and little-endian.
    let count := Ssz.readUint data (data.size - 8) 8 (by omega)
    -- SlotIndex: the record is `count * 8 + 24` bytes, so its data is `16 + 8 count` bytes.
    if wrong : data.size ≠ 16 + 8 * count then
      .error (.indexSize data.size)
    else
      -- The first number is the first 8 bytes, which EthLib reads unsigned and little-endian.
      --
      -- SlotIndex: the entry for slot `N` is at `((N - starting-slot) * 8) + 16` of the record.
      --
      -- The record starts with its 8-byte header.
      --
      -- So entry `i`, counted from 0, is at `8 + 8 i` of the data.
      .ok { startingNumber := Ssz.readUint data 0 8 (by omega)
            offsets := List.ofFn fun i : Fin count =>
              readInt64 data (8 + 8 * i.val) (by omega) }

/-- The position of the first record of each group, for groups written one after the other.

The first group starts at the position `pos`. -/
def groupStarts (pos : Nat) : List (List Record) → List Nat
  | [] => []
  -- The next group starts after the 8-byte header and the data of each record of this one.
  | group :: rest => pos :: groupStarts (pos + encodedSize group) rest

/-- The 8 little-endian bytes of a number, which keep its value modulo `2^64`. -/
def uint64Bytes (n : Nat) : List UInt8 :=
  (ByteOrder.toLE 8 n).toList

/-- The 8 little-endian bytes of an integer as its two's complement, its value modulo `2^64`. -/
def int64Bytes (x : Int) : List UInt8 :=
  uint64Bytes (x % 2 ^ 64).toNat

/-- The data of an index record: its first number, its offsets and their count, 8 bytes each. -/
def encodeIndex (index : Index) : ByteArray :=
  -- BlockIndex: `starting-number | index | index | index ... | count`, the layout of SlotIndex.
  ⟨(uint64Bytes index.startingNumber ++ index.offsets.flatMap int64Bytes ++
    uint64Bytes index.offsets.length).toArray⟩

end EthLib.Serialization.E2store
