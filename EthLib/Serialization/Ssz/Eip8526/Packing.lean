module

public import EthLib.Serialization.Ssz.Codec.Layout
public import EthLib.Serialization.Ssz.Eip8526.Hash

/-!
# EIP-8526 whole-element packing and chunk geometry

Each chunk holds `floor(40 / size_of(B))` whole basic elements, right-padded with zeros to 40 bytes.

Source: [EIP-8526 SHAKE256/320 draft (ethereum/EIPs#12937, 2a471bdce)][spec].

[spec]: https://github.com/etan-status/EIPs/blob/2a471bdce7a50aaf3d139969b4d2d95eb8d54fb0/EIPS/eip-8526.md
-/

@[expose] public section

namespace EthLib.Serialization.Ssz.Eip8526

/-- Valid basic byte widths in SSZ (`1, 2, 4, 8, 16, 32`). -/
def basicByteWidth : Desc → Except Err Nat
  | .bool => .ok 1
  | .uint width =>
    if width ∈ [1, 2, 4, 8, 16, 32] then .ok width
    else .error (.uintWidth width)
  | _ => .error .badDeclaration

/-- Whole elements of a basic type that fit in one 40-byte chunk (`40 / size_of(B)`). -/
def itemsPerChunk40 (element : Desc) : Except Err Nat := do
  let width ← basicByteWidth element
  return bytesPerChunk40 / width

/-- Number of 40-byte chunks needed to hold `byteCount` bytes (`ceil(n / 40)`). -/
def chunksForBytes40 (byteCount : Nat) : Nat :=
  (byteCount + bytesPerChunk40 - 1) / bytesPerChunk40

/-- Number of 40-byte chunks needed to hold `bitCount` bits (`ceil(n / 320)`). -/
def chunksForBits40 (bitCount : Nat) : Nat :=
  (bitCount + bitsPerChunk40 - 1) / bitsPerChunk40

/-- Number of 40-byte chunks needed to hold `count` whole elements of a basic type. -/
def chunksForBasic40 (element : Desc) (count : Nat) : Except Err Nat := do
  let perChunk ← itemsPerChunk40 element
  return (count + perChunk - 1) / perChunk

/-- Split `data` into 40-byte chunks, right-padding the final chunk with zeros. -/
def packBytes40 (data : Bytes) : Array Bytes :=
  Array.ofFn (n := chunksForBytes40 data.size) fun position =>
    let start := position.val * bytesPerChunk40
    let piece := data.extract start (start + bytesPerChunk40)
    piece ++ ⟨Array.replicate (bytesPerChunk40 - piece.size) 0⟩

/-- Pack bits little-endian into 40-byte chunks (320 bits per chunk). -/
def packBits40 (bits : Array Bool) : Array Bytes :=
  if bits.isEmpty then #[]
  else packBytes40 (packBits bits ((bits.size + 7) / 8))

/-- Concatenate a list of byte arrays in order. -/
def concatParts (parts : List Bytes) : Bytes :=
  parts.foldl (fun acc part => acc ++ part) .empty

/-- Partition serialized basic elements into groups of `perChunk` and pad each group to 40 bytes. -/
def packGroups40 (perChunk : Nat) (parts : List Bytes) : Array Bytes :=
  if perChunk == 0 then #[]
  else
    let arr := parts.toArray
    let chunkCount := (arr.size + perChunk - 1) / perChunk
    Array.ofFn (n := chunkCount) fun position =>
      let start := position.val * perChunk
      let slice := (arr.extract start (start + perChunk)).toList
      let joined := concatParts slice
      joined ++ ⟨Array.replicate (bytesPerChunk40 - joined.size) 0⟩

/-- Pack a sequence of basic values into 40-byte chunks without splitting any element. -/
def packBasic40 (element : Desc) (values : List Value) : Except Err (Array Bytes) := do
  let perChunk ← itemsPerChunk40 element
  let parts ← serializeEach element values
  return packGroups40 perChunk parts

/-- Bytes one element occupies in a 40-byte tree: its byte width if basic, else 40. -/
def itemLength40 : Desc → Nat
  | .bool => 1
  | .uint width => width
  | _ => bytesPerChunk40

/-- Fixed chunk count at the top level of a 40-byte SSZ type. -/
def chunkCount40 : Desc → Except Err Nat
  | .bool => .ok 1
  | .uint _ => .ok 1
  | .compatibleUnion _ _ => .ok 1
  | .bitVector length => .ok (chunksForBits40 length)
  | .bitList limit => .ok (chunksForBits40 limit)
  | .byteVector length => .ok (chunksForBytes40 length)
  | .byteList limit => .ok (chunksForBytes40 limit)
  | .vector element length =>
    if element.isBasic then chunksForBasic40 element length
    else .ok length
  | .list element limit =>
    if element.isBasic then chunksForBasic40 element limit
    else .ok limit
  | .container _ fields => .ok fields.length
  | .progressiveBitList _ => .error .noChunkCount
  | .progressiveList _ _ => .error .noChunkCount
  | .progressiveContainer _ _ _ => .error .noChunkCount

end EthLib.Serialization.Ssz.Eip8526
