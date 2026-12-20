module

public import EthLib.Networking.Encoding.Varint
public import EthLib.Networking.Snappy.Encode

/-!
# `Networking.Snappy.Compress`

Compression to the Snappy block format.

Source: [`format_description.txt`][format] of `google/snappy`.

Its opening text describes the format, and not how the compressor works.

So one input has many valid blocks.

[format]: https://github.com/google/snappy/blob/946606459314e55d029c85f9a8c46f8809467f0f/format_description.txt
-/

@[expose] public section

namespace EthLib.Networking.Snappy

/-- The number of bits of a slot index: the table of positions has 2^14 slots.

It is EthLib's choice: the format fixes no table, and any table gives a valid block.
-/
def tableBits : Nat := 14

/-- The fewest matching bytes for which the compressor writes a copy.

It is EthLib's choice: §2.2.2 of the [format][format] allows a copy of one byte.

A copy element takes two or three bytes, so a shorter copy saves nothing.

[format]: https://github.com/google/snappy/blob/946606459314e55d029c85f9a8c46f8809467f0f/format_description.txt
-/
def minCopyLength : Nat := 4

/-- The slot of the four bytes that start at `i`: the top 14 bits of a 32-bit product.

The four bytes, read little-endian, are multiplied by 0x1e35a7bd modulo 2^32.

The reference compressor also hashes with this multiplier and the upper bits of the product.

See `TableEntry` of [`snappy.cc`][snappy.cc].

[snappy.cc]: https://github.com/google/snappy/blob/946606459314e55d029c85f9a8c46f8809467f0f/snappy.cc
-/
def hashSlot (src : ByteArray) (i : Nat) (h : i + 4 ≤ src.size) : Nat :=
  -- The four bytes from `i`, read little-endian.
  let word := src[i].toNat + 256 * src[i + 1].toNat + 65536 * src[i + 2].toNat +
    16777216 * src[i + 3].toNat
  -- The top 14 bits of the product of the four bytes and 0x1e35a7bd, modulo 2^32.
  word * 0x1e35a7bd % 2 ^ 32 / 2 ^ (32 - tableBits)

/-- How many bytes from `j` agree with the bytes from `c`, for a position `c` before `j`.

The count stops at the end of the input.

The bytes from `c` may run past `j`, since a copy may overlap what it writes (§2.2).

The count `m` grows by one per agreeing byte, so a long match runs as a loop on a constant stack.
-/
def matchLength (src : ByteArray) (c j : Nat) (hc : c < j) (m : Nat := 0) : Nat :=
  if h : j + m < src.size then
    if src[c + m]'(by omega) = src[j + m] then matchLength src c j hc (m + 1) else m
  else m
termination_by src.size - (j + m)

/-- Append to `out` the elements for the bytes of `src` from `lit` on, with the scan at `i`.

The bytes from `lit` up to `i` wait for a literal or a copy.

The table holds a position for each slot, from which the scan proposes a copy.
-/
def compressLoop (src : ByteArray) (table : Array Nat) (i lit : Nat) (out : ByteArray) :
    ByteArray :=
  -- A copy may start at `i` only while four bytes remain.
  if h : i + minCopyLength ≤ src.size then
    -- The slot of the four bytes at `i` proposes the last scanned position with that hash.
    let s := hashSlot src i h
    let c := table.getD s 0
    -- The slot now holds `i`.
    let table := table.setIfInBounds s i
    -- The proposal counts if it lies before `i`, less than 65536 bytes back.
    --
    -- That bound keeps the offset within the two bytes of §2.2.2.
    if hc : c < i ∧ i - c < copyTwoOffsetBound then
      -- The match length, computed once for this step.
      --
      -- The compressor reads the input to find it, so a wrong proposal gives a short match.
      --
      -- The table is only a hint: a wrong proposal costs compression, never correctness.
      let len := matchLength src c i hc.1
      -- At least four matching bytes: the bytes since the last copy as one literal, then the copy.
      --
      -- The scan then goes on from the end of the copy.
      --
      -- A match longer than 64 bytes is written as several copies of one offset (§2.2.2).
      if hl : minCopyLength ≤ len then
        compressLoop src table (i + len) (i + len)
          (emitCopies (i - c) (emitLiteral out src lit i) len)
      -- A shorter match: the scan moves one byte on.
      else compressLoop src table (i + 1) lit out
    -- No proposal that counts: the scan moves one byte on.
    else compressLoop src table (i + 1) lit out
  -- At the end of the input, the bytes since the last copy as one literal.
  else emitLiteral out src lit src.size
termination_by src.size - i
decreasing_by all_goals (have : minCopyLength = 4 := rfl; (try simp only [s, c, len] at *); omega)

/-- A Snappy block of the input: the length as a varint, then literals and copies.

The input must have at most 2^32 - 1 bytes, the largest length that a preamble can declare (§1).

A longer input gives a block that decompression rejects.

The scan writes its elements straight after the preamble, so the body is not copied a second time.
-/
def compress (src : ByteArray) : ByteArray :=
  -- §1: the preamble, the input length as a varint, then the elements of §2.
  --
  -- The compressor scans the input once, from the front.
  --
  -- A table proposes earlier positions, and every slot of it starts at position 0.
  compressLoop src (Array.replicate (2 ^ tableBits) 0) 0 0
    ⟨(EthLib.Networking.Encoding.Varint.encodeAux src.size preambleMaxLength).toArray⟩

/-- The Snappy block of the input, or a refusal of an input longer than a preamble can declare.

The reference compressor refuses it too, in `InternalCompress` of [`snappy.cc`][snappy.cc].

[snappy.cc]: https://github.com/google/snappy/blob/946606459314e55d029c85f9a8c46f8809467f0f/snappy.cc
-/
def compressChecked (src : ByteArray) : Except SnappyError ByteArray :=
  -- §1: a preamble declares at most 2^32 - 1 bytes.
  if src.size ≤ maxUncompressedLength then .ok (compress src)
  else .error (.inputTooLarge src.size)

end EthLib.Networking.Snappy
