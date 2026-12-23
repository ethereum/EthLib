module

public import EthLib.Cryptography.Hash.Blake2b

/-!
# Sequential BLAKE2b digests

The unkeyed, zero-salt sequential mode of [BLAKE2] §2.8 and RFC 7693 §3.3.

The personalization is the exact 16-byte field of the parameter block.

[BLAKE2]: https://www.blake2.net/blake2.pdf
-/

@[expose] public section

namespace EthLib.Cryptography.Hash.Blake2b

/-- Read eight bytes in little-endian order, RFC 7693 §2.4. -/
def wordLE (byte : Nat → UInt8) (offset : Nat) : UInt64 :=
  (List.range 8).foldl (fun w i =>
    w ||| (UInt64.ofNat (byte (offset + i)).toNat <<< UInt64.ofNat (8 * i))) 0

/-- Read a message byte, with the zero padding of RFC 7693 §3.3. -/
def paddedByte (msg : ByteArray) (i : Nat) : UInt8 :=
  if h : i < msg.size then msg[i] else 0

/-- Decode one 128-byte block, padded with zero bytes if necessary. -/
def blockWords (msg : ByteArray) (offset : Nat) : Vector UInt64 16 :=
  Vector.ofFn fun i => wordLE (paddedByte msg) (offset + 8 * i.val)

/-- Initial state for an unkeyed sequential digest, BLAKE2 §2.8, Table 1. -/
def initialState (outBytes : Nat) (personal : Vector UInt8 16) : Vector UInt64 8 :=
  let pbyte := fun i : Nat => if h : i < 16 then personal[i] else 0
  let h := IV.set 0 (IV[0] ^^^ UInt64.ofNat (0x01010000 + outBytes))
  let h := h.set 6 (h[6] ^^^ wordLE pbyte 0)
  h.set 7 (h[7] ^^^ wordLE pbyte 8)

/-- Apply `count` nonfinal blocks starting at `start`, in order. -/
def compressPrefixFrom (msg : ByteArray) :
    Nat → Nat → Vector UInt64 8 → Vector UInt64 8
  | _, 0, h => h
  | start, n + 1, h =>
    let t := (start + 1) * 128
    let next := compress 12 h (blockWords msg (start * 128))
      (UInt64.ofNat t) (UInt64.ofNat (t / 2^64)) false
    compressPrefixFrom msg (start + 1) n next

/-- Apply the first `count` nonfinal blocks in order. -/
def compressPrefix (msg : ByteArray) (count : Nat) (h : Vector UInt64 8) : Vector UInt64 8 :=
  compressPrefixFrom msg 0 count h

/-- State after the one final compression, RFC 7693 §3.3. -/
def finalState (outBytes : Nat) (personal : Vector UInt8 16) (msg : ByteArray) : Vector UInt64 8 :=
  let count := (msg.size - 1) / 128
  let h := compressPrefix msg count (initialState outBytes personal)
  compress 12 h (blockWords msg (count * 128))
    (UInt64.ofNat msg.size) (UInt64.ofNat (msg.size / 2^64)) true

/-- Serialize the first `n` bytes of a state, least-significant byte first. -/
def serialize (n : Nat) (hn : n ≤ 64) (h : Vector UInt64 8) : Vector UInt8 n :=
  Vector.ofFn fun i =>
    UInt8.ofNat ((h[i.val / 8]'(by omega)).toNat / 2^(8 * (i.val % 8)))

/-- BLAKE2b with a 32-byte digest and an exact 16-byte personalization. -/
def hash256 (personal : Vector UInt8 16) (msg : ByteArray) : Vector UInt8 32 :=
  serialize 32 (by decide) (finalState 32 personal msg)

/-- BLAKE2b with a 64-byte digest and an exact 16-byte personalization. -/
def hash512 (personal : Vector UInt8 16) (msg : ByteArray) : Vector UInt8 64 :=
  serialize 64 (by decide) (finalState 64 personal msg)

/-- BLAKE2b-256 with the default all-zero personalization. -/
def blake2b256 (msg : ByteArray) : Vector UInt8 32 := hash256 (Vector.replicate 16 0) msg

/-- BLAKE2b-512 with the default all-zero personalization. -/
def blake2b512 (msg : ByteArray) : Vector UInt8 64 := hash512 (Vector.replicate 16 0) msg

end EthLib.Cryptography.Hash.Blake2b
