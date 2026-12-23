module

public import EthLib.Cryptography.Hash.Blake2b.Digest
public import EthLib.Cryptography.Proofs.Hash.Blake2b.Compression

/-! # Whole-message BLAKE2b model -/

@[expose] public section

namespace EthLib.Cryptography.Hash.Blake2b.Spec

/-- Number of blocks, including the final block even for an empty message. -/
def blockCount (n : Nat) : Nat := max 1 ((n + 127) / 128)

/-- The input byte at `i`, or zero beyond the message. -/
def byte (msg : ByteArray) (i : Nat) : UInt8 :=
  if h : i < msg.size then msg[i] else 0

/-- Eight bytes interpreted as a little-endian 64-bit word. -/
def word (get : Nat → UInt8) (offset : Nat) : Word :=
  (List.range 8).foldl
    (fun w i => w ||| (BitVec.ofNat 64 (get (offset + i)).toNat <<< (8 * i))) 0

/-- The words of the block beginning at `offset`. -/
def block (msg : ByteArray) (offset : Nat) : Vector Word 16 :=
  Vector.ofFn fun i => word (byte msg) (offset + 8 * i.val)

/-- A byte of the sequential, unkeyed, zero-salt parameter block. -/
def parameterByte (outBytes : Nat) (personal : Vector UInt8 16) (i : Nat) : UInt8 :=
  if i = 0 then UInt8.ofNat outBytes
  else if i = 2 ∨ i = 3 then 1
  else if h : 48 ≤ i ∧ i < 64 then personal[i - 48]'(by omega)
  else 0

/-- XOR each IV word with its parameter-block word, BLAKE2 §2.8. -/
def initialState (outBytes : Nat) (personal : Vector UInt8 16) : Vector Word 8 :=
  Vector.ofFn fun i => IV[i].toBitVec ^^^ word (parameterByte outBytes personal) (8 * i.val)

/-- The first `n` bytes of a state, least-significant byte first. -/
def serialize (n : Nat) (hn : n ≤ 64) (h : Vector Word 8) : Vector UInt8 n :=
  Vector.ofFn fun i =>
    UInt8.ofNat ((h[i.val / 8]'(by omega)).toNat / 2^(8 * (i.val % 8)))

/-- The state after the first `n` nonfinal blocks. -/
def prefixState (msg : ByteArray) (initial : Vector Word 8) : Nat → Vector Word 8
  | 0 => initial
  | n + 1 =>
    let t := (n + 1) * 128
    compress 12 (prefixState msg initial n) (block msg (n * 128))
      (BitVec.ofNat 128 t) false

/-- The final state of the sequential, unkeyed construction. -/
def digestState (outBytes : Nat) (personal : Vector UInt8 16) (msg : ByteArray) : Vector Word 8 :=
  let count := blockCount msg.size - 1
  let h := prefixState msg (initialState outBytes personal) count
  compress 12 h (block msg (count * 128))
    (BitVec.ofNat 128 msg.size) true

/-- The 32-byte model digest. -/
def hash256 (personal : Vector UInt8 16) (msg : ByteArray) : Vector UInt8 32 :=
  serialize 32 (by decide) (digestState 32 personal msg)

/-- The 64-byte model digest. -/
def hash512 (personal : Vector UInt8 16) (msg : ByteArray) : Vector UInt8 64 :=
  serialize 64 (by decide) (digestState 64 personal msg)

end EthLib.Cryptography.Hash.Blake2b.Spec
