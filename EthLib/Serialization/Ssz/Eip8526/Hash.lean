module

public import EthLib.Base.Bytes
public import EthLib.Cryptography.Hash.Keccak.Shake
public import EthLib.Serialization.Ssz.Codec.Layout

/-!
# EIP-8526 SHAKE256/320 Merkle trees

40-byte nodes, zero subtrees, bounded and progressive trees, and 40-byte mix-in words.

Source: [EIP-8526 SHAKE256/320 draft (ethereum/EIPs#12937, 2a471bdce)][spec].

[spec]: https://github.com/etan-status/EIPs/blob/2a471bdce7a50aaf3d139969b4d2d95eb8d54fb0/EIPS/eip-8526.md
-/

@[expose] public section

namespace EthLib.Serialization.Ssz.Eip8526

/-- Merkleization hash selected for a composite SSZ declaration or basic root call. -/
inductive HashKind where
  /-- Standard 32-byte SHA-256 SSZ merkleization. -/
  | sha256
  /-- 40-byte SHAKE256/320 SSZ merkleization. -/
  | shake256_320
  deriving DecidableEq, Repr, Inhabited

/-- Width of a SHAKE256/320 tree node in bytes. -/
abbrev bytesPerChunk40 : Nat := 40

/-- Width of a SHAKE256/320 tree node in bits. -/
abbrev bitsPerChunk40 : Nat := 8 * bytesPerChunk40

/-- SHAKE256 truncated to 40 bytes (320 bits), per FIPS 202 §6.2. -/
def shake256_320 (msg : ByteArray) : ByteArray :=
  EthLib.Cryptography.Hash.Keccak.shake256 msg bytesPerChunk40

/-- The all-zero 40-byte node. -/
def zeroChunk40 : Bytes :=
  ⟨Array.replicate bytesPerChunk40 0⟩

/-- Extend a 32-byte SSZ mix-in word with 8 trailing zero bytes to 40 bytes. -/
def extendWord40 (word : Bytes) : Bytes :=
  word ++ ⟨Array.replicate 8 0⟩

/-- Check that a node is exactly 40 bytes wide. -/
def checkChunk40 (node : Bytes) : Except Err Unit :=
  if node.size == bytesPerChunk40 then .ok ()
  else .error (.scope bytesPerChunk40 node.size)

/-- Check that every node in a list is 40 bytes wide. -/
def checkChunks40 : List Bytes → Except Err Unit
  | [] => .ok ()
  | node :: rest => do
    checkChunk40 node
    checkChunks40 rest

/-- Right-pad a byte slice of at most 40 bytes with zeros to one 40-byte chunk. -/
def padToChunk40 (part : Bytes) : Except Err Bytes :=
  if part.size ≤ bytesPerChunk40 then
    .ok (part ++ ⟨Array.replicate (bytesPerChunk40 - part.size) 0⟩)
  else
    .error (.scope bytesPerChunk40 part.size)

/-- Fold two 40-byte nodes into their parent with SHAKE256/320. -/
def combine40 (left right : Bytes) : Bytes :=
  shake256_320 (left ++ right)

/-- Checked parent hash of two operands, each padded to 40 bytes and refused if wider. -/
def hashPair40 (left right : Bytes) : Except Err Bytes := do
  let lhs ← padToChunk40 left
  let rhs ← padToChunk40 right
  return combine40 lhs rhs

/-- Cached roots of the all-zero 40-byte perfect trees up to depth `maxZeroDepth`. -/
def zeroRoots40 : Array Bytes :=
  let record (left right : Bytes) : StateM (Array Bytes) Bytes :=
    modifyGet fun table => let parent := combine40 left right; (parent, table.push parent)
  ((zeroRootM record zeroChunk40 maxZeroDepth).run #[zeroChunk40]).2

/-- Root of an all-zero 40-byte subtree at any depth, using the table up to depth 64. -/
def zeroSubtree40 (depth : Nat) : Bytes :=
  match zeroRoots40[depth]? with
  | some root => root
  | none => zeroRoot combine40 zeroChunk40 depth

/-- SHAKE256/320 hasher with cached zero-subtree roots. -/
def shake256_320Hasher : Hasher Id :=
  ⟨shake256_320, zeroSubtree40⟩

/--
Root of the 40-byte perfect tree of a given depth, over nodes starting at `start`.

Subtrees wholly past `chunks.size` short-circuit to `zeroSubtree40`.
-/
def subtreeAt40 (chunks : Array Bytes) (depth start : Nat) : Bytes :=
  if h : chunks.size ≤ start then
    zeroSubtree40 depth
  else
    match depth with
    | 0 => chunks[start]'(Nat.lt_of_not_le h)
    | shallower + 1 =>
      let left := subtreeAt40 chunks shallower start
      let right := subtreeAt40 chunks shallower (start + 2 ^ shallower)
      combine40 left right

/-- Bounded 40-byte merkleization without width checks, trusting each chunk is 40 bytes. -/
def merkleizeBoundedUnchecked40 (chunks : Array Bytes) (limit : Option Nat) : Except Err Bytes := do
  let capacity ← match limit with
    | none => pure chunks.size
    | some cap =>
      if cap < chunks.size then throw (.merkleizeLimit cap chunks.size)
      else pure cap
  return subtreeAt40 chunks (depthFor capacity) 0

/-- Bounded 40-byte merkleization over checked 40-byte chunks. -/
def merkleizeBounded40 (chunks : Array Bytes) (limit : Option Nat) : Except Err Bytes := do
  checkChunks40 chunks.toList
  merkleizeBoundedUnchecked40 chunks limit

/-- Progressive 40-byte merkleization without width checks, trusting each chunk is 40 bytes. -/
def merkleizeProgressiveUnchecked40 (chunks : List Bytes) : Bytes :=
  spine combine40 zeroChunk40 <|
    (progressiveWindows chunks 0).map fun (window, windowLevel) =>
      subtreeAt40 window.toArray (depthFor (4 ^ windowLevel)) 0

/-- Progressive 40-byte merkleization over checked 40-byte chunks. -/
def merkleizeProgressive40 (chunks : List Bytes) : Except Err Bytes := do
  checkChunks40 chunks
  return merkleizeProgressiveUnchecked40 chunks

/-- A count as a 40-byte little-endian mix-in word; refuses counts at or above `2^256`. -/
def lengthWord40 (count : Nat) : Except Err Bytes :=
  extendWord40 <$> lengthWord count

/-- A compatible-union selector (`1..127`) as a 40-byte little-endian mix-in word. -/
def selectorWord40 (selector : Nat) : Except Err Bytes :=
  extendWord40 <$> selectorWord selector

/-- An ordinary-union selector (`0..127`) as a 40-byte little-endian mix-in word. -/
def unionSelectorWord40 (selector : Nat) : Except Err Bytes := do
  if maxSelector < selector then throw (.unionSelectorRange selector 0 maxSelector)
  lengthWord40 selector

/-- Active-fields bitvector (at most 256 bits) as a 40-byte mix-in word. -/
def activeFieldsWord40 (active : List Bool) : Except Err Bytes :=
  extendWord40 <$> activeFieldsWord active

/-- Mix a 40-byte word into a 40-byte root: `SHAKE256/320(root || word)`. -/
def mixIn40 (root word : Bytes) : Bytes :=
  combine40 root word

/-- Mix an element or bit count into a 40-byte root, rejecting non-40-byte roots. -/
def mixInLength40 (root : Bytes) (count : Nat) : Except Err Bytes := do
  checkChunk40 root
  return mixIn40 root (← lengthWord40 count)

/-- Mix a compatible-union selector (`1..127`) into a 40-byte root, checking root width. -/
def mixInSelector40 (root : Bytes) (selector : Nat) : Except Err Bytes := do
  checkChunk40 root
  return mixIn40 root (← selectorWord40 selector)

/-- Mix an ordinary-union selector (`0..127`) into a 40-byte root, checking root width. -/
def mixInUnionSelector40 (root : Bytes) (selector : Nat) : Except Err Bytes := do
  checkChunk40 root
  return mixIn40 root (← unionSelectorWord40 selector)

/-- Mix an active-fields bitvector into a 40-byte root, rejecting non-40-byte roots. -/
def mixInActiveFields40 (root : Bytes) (active : List Bool) : Except Err Bytes := do
  checkChunk40 root
  return mixIn40 root (← activeFieldsWord40 active)

end EthLib.Serialization.Ssz.Eip8526
