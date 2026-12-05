module

public import EthLib.Serialization.Proofs.Ssz.Merkle.Authentication
public import EthLib.Serialization.Proofs.Ssz.Packing

/-! Complete leaves, padding, and mixing words produce complete 32-byte roots. -/

@[expose] public section

namespace EthLib.Serialization.Ssz

/-- The absent leaf is one complete zero node. -/
@[simp] theorem zeroChunk_size : zeroChunk.size = bytesPerChunk := by
  -- The absent leaf allocates one zero byte for each of the thirty-two node positions.
  simp [zeroChunk]

/-- Every empty subtree has one complete node as its root. -/
@[simp] theorem zeroRoot_size (depth : Nat) :
    (zeroRoot combine zeroChunk depth).size = bytesPerChunk := by
  -- At depth zero the root is a complete leaf, and every deeper root is a digest.
  cases depth <;> simp [zeroRoot_succ]

/-- Cached empty subtrees have the same width at every depth. -/
@[simp] theorem zeroSubtree_size (depth : Nat) : (zeroSubtree depth).size = bytesPerChunk := by
  -- The cache equivalence transfers the width of the mathematical empty subtree.
  rw [zeroSubtree_eq, zeroRoot_size]

/-- Padding adds complete zero nodes to an array of complete leaves. -/
theorem padded_size (chunks : Array Bytes) (complete : ∀ chunk ∈ chunks, chunk.size = bytesPerChunk)
    (position : Nat) : (padded zeroChunk chunks position).size = bytesPerChunk := by
  -- A position either names a supplied leaf or the fixed-width zero node.
  cases found : chunks[position]? <;> simp [padded, found]
  exact complete _ (Array.mem_of_getElem? found)

/-- A bounded subtree preserves complete-node width, including its padding. -/
theorem subtreeAt_size (chunks : Array Bytes)
    (complete : ∀ chunk ∈ chunks, chunk.size = bytesPerChunk) (depth start : Nat) :
    (subtreeAt chunks depth start).size = bytesPerChunk := by
  -- At depth zero the root is a leaf.
  -- Every deeper root is a SHA-256 digest.
  rw [subtreeAt_eq]
  split
  · exact zeroSubtree_size depth
  · cases depth with
    | zero => exact padded_size chunks complete start
    | succ depth => exact combine_size _ _

/-- Every successful bounded root over complete leaves has the SSZ node width. -/
theorem merkleizeBoundedUnchecked_size {chunks : Array Bytes} {limit : Option Nat} {root : Bytes}
    (complete : ∀ chunk ∈ chunks, chunk.size = bytesPerChunk)
    (made : merkleizeBoundedUnchecked chunks limit = .ok root) : root.size = bytesPerChunk := by
  -- A successful capacity check leaves a bounded subtree whose leaves already have valid widths.
  cases limit <;> simp only [merkleizeBoundedUnchecked_eq] at made <;> (try split at made) <;>
    cases made
  all_goals exact subtreeAt_size chunks complete _ _

/-- A progressive root is either a zero node or a digest, regardless of its leaf widths. -/
@[simp] theorem merkleizeProgressiveUnchecked_size (chunks : List Bytes) (level : Nat) :
    (merkleizeProgressiveUnchecked chunks level).size = bytesPerChunk := by
  -- An empty spine returns a complete zero node, and a nonempty spine returns a digest.
  rw [merkleizeProgressiveUnchecked_unfold]
  split <;> simp

/-- A count that fits a uint256 has its length word: the count in 32 little-endian bytes. -/
theorem lengthWord_of_lt {count : Nat} (fits : count < 2 ^ 256) :
    lengthWord count = .ok (uintBytes bytesPerChunk count) := by
  -- The range check passes, and the word is written.
  simp [lengthWord, bitsPerChunk, bytesPerChunk, Nat.not_le.mpr fits]
  rfl

/-- A length word exists exactly for a count below 2^256, and it is that count in 32 bytes. -/
theorem lengthWord_eq_ok {count : Nat} {word : Bytes} :
    lengthWord count = .ok word ↔ count < 2 ^ 256 ∧ word = uintBytes bytesPerChunk count := by
  by_cases fits : count < 2 ^ 256
  · rw [lengthWord_of_lt fits]
    simp [fits, eq_comm]
  · -- A count from 2^256 on is refused.
    have refused : lengthWord count = .error (.lengthWordRange count) := by
      simp [lengthWord, bitsPerChunk, bytesPerChunk, Nat.le_of_not_lt fits]
      rfl
    simp [refused, fits]

/-- A count is written into one full node, including its high zero bytes. -/
theorem lengthWord_size {count : Nat} {word : Bytes} (made : lengthWord count = .ok word) :
    word.size = bytesPerChunk := by
  -- Writing the count always allocates thirty-two bytes, including any leading zero digits.
  rw [(lengthWord_eq_ok.mp made).2]
  exact uintBytes_size _ _

/-- A layout of at most 256 positions has its word: the positions packed as bits in one node. -/
theorem activeFieldsWord_of_length_le {active : List Bool} (fits : active.length ≤ bitsPerChunk) :
    activeFieldsWord active = .ok (packBits active.toArray bytesPerChunk) := by
  -- The width check passes, and the bits are packed.
  simp only [bitsPerChunk, bytesPerChunk] at fits
  simp only [activeFieldsWord, bitsPerChunk, bytesPerChunk]
  rw [ite_eq_right (by omega)]
  rfl

/-- A layout word exists exactly for at most 256 positions, and it is their bits packed. -/
theorem activeFieldsWord_eq_ok {active : List Bool} {word : Bytes} :
    activeFieldsWord active = .ok word
      ↔ active.length ≤ bitsPerChunk ∧ word = packBits active.toArray bytesPerChunk := by
  by_cases fits : active.length ≤ bitsPerChunk
  · rw [activeFieldsWord_of_length_le fits]
    simp [fits, eq_comm]
  · -- A layout of more positions than a node has bits is refused.
    have refused : activeFieldsWord active = .error (.activeFieldsWordWidth active.length) := by
      simp only [bitsPerChunk, bytesPerChunk] at fits
      simp only [activeFieldsWord, bitsPerChunk, bytesPerChunk]
      rw [ite_eq_left (by omega)]
      rfl
    simp [refused, fits]

/-- Active fields occupy one full node, with unused positions clear. -/
theorem activeFieldsWord_size {active : List Bool} {word : Bytes}
    (made : activeFieldsWord active = .ok word) : word.size = bytesPerChunk := by
  -- The requested byte count fixes the packed layout word at thirty-two bytes.
  rw [(activeFieldsWord_eq_ok.mp made).2]
  simp [packBits]

/-- Each bit of the layout word records its corresponding active field, with absent positions clear. -/
theorem activeFieldsWord_bit {active : List Bool} {word : Bytes}
    (made : activeFieldsWord active = .ok word) (position : Nat)
    (inside : position < bitsPerChunk) :
    ((word[position / 8]?.getD 0 >>> UInt8.ofNat (position % 8)) &&& 1 == 1) =
      active[position]?.getD false := by
  rw [(activeFieldsWord_eq_ok.mp made).2]
  -- Whole bytes choose the node offset, and the remainder chooses the bit inside that byte.
  have byteInside : position / 8 < bytesPerChunk := by
    simp only [bitsPerChunk, bytesPerChunk] at inside ⊢; omega
  have lookup : (packBits active.toArray bytesPerChunk)[position / 8]?.getD 0
      = packByte active.toArray (position / 8) := by
    simp [packBits, byteInside]
  rw [lookup]
  have same : position / 8 * 8 + position % 8 = position := by omega
  simpa only [same, List.getElem?_toArray] using
    packByte_bit active.toArray (position / 8) (position % 8) (by omega)

/-- Mixing in a count, layout, or selector always returns a complete digest. -/
@[simp] theorem mixIn_size (root word : Bytes) : (mixIn root word).size = bytesPerChunk := by
  -- The final pairing is another SHA-256 digest, regardless of the two input words.
  exact combine_size _ _

end EthLib.Serialization.Ssz
