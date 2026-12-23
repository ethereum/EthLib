module

public import EthLib.Execution.Proofs.Blocks.SystemCall.PqEncoding

/-!
# Proofs: memory of a PQ registration

The [registration code][v] first hashes the domain, chain ID and two keys.

It reuses that memory for the [verifier's ABI encoding][a].

[v]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8483.md#add-pq-registration-request
[a]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8483.md#leanxmss-verifier-contract
-/

@[expose] public section

namespace EthLib.Execution.Blocks.PqRegistrations

open EthLib.Base (byteAtOrZero byteAtOrZero_of_size_le)
open EthLib.Execution.Evm EthLib.Execution.Evm.Logic

/-- Memory after the first two stores and the copy of the two keys. -/
def hashBuffer (message : Message .hegota) : ByteArray :=
  -- Store the shared domain at 0.
  let m := memoryWrite (memoryExtend .empty 32) 0
    (wordBytes 0x2fe199f0484c92004a7143682fc0a7d76126031eb8591245f6db46fed8589497)
  -- Store the chain ID at 32.
  let m := memoryWrite (memoryExtend m 32) 32
    (wordBytes (BitVec.ofNat 256 message.blockEnv.chainId.toNat))
  -- Copy 88 bytes to 64, rounded up to three words of memory growth.
  memoryWrite (memoryExtend m 96) 64 (bufferBytes message.calldata 0 88)

/-- Memory after the contract writes the digest, ABI header, keys and signature. -/
def callBuffer (message : Message .hegota) (sigOffset : Nat) : ByteArray :=
  -- Store the digest at 228, leaving room for the key, lengths and offsets.
  let m := memoryWrite (memoryExtend (hashBuffer message) 128) 228
    (wordBytes (keccak (popPreimage message)))
  -- Store the selector in the high four bytes of the word at 0.
  let m := memoryWrite m 0 (wordBytes (bitwiseShl 224 0xde8f50a1))
  -- Store the three offsets from byte 4.
  let m := memoryWrite m 4 (wordBytes 96)
  let m := memoryWrite m 36 (wordBytes 192)
  let m := memoryWrite m 68 (wordBytes 288)
  -- Store the key length and copy the key.
  let m := memoryWrite m 100 (wordBytes 40)
  let m := memoryWrite m 132 (bufferBytes message.calldata 48 40)
  -- Store the message length before the digest.
  let m := memoryWrite m 196 (wordBytes 40)
  -- Store the signature length and copy the signature.
  let m := memoryWrite (memoryExtend m 64) 292 (wordBytes 2264)
  memoryWrite (memoryExtend m 2240) 324 (bufferBytes message.calldata sigOffset 2264)

/-- The size after a write, expressed only in the sizes of its arguments. -/
theorem size_written (m : ByteArray) (s : Nat) (v : ByteArray) :
    (memoryWrite m s v).size =
      if v.size = 0 then m.size else min s m.size + v.size + (m.size - (s + v.size)) := by
  rw [memoryWrite_eq]
  split <;> simp

private theorem size_padding (n : Nat) : (ByteArray.mk (Array.replicate n 0)).size = n :=
  Array.size_replicate

private theorem size_selector : (ByteArray.mk #[0xde, 0x8f, 0x50, 0xa1]).size = 4 := rfl

/-- Evaluate the sizes of the fixed ranges of the registration. -/
local macro "pq_sizes" : tactic => `(tactic| simp only [size_written, size_memoryExtend,
  size_wordBytes, size_bufferBytes, ByteArray.size_empty, ByteArray.size_append, Nat.reduceAdd,
  Nat.reduceSub, Nat.min_def, Nat.reduceLeDiff, Nat.reduceEqDiff, ↓reduceIte,
  size_padding, size_selector])

/-- The two keys end at byte 152 in a five-word memory. -/
theorem size_hashBuffer (message : Message .hegota) : (hashBuffer message).size = 160 := by
  unfold hashBuffer
  pq_sizes

/-- The signature ends at byte 2588 in an 81-word memory. -/
theorem size_callBuffer (message : Message .hegota) (sigOffset : Nat) :
    (callBuffer message sigOffset).size = 2592 := by
  unfold callBuffer hashBuffer
  pq_sizes

/-- An in-bounds copy takes the actual call data, with no padding. -/
private theorem buffer_eq {bytes : ByteArray} {s n : Nat} (h : s + n ≤ bytes.size) :
    bufferBytes bytes s n = bytes.extract s (s + n) := by
  rw [← memoryReadBytes_eq_bufferBytes h, memoryReadBytes]
  split
  · simp [*]
  · rfl

/-- The read by KECCAK256 consists of the domain, chain ID and the two keys. -/
theorem read_hashBuffer {message : Message .hegota} (h : 88 ≤ message.calldata.size) :
    memoryReadBytes (hashBuffer message) 0 152 = popPreimage message := by
  -- CALLDATACOPY takes both keys at once.
  unfold popPreimage
  rw [ByteArray.append_assoc, ← ByteArray.extract_eq_extract_append_extract 48 (by decide)
    (by decide), ← buffer_eq (s := 0) (n := 88) h]
  have hh : Holds (hashBuffer message) 0
      (wordBytes 0x2fe199f0484c92004a7143682fc0a7d76126031eb8591245f6db46fed8589497 ++
      wordBytes (BitVec.ofNat 256 message.blockEnv.chainId.toNat) ++
      bufferBytes message.calldata 0 88) := by
    unfold hashBuffer
    apply Holds.append
    · refine Holds.memoryWrite_of_disjoint ?_ (by pq_sizes) (by pq_sizes; decide)
      apply Holds.memoryExtend
      apply Holds.append
      · refine Holds.memoryWrite_of_disjoint ?_ (by pq_sizes) (by pq_sizes; decide)
        apply Holds.memoryExtend
        exact holds_memoryWrite (by pq_sizes)
      · pq_sizes
        exact holds_memoryWrite (by pq_sizes)
    · pq_sizes
      exact holds_memoryWrite (by pq_sizes)
  have hr := hh.2
  simp only [ByteArray.size_append, size_wordBytes, size_bufferBytes] at hr
  exact hr

-- The zero bytes of the ABI padding can straddle a memory expansion.
private def Blank (memory : ByteArray) (s n : Nat) : Prop :=
  ∀ i, s ≤ i → i < s + n → byteAtOrZero memory i = 0

private theorem blank_of_le {memory : ByteArray} {s n : Nat} (h : memory.size ≤ s) :
    Blank memory s n :=
  fun _ hi _ => byteAtOrZero_of_size_le (Nat.le_trans h hi)

private theorem blank_extend {memory : ByteArray} {s n k : Nat} (h : Blank memory s n) :
    Blank (memoryExtend memory k) s n := by
  intro i hi hj
  rw [byteAtOrZero_memoryExtend]
  exact h i hi hj

private theorem blank_write {memory value : ByteArray} {s n t : Nat} (h : Blank memory s n)
    (hw : t + value.size ≤ memory.size) (hd : s + n ≤ t ∨ t + value.size ≤ s) :
    Blank (memoryWrite memory t value) s n := by
  intro i hi hj
  rw [byteAtOrZero_memoryWrite hw, ite_eq_right (by omega)]
  exact h i hi hj

private theorem holds_blank {memory : ByteArray} {s n : Nat} (h : Blank memory s n)
    (hw : s + n ≤ memory.size) :
    Holds memory s (ByteArray.mk (Array.replicate n 0)) := by
  have hs : (ByteArray.mk (Array.replicate n 0)).size = n := Array.size_replicate
  apply Holds.of_byteAtOrZero (by rwa [hs])
  intro i hi
  rw [hs] at hi
  rw [h _ (by omega) (by omega)]
  simp [byteAtOrZero, hs, hi, ByteArray.getElem_eq_getElem_data]

private theorem holds_selector {memory : ByteArray} (h : 32 ≤ memory.size) :
    Holds (memoryWrite memory 0 (wordBytes (bitwiseShl 224 0xde8f50a1))) 0
      (ByteArray.mk #[0xde, 0x8f, 0x50, 0xa1]) := by
  have hw := holds_memoryWrite (memory := memory) (start := 0)
    (value := wordBytes (bitwiseShl 224 0xde8f50a1)) (by simpa [size_wordBytes])
  have hr := hw.read (offset := 0) (length := 4) (by rw [size_wordBytes]; decide)
  rw [show memoryReadBytes (wordBytes (bitwiseShl 224 0xde8f50a1)) 0 4 =
    (ByteArray.mk #[0xde, 0x8f, 0x50, 0xa1]) by decide +kernel] at hr
  exact hr

-- Trace a field back to its write, or its zero bytes back to unallocated memory.
local macro "pq_field" : tactic => `(tactic| (
  try pq_sizes
  repeat' first
    | with_reducible exact holds_memoryWrite (by pq_sizes <;> decide)
    | with_reducible exact holds_selector (by pq_sizes <;> decide)
    | with_reducible refine holds_blank ?_ (by pq_sizes <;> decide)
    | with_reducible apply Holds.memoryExtend
    | with_reducible
        refine Holds.memoryWrite_of_disjoint ?_ (by pq_sizes <;> decide) (by pq_sizes <;> decide)
    | (apply blank_of_le; pq_sizes <;> decide)
    | with_reducible apply blank_extend
    | with_reducible refine blank_write ?_ (by pq_sizes <;> decide) (by pq_sizes <;> decide)))

/-- The input range after STATICCALL grows memory is the exact ABI encoding. -/
theorem read_callBuffer {message : Message .hegota} {sigOffset : Nat}
    (hlen : message.calldata.size = sigOffset + 2264) :
    memoryReadBytes (memoryExtend (callBuffer message sigOffset) 32) 0 2596 =
      verifierInput message sigOffset := by
  -- The key and signature copies end inside the registration.
  have key := buffer_eq (bytes := message.calldata) (s := 48) (n := 40) (by omega)
  have sig := buffer_eq (bytes := message.calldata) (s := sigOffset) (n := 2264) (by omega)
  suffices h : Holds (memoryExtend (callBuffer message sigOffset) 32) 0
      (verifierInput message sigOffset) by
    have hr := h.2
    rwa [size_verifierInput hlen] at hr
  -- Check each field separately, including the eight message zeros and each ABI padding.
  unfold verifierInput popMessage callBuffer hashBuffer
  rw [← key, ← sig]
  repeat' apply Holds.append
  all_goals pq_field

end EthLib.Execution.Blocks.PqRegistrations
