module

public import EthLib.Networking.Proofs.Snappy.Encode
public import EthLib.Networking.Snappy.Compress

/-!
# `Networking.Proofs.Snappy.Compress`

The block that the compressor writes decompresses to its input.

Source: [`format_description.txt`][format] of `google/snappy`.

[format]: https://github.com/google/snappy/blob/946606459314e55d029c85f9a8c46f8809467f0f/format_description.txt
-/

@[expose] public section

namespace EthLib.Networking.Proofs.Snappy.Compress

open EthLib.Networking.Snappy
open EthLib.Networking.Proofs.Snappy.Block
open EthLib.Networking.Proofs.Snappy.Encode

/-! ## The match length

The compressor reads the input to count the bytes a proposal matches.
-/

/-- A count of agreeing bytes only grows, and stops within the input. -/
theorem le_matchLength (src : ByteArray) (c j : Nat) (hc : c < j) (m : Nat)
    (hm : j + m ≤ src.size) :
    m ≤ matchLength src c j hc m ∧ j + matchLength src c j hc m ≤ src.size := by
  fun_induction matchLength src c j hc m with
  | case1 m h heq ih => have := ih (by omega); omega
  | case2 m h hne => omega
  | case3 m h => omega

/-- A match that starts at or before the end of the input ends within the input. -/
theorem matchLength_le (src : ByteArray) (c j : Nat) (hc : c < j) (hj : j ≤ src.size) :
    j + matchLength src c j hc ≤ src.size :=
  (le_matchLength src c j hc 0 (by omega)).2

/-- Each byte that a count from `m` adds equals the byte that many places before it. -/
theorem matchLength_get_of_le (src : ByteArray) (c j : Nat) (hc : c < j) (m : Nat) :
    ∀ (k : Nat), m ≤ k → k < matchLength src c j hc m →
      ∀ (h1 : c + k < src.size) (h2 : j + k < src.size), src[c + k] = src[j + k] := by
  fun_induction matchLength src c j hc m with
  | case1 m h heq ih =>
      intro k hmk hk h1 h2
      by_cases hkm : k = m
      · subst hkm
        exact heq
      · exact ih k (by omega) hk h1 h2
  | case2 m h hne => intro k hmk hk; omega
  | case3 m h => intro k hmk hk; omega

/-- Every byte in a match equals the byte `j - c` places before it.

So a proposal that counts matches the input on every byte the copy writes (§2.2). -/
theorem matchLength_get (src : ByteArray) (c j : Nat) (hc : c < j) :
    ∀ (m : Nat), m < matchLength src c j hc → ∀ (h1 : c + m < src.size) (h2 : j + m < src.size),
      src[c + m] = src[j + m] :=
  fun m => matchLength_get_of_le src c j hc 0 m (Nat.zero_le m)

/-! ## The scan -/

/-- Bytes in front of the output stay in front when a literal is appended. -/
theorem emitLiteral_append (pre out src : ByteArray) (lo hi : Nat) :
    emitLiteral (pre ++ out) src lo hi = pre ++ emitLiteral out src lo hi := by
  unfold emitLiteral
  split
  · have key : ∀ b : ByteArray, src.copySlice lo (pre ++ b) (pre ++ b).size (hi - lo) false =
        pre ++ src.copySlice lo b b.size (hi - lo) false := by
      intro b
      have hx (a : ByteArray) (k : Nat) : a.extract (a.size + k) a.size = ByteArray.empty :=
        ByteArray.extract_eq_empty_iff.mpr (by omega)
      simp only [ByteArray.copySlice_eq_append, ByteArray.extract_zero_size, ByteArray.size_data,
        hx, ByteArray.append_empty, ByteArray.append_assoc]
    simp only [ByteArray.append_assoc, key]
  · rfl

/-- Bytes in front of the output stay in front when copies are appended. -/
theorem emitCopies_append (offset : Nat) (pre out : ByteArray) (len : Nat) :
    emitCopies offset (pre ++ out) len = pre ++ emitCopies offset out len := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [toList_emitCopies, ByteArray.data_append, Array.toList_append, ByteArray.data_append,
    Array.toList_append, toList_emitCopies offset out, List.append_assoc]

/-- The scan writes the same elements after any bytes it starts from. -/
theorem compressLoop_append (src : ByteArray) (table : Array Nat) (i lit : Nat)
    (pre out : ByteArray) :
    compressLoop src table i lit (pre ++ out) = pre ++ compressLoop src table i lit out := by
  fun_induction compressLoop src table i lit out with
  | case1 tb i lit out hi s c tb' hc len hl ih =>
      rw [compressLoop, dite_eq_left hi, dite_eq_left hc, dite_eq_left hl, emitLiteral_append,
        emitCopies_append, ih]
  | case2 tb i lit out hi s c tb' hc len hl ih =>
      rw [compressLoop, dite_eq_left hi, dite_eq_left hc, dite_eq_right hl, ih]
  | case3 tb i lit out hi s c tb' hc ih =>
      rw [compressLoop, dite_eq_left hi, dite_eq_right hc, ih]
  | case4 tb i lit out hi =>
      rw [compressLoop, dite_eq_right hi, emitLiteral_append]

/-- The scan writes bytes that take an empty output to the whole input.

The invariant: the bytes written so far take the empty output to the input before `lit`.

A literal holds at most 2^32 bytes, so the input must have at most 2^32 bytes.
-/
theorem compressLoop_reads (src : ByteArray) (hmax : src.size ≤ 2 ^ 32)
    -- The compressor checks each proposal against the input.
    --
    -- So the table of positions never enters the proofs, and the theorem holds for every table.
    (table : Array Nat) (i lit : Nat) (out : ByteArray) (hli : lit ≤ i) (his : i ≤ src.size)
    (hout : Reads src.size out.data.toList [] (src.data.toList.take lit)) :
    Reads src.size (compressLoop src table i lit out).data.toList [] src.data.toList := by
  have hlen : src.data.toList.length = src.size := Array.length_toList
  have hmin : minCopyLength = 4 := rfl
  fun_induction compressLoop src table i lit out with
  | case1 tb i lit out hi s c tb' hc len hl ih =>
      have hle := matchLength_le src c i hc.1 (by omega)
      have hmatch := matchLength_get src c i hc.1
      have hwin : i - c < copyTwoOffsetBound := hc.2
      have hr₁ := emitLiteral_reads (declared := src.size) (src := src) (lo := lit) (hi := i)
        hli (by omega) (by omega) (by omega)
      have hr₂ := emitCopies_reads (declared := src.size) (L := src.data.toList)
        (offset := i - c) (by omega) hwin (matchLength src c i hc.1) (p := i)
        (by omega) (by omega) (by omega) (fun j hj hjn h1 h2 => by
          have hA := hmatch (j - i) (by omega) (by omega) (by omega)
          have e₁ : c + (j - i) = j - (i - c) := by omega
          have e₂ : i + (j - i) = j := by omega
          simp only [e₁, e₂] at hA
          simpa [ByteArray.getElem_eq_getElem_data] using hA.symm)
      refine ih (Nat.le_refl _) (by omega) ?_
      rw [toList_emitCopies, toList_emitLiteral _ (by omega : i ≤ src.size)]
      exact (hout.trans hr₁).trans hr₂
  | case2 tb i lit out hi s c tb' hc len hl ih => exact ih (by omega) (by omega) hout
  | case3 tb i lit out hi s c tb' hc ih => exact ih (by omega) (by omega) hout
  | case4 tb i lit out hi =>
      have hr := emitLiteral_reads (declared := src.size) (hi := src.size)
        (lo := lit) (src := src) (by omega) (Nat.le_refl _) (by omega) (Nat.le_refl _)
      rw [toList_emitLiteral out (Nat.le_refl _)]
      have := hout.trans hr
      rwa [List.take_of_length_le (l := src.data.toList) (by omega)] at this

/-! ## The round trip -/

/-- A block is the preamble, then the elements that the scan writes from an empty output. -/
theorem compress_eq (src : ByteArray) :
    compress src =
      ⟨(EthLib.Networking.Encoding.Varint.encodeAux src.size preambleMaxLength).toArray⟩ ++
        compressLoop src (Array.replicate (2 ^ tableBits) 0) 0 0 ByteArray.empty := by
  rw [compress, ← compressLoop_append, ByteArray.append_empty]

/-- The block of an input of at most 2^32 - 1 bytes decompresses back to the input.

One input has many blocks, so the round trip goes one way only. -/
theorem decompress_compress {src : ByteArray} (h : src.size ≤ maxUncompressedLength) :
    decompress (compress src) = .ok src := by
  have hmax : src.size ≤ 2 ^ 32 := by simp only [maxUncompressedLength] at h; omega
  have hreads := compressLoop_reads src hmax (Array.replicate (2 ^ tableBits) 0) 0 0
    ByteArray.empty (Nat.le_refl _) (Nat.zero_le _) (by simpa using Reads.nil src.size [])
  rw [decompress, Base.toList_eq_data_toList, compress_eq, ByteArray.data_append,
    Array.toList_append, List.toList_toArray, decompressToArray,
    readPreamble_encode _ (by simpa using h)]
  generalize compressLoop src (Array.replicate (2 ^ tableBits) 0) 0 0 ByteArray.empty = body
    at hreads ⊢
  have hbody := hreads []
  have hbs : src.data.toList.toByteArray = src := ByteArray.ext (by simp)
  rw [List.append_nil, show ([] : List UInt8).toByteArray = ByteArray.empty from rfl] at hbody
  simp only [List.length_nil, decompressElements, hbs] at hbody
  simp only [hbody]
  simp

/-- The block of an input of at most 2^32 - 1 bytes, read as a list, decompresses to the input. -/
theorem decompressList_compress {src : ByteArray} (h : src.size ≤ maxUncompressedLength) :
    decompressList (compress src).data.toList = .ok src.data.toList := by
  have hd := decompress_compress h
  rw [decompress, Base.toList_eq_data_toList] at hd
  simp [decompressList, hd, Except.map]

/-- The block of an input of at most 2^32 - 1 bytes declares the size of the input.

The elements that the scan writes follow the preamble.
-/
theorem readPreamble_compress {src : ByteArray} (h : src.size ≤ maxUncompressedLength) :
    readPreamble (compress src).data.toList = .ok (src.size,
      (compressLoop src (Array.replicate (2 ^ tableBits) 0) 0 0 ByteArray.empty).data.toList) := by
  rw [compress_eq, ByteArray.data_append, Array.toList_append, List.toList_toArray,
    readPreamble_encode _ (by simpa using h)]

/-! ## The checked compressor -/

/-- The checked compressor writes the block of an input that a preamble can declare.

It refuses every longer input, by its size. -/
theorem compressChecked_eq (src : ByteArray) :
    compressChecked src = if src.size ≤ maxUncompressedLength then .ok (compress src)
      else .error (.inputTooLarge src.size) := rfl

/-- A block that the checked compressor writes decompresses back to its input. -/
theorem decompress_of_compressChecked {src block : ByteArray}
    (h : compressChecked src = .ok block) : decompress block = .ok src := by
  rw [compressChecked_eq] at h
  split at h
  · cases h
    exact decompress_compress ‹_›
  · cases h

end EthLib.Networking.Proofs.Snappy.Compress
