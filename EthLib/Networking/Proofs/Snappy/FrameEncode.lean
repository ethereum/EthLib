module

public import EthLib.Networking.Proofs.Snappy.Frame
public import EthLib.Networking.Snappy.FrameEncode

/-!
# `Networking.Proofs.Snappy.FrameEncode`

The stream that compresses decodes back to its data, against `framing_format.txt`:

<https://github.com/google/snappy/blob/946606459314e55d029c85f9a8c46f8809467f0f/framing_format.txt>
-/

@[expose] public section

namespace EthLib.Networking.Proofs.Snappy.FrameEncode

open EthLib.Base (ByteOrder.toLE)
open EthLib.Networking.Snappy
open EthLib.Networking.Proofs.Snappy.Frame

/-! ## One chunk -/

/-- A chunk of at most 65536 bytes, in its shorter form, is a header and a body that decodes to it.

Its two forms are the compressed chunk (§4.2) and the uncompressed chunk (§4.3).
-/
theorem dataChunk_spec {data : List UInt8} (h : data.length ≤ maxChunkLength) :
    ∃ (type : UInt8) (body : List UInt8), body.length < 2 ^ 24 ∧
      dataChunk data = type :: (ByteOrder.toLE 3 body.length).toList ++ body ∧
      decodeChunk type body = .ok data := by
  unfold dataChunk
  split
  · rename_i hlt
    refine ⟨compressedType,
      (ByteOrder.toLE 4 (maskedCrc ⟨data.toArray⟩).toNat).toList ++
        (compress ⟨data.toArray⟩).data.toList, ?_, ?_, decodeChunk_compressed_compress h⟩
    · simp only [compressedChunk, uncompressedChunk, List.length_append, List.length_cons,
        Vector.length_toList, maxChunkLength] at hlt h ⊢
      omega
    · simp only [compressedChunk, List.length_append, Vector.length_toList]
      simp [List.append_assoc, Nat.add_comm]
  · exact uncompressedChunk_spec h

/-- A data chunk is 8 bytes of header (§1) and checksum (§3), then the shorter of block and data. -/
theorem length_dataChunk (data : List UInt8) :
    (dataChunk data).length = 8 + min (compress ⟨data.toArray⟩).size data.length := by
  unfold dataChunk
  split <;>
  · rename_i hshorter
    simp only [compressedChunk, length_uncompressedChunk, List.length_append, List.length_cons,
      Vector.length_toList, ByteArray.size, Array.length_toList] at hshorter ⊢
    omega

/-- A chunk in its shorter form is no longer than the uncompressed chunk. -/
theorem length_dataChunk_le (data : List UInt8) :
    (dataChunk data).length ≤ (uncompressedChunk data).length := by
  unfold dataChunk
  split <;> omega

/-! ## The stream -/

/-- The stream of the encoder decodes back to the data. -/
theorem decodeFrames_encodeFrames (d : ByteArray) : decodeFrames (encodeFrames d) = .ok d := by
  simp only [decodeFrames, encodeFrames, decodeFramesList_streamIdentifier]
  -- The data length is the byte array's size.
  have hn : d.data.toList.length ≤ d.size := Nat.le_of_eq Array.length_toList
  rw [decodeChunks_encodeChunks (chunk := dataChunk) (fun _ h => dataChunk_spec h) _ hn
    (by omega)]

/-- Two streams of the encoder, one after the other, decode to their two pieces of data in turn. -/
theorem decodeFrames_encodeFrames_append (d e : ByteArray) :
    decodeFrames (encodeFrames d ++ encodeFrames e) = .ok (d ++ e) :=
  decodeFrames_append (decodeFrames_encodeFrames d) (decodeFrames_encodeFrames e)

/-! ## The size -/

/-- The chunks of the encoder are no longer than the uncompressed chunks of the same data. -/
theorem length_encodeChunks_le (data : List UInt8) (fuel : Nat) :
    (encodeChunks dataChunk data fuel).length ≤
      (encodeChunks uncompressedChunk data fuel).length := by
  induction fuel generalizing data with
  | zero => cases data <;> simp [encodeChunks]
  | succ fuel ih =>
      cases data with
      | nil => simp [encodeChunks]
      | cons b bs =>
          have hle := length_dataChunk_le ((b :: bs).take maxChunkLength)
          have := ih ((b :: bs).drop maxChunkLength)
          simp only [encodeChunks, List.length_append]
          omega

/-- The encoder's stream has at least the identifier (§4.1) and 8 bytes per chunk (§1, §3). -/
theorem le_size_encodeFrames (d : ByteArray) :
    10 + 8 * ((d.size + 65535) / 65536) ≤ (encodeFrames d).size := by
  have := le_length_encodeChunks (fun piece => by rw [length_dataChunk piece]; omega)
    (Nat.le_of_eq (Array.length_toList (xs := d.data)))
  simp only [Array.length_toList] at this
  simp only [encodeFrames, ByteArray.size, List.size_toArray, List.length_append,
    streamIdentifier, List.length_cons, List.length_nil]
  omega

/-- The stream of the encoder is no longer than the stream of uncompressed chunks. -/
theorem size_encodeFrames_le (d : ByteArray) :
    (encodeFrames d).size ≤ (encodeFramesUncompressed d).size := by
  have := length_encodeChunks_le d.data.toList d.size
  simp only [encodeFrames, encodeFramesUncompressed, ByteArray.size, List.size_toArray,
    List.length_append] at this ⊢
  omega

end EthLib.Networking.Proofs.Snappy.FrameEncode
