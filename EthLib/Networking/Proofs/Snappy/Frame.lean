module

public import EthLib.Networking.Snappy.Frame
public import EthLib.Networking.Proofs.Snappy.Compress
import EthLib.Base.Proofs.CodeInjective

/-!
# `Networking.Proofs.Snappy.Frame`

Properties of the Snappy framing format, against `framing_format.txt` of `google/snappy`:

<https://github.com/google/snappy/blob/946606459314e55d029c85f9a8c46f8809467f0f/framing_format.txt>
-/

@[expose] public section

namespace EthLib.Networking.Proofs.Snappy.Frame

open EthLib.Networking.Snappy
open EthLib.Base (ByteOrder.ofLE ByteOrder.toLE)

/-! ## One chunk -/

/-- The three length bytes of a length below 2^24, as a list, and their value. -/
theorem toLE_three {n : Nat} (h : n < 2 ^ 24) :
    ∃ a b c, (ByteOrder.toLE 3 n).toList = [a, b, c] ∧ ByteOrder.ofLE #v[a, b, c] = n := by
  have hv : ByteOrder.toLE 3 n =
      #v[(ByteOrder.toLE 3 n)[0], (ByteOrder.toLE 3 n)[1], (ByteOrder.toLE 3 n)[2]] := by
    ext i hi
    match i, hi with
    | 0, _ | 1, _ | 2, _ => rfl
  refine ⟨_, _, _, by rw [hv]; rfl, ?_⟩
  rw [← hv, EthLib.Base.ByteOrder.ofLE_toLE]
  exact Nat.mod_eq_of_lt (by simpa using h)

/-- A chunk that decodes is read whole, and the bytes after it are left. -/
theorem readChunk_chunk_ok {type : UInt8} {body out : List UInt8} (rest : List UInt8)
    (h : body.length < 2 ^ 24) (hc : decodeChunk type body = .ok out) :
    readChunk (type :: (ByteOrder.toLE 3 body.length).toList ++ body ++ rest)
      = .ok (out, rest) := by
  obtain ⟨a, b, c, habc, hv⟩ := toLE_three h
  rw [habc]
  simp [readChunk, hv, hc, Except.map, show ¬ body.length + rest.length < body.length by omega]

/-- A chunk that fails to decode makes the read fail with its error. -/
theorem readChunk_chunk_error {type : UInt8} {body : List UInt8} {e : FrameError}
    (rest : List UInt8) (h : body.length < 2 ^ 24) (hc : decodeChunk type body = .error e) :
    readChunk (type :: (ByteOrder.toLE 3 body.length).toList ++ body ++ rest) = .error e := by
  obtain ⟨a, b, c, habc, hv⟩ := toLE_three h
  rw [habc]
  simp [readChunk, hv, hc, Except.map, show ¬ body.length + rest.length < body.length by omega]

/-- A chunk that reads is a prefix of the stream, of at least its four header bytes.

That prefix alone reads to the same output, with nothing left.

The bytes after it follow that prefix. -/
theorem readChunk_ok_split {bs out rest : List UInt8} (h : readChunk bs = .ok (out, rest)) :
    ∃ chunk, bs = chunk ++ rest ∧ 4 ≤ chunk.length ∧ readChunk chunk = .ok (out, []) := by
  match bs, h with
  | type :: l0 :: l1 :: l2 :: r, h =>
      simp only [readChunk] at h
      split at h
      · simp at h
      · rename_i hl
        have hlen :
            (r.take (ByteOrder.ofLE #v[l0, l1, l2])).length = ByteOrder.ofLE #v[l0, l1, l2] :=
          List.length_take_of_le (by omega)
        cases hc : decodeChunk type (r.take (ByteOrder.ofLE #v[l0, l1, l2])) with
        | error e => simp [hc, Except.map] at h
        | ok o =>
          simp only [hc, Except.map, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨type :: l0 :: l1 :: l2 :: r.take (ByteOrder.ofLE #v[l0, l1, l2]), by simp,
            by simp,
            ?_⟩
          simp [readChunk, hlen, List.take_of_length_le, hc, Except.map]
  | [], h | [_], h | [_, _], h | [_, _, _], h => simp [readChunk] at h

/-- The loop after some output ends with that output in front of what the loop alone gives. -/
theorem decodeChunks_go (bs : List UInt8) (fuel : Nat) (out : ByteArray) :
    decodeChunks.go bs fuel out = (decodeChunks bs fuel).map (out ++ ·) := by
  induction fuel generalizing bs out with
  | zero =>
    cases bs <;> simp [decodeChunks, decodeChunks.go, Except.map, ByteArray.append_empty]
  | succ fuel ih =>
    cases bs with
    | nil => simp [decodeChunks, decodeChunks.go, Except.map, ByteArray.append_empty]
    | cons b l =>
      have hl : decodeChunks.go (b :: l) (fuel + 1) out = match readChunk (b :: l) with
          | .error e => .error e
          | .ok (chunk, rest) => decodeChunks.go rest fuel (out ++ ⟨chunk.toArray⟩) := rfl
      have hr : decodeChunks (b :: l) (fuel + 1) = match readChunk (b :: l) with
          | .error e => .error e
          | .ok (chunk, rest) => decodeChunks.go rest fuel (.empty ++ ⟨chunk.toArray⟩) := rfl
      rw [hl, hr]
      cases readChunk (b :: l) with
      | error e => rfl
      | ok r =>
        obtain ⟨chunk, rest⟩ := r
        simp only [ih]
        cases decodeChunks rest fuel <;>
          simp [Except.map, ByteArray.append_assoc, ByteArray.empty_append]

/-- The loop over an empty stream gives no bytes. -/
@[simp] theorem decodeChunks_nil (fuel : Nat) : decodeChunks [] fuel = .ok .empty := by
  cases fuel <;> rfl

/-- Out of fuel, the loop rejects a stream that is not empty. -/
@[simp] theorem decodeChunks_cons_zero (b : UInt8) (l : List UInt8) :
    decodeChunks (b :: l) 0 = .error (.headerTruncated (l.length + 1)) := rfl

/-- With fuel left, the loop over a non-empty stream reads its first chunk, then the rest. -/
theorem decodeChunks_cons_succ (b : UInt8) (l : List UInt8) (fuel : Nat) :
    decodeChunks (b :: l) (fuel + 1) = (do
      let (out, rest) ← readChunk (b :: l)
      (decodeChunks rest fuel).map (⟨out.toArray⟩ ++ ·)) := by
  have hr : decodeChunks (b :: l) (fuel + 1) = match readChunk (b :: l) with
      | .error e => .error e
      | .ok (chunk, rest) => decodeChunks.go rest fuel (.empty ++ ⟨chunk.toArray⟩) := rfl
  rw [hr]
  cases readChunk (b :: l) with
  | error e => rfl
  | ok r =>
    obtain ⟨chunk, rest⟩ := r
    simp only [decodeChunks_go, ByteArray.empty_append]
    rfl

/-- A chunk that decodes adds its output, and the loop goes on after it. -/
theorem decodeChunks_chunk_ok {type : UInt8} {body out : List UInt8} (rest : List UInt8)
    (fuel : Nat) (h : body.length < 2 ^ 24) (hc : decodeChunk type body = .ok out) :
    decodeChunks (type :: (ByteOrder.toLE 3 body.length).toList ++ body ++ rest) (fuel + 1) =
      (decodeChunks rest fuel).map (⟨out.toArray⟩ ++ ·) := by
  have := readChunk_chunk_ok rest h hc
  simp only [List.cons_append] at this ⊢
  rw [decodeChunks_cons_succ, this]
  rfl

/-- A chunk that fails to decode makes the loop fail with its error. -/
theorem decodeChunks_chunk_error {type : UInt8} {body : List UInt8} {e : FrameError}
    (rest : List UInt8) (fuel : Nat) (h : body.length < 2 ^ 24)
    (hc : decodeChunk type body = .error e) :
    decodeChunks (type :: (ByteOrder.toLE 3 body.length).toList ++ body ++ rest) (fuel + 1) =
      .error e := by
  have := readChunk_chunk_error rest h hc
  simp only [List.cons_append] at this ⊢
  rw [decodeChunks_cons_succ, this]
  rfl

/-- The four bytes of a 32-bit value, such as a checksum, read back as that value. -/
private theorem foldr_toLE_uint32 (c : UInt32) :
    Vector.foldr (fun byte acc => byte.toNat + 256 * acc) 0 (ByteOrder.toLE 4 c.toNat) = c.toNat :=
  EthLib.Base.ByteOrder.foldr_toLE_of_lt (UInt32.toNat_lt _)

/-- An uncompressed chunk of at most 65536 bytes with its own checksum decodes to its data. -/
theorem decodeChunk_uncompressed {data : List UInt8} (h : data.length ≤ maxChunkLength) :
    decodeChunk uncompressedType
        ((ByteOrder.toLE 4 (maskedCrc ⟨data.toArray⟩).toNat).toList ++ data) = .ok data := by
  simp [decodeChunk, verifyChecksum, compressedType, uncompressedType,
    EthLib.Base.ByteOrder.ofLE_toVector, foldr_toLE_uint32,
    show ¬ maxChunkLength < data.length by omega]

/-- A compressed chunk decodes to its data (§4.2).

Its block may be any block that decompresses to at most 65536 bytes.

Its checksum is the one of the decompressed data.
-/
theorem decodeChunk_compressed {block data : List UInt8}
    (hb : decompressList block = .ok data) (hd : data.length ≤ maxChunkLength) :
    decodeChunk compressedType
        ((ByteOrder.toLE 4 (maskedCrc ⟨data.toArray⟩).toNat).toList ++ block) = .ok data := by
  -- The preamble of a block that decompresses declares the length of its output.
  obtain ⟨rest, hpre⟩ := Block.decompressList_length_eq_declared hb
  simp [decodeChunk, hpre, hb, verifyChecksum, EthLib.Base.ByteOrder.ofLE_toVector,
    foldr_toLE_uint32, show ¬ maxChunkLength < data.length by omega]

/-- A compressed chunk whose block is the compressor's output decodes to its data.

So some compressed chunk of each length up to 65536 bytes decodes.
-/
theorem decodeChunk_compressed_compress {data : List UInt8}
    (h : data.length ≤ maxChunkLength) :
    decodeChunk compressedType
        ((ByteOrder.toLE 4 (maskedCrc ⟨data.toArray⟩).toNat).toList ++
          (compress ⟨data.toArray⟩).data.toList) = .ok data :=
  decodeChunk_compressed
    (Compress.decompressList_compress (src := ⟨data.toArray⟩)
      (Nat.le_trans h (by simp [maxChunkLength, maxUncompressedLength]))) h

/-! ## The round trip -/

/-- An uncompressed chunk is a chunk header followed by its checksum and data. -/
theorem uncompressedChunk_eq (data : List UInt8) :
    uncompressedChunk data =
      let body := (ByteOrder.toLE 4 (maskedCrc ⟨data.toArray⟩).toNat).toList ++ data
      uncompressedType :: (ByteOrder.toLE 3 body.length).toList ++ body := by
  simp [uncompressedChunk, Nat.add_comm]

/-- An uncompressed chunk of at most 65536 bytes is a header and a body that decodes to its data.
-/
theorem uncompressedChunk_spec {data : List UInt8} (h : data.length ≤ maxChunkLength) :
    ∃ (type : UInt8) (body : List UInt8), body.length < 2 ^ 24 ∧
      uncompressedChunk data = type :: (ByteOrder.toLE 3 body.length).toList ++ body ∧
      decodeChunk type body = .ok data := by
  refine ⟨uncompressedType, _, ?_, ?_, decodeChunk_uncompressed h⟩
  · simp only [maxChunkLength] at h
    simp only [List.length_append, Vector.length_toList]
    omega
  · rw [uncompressedChunk_eq]

/-- The chunks of the encoder decode back to the data, given enough fuel on both sides. -/
theorem decodeChunks_encodeChunks
    -- `chunk` writes the chunk of one piece.
    {chunk : List UInt8 → List UInt8}
    -- Each piece of at most 65536 bytes has a chunk of the form below.
    (hchunk : ∀ piece : List UInt8, piece.length ≤ maxChunkLength →
      -- There are a type byte and a body of fewer than 2^24 bytes.
      ∃ (type : UInt8) (body : List UInt8), body.length < 2 ^ 24 ∧
        -- The chunk is the type, the body length in 3 little-endian bytes, then the body.
        chunk piece = type :: (ByteOrder.toLE 3 body.length).toList ++ body ∧
        -- The type and the body decode to the piece.
        decodeChunk type body = .ok piece)
    -- `data` is the data to encode.
    (data : List UInt8)
    -- `n` is the fuel of the encoder, and `fuel` that of the decoder.
    {n fuel : Nat}
    -- The fuel of the encoder is at least the data length.
    (hn : data.length ≤ n)
    -- The fuel of the decoder is at least the length of the encoded chunks.
    (hfuel : (encodeChunks chunk data n).length ≤ fuel) :
    -- The encoded chunks decode to the data.
    decodeChunks (encodeChunks chunk data n) fuel = .ok ⟨data.toArray⟩ := by
  induction n generalizing data fuel with
  | zero =>
      cases data with
      | nil => cases fuel <;> rfl
      | cons _ _ => simp at hn
  | succ n ih =>
      cases data with
      | nil => cases fuel <;> rfl
      | cons b bs =>
          -- One chunk of the first 65536 bytes, then the rest.
          let piece := (b :: bs).take maxChunkLength
          let tail := encodeChunks chunk ((b :: bs).drop maxChunkLength) n
          have henc : encodeChunks chunk (b :: bs) (n + 1) = chunk piece ++ tail := rfl
          obtain ⟨type, body, hbl, hdc, hdec⟩ := hchunk piece (List.length_take_le _ _)
          rw [henc, hdc] at hfuel ⊢
          simp only [List.length_append, List.length_cons, Vector.length_toList] at hfuel
          obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
          rw [decodeChunks_chunk_ok tail fuel hbl hdec]
          rw [ih _ (by simp [maxChunkLength] at hn ⊢; omega) (show tail.length ≤ fuel by omega)]
          simp only [Except.map, Except.ok.injEq]
          apply ByteArray.ext
          simp only [ByteArray.data_append, piece, List.append_toArray, List.take_append_drop]

/-- A stream that starts with the stream identifier decodes as the chunks after it. -/
theorem decodeFramesList_streamIdentifier (rest : List UInt8) :
    decodeFramesList (streamIdentifier ++ rest) = decodeChunks rest (rest.length + 9) := by
  have hid : streamIdentifier ++ rest =
      streamIdentifierType :: (ByteOrder.toLE 3 (streamIdentifier.drop 4).length).toList ++
        streamIdentifier.drop 4 ++ rest := rfl
  have hc : decodeChunk streamIdentifierType (streamIdentifier.drop 4) = .ok [] := rfl
  have hlen : (streamIdentifier ++ rest).length = rest.length + 9 + 1 := by
    simp [streamIdentifier]
  simp only [decodeFramesList]
  rw [hlen, hid, decodeChunks_chunk_ok rest _ (by decide) hc]
  cases decodeChunks rest (rest.length + 9) <;> rfl

/-- The encoder's stream decodes back to the data. -/
theorem decodeFrames_encodeFramesUncompressed (d : ByteArray) :
    decodeFrames (encodeFramesUncompressed d) = .ok d := by
  simp only [decodeFrames, encodeFramesUncompressed, decodeFramesList_streamIdentifier]
  -- The data length is the byte array's size.
  have hn : d.data.toList.length ≤ d.size := Nat.le_of_eq Array.length_toList
  rw [decodeChunks_encodeChunks (chunk := uncompressedChunk) (fun _ h => uncompressedChunk_spec h) _
    hn (by omega)]

/-! ## Concatenated streams -/

/-- When the first chunk of a stream reads, the loop decodes that chunk, then the rest. -/
theorem decodeChunks_of_readChunk {bs out rest : List UInt8} (fuel : Nat)
    (h : readChunk bs = .ok (out, rest)) :
    decodeChunks bs (fuel + 1) = (decodeChunks rest fuel).map (⟨out.toArray⟩ ++ ·) := by
  cases bs with
  | nil => simp [readChunk] at h
  | cons b l => rw [decodeChunks_cons_succ, h]; rfl

/-- Bytes added to the end of a stream do not change how its first chunk reads.

They end up after the bytes that the chunk leaves. -/
theorem readChunk_append {bs out rest : List UInt8} (t : List UInt8)
    (h : readChunk bs = .ok (out, rest)) : readChunk (bs ++ t) = .ok (out, rest ++ t) := by
  match bs, h with
  | type :: l0 :: l1 :: l2 :: r, h =>
      simp only [readChunk] at h
      split at h
      · simp at h
      · rename_i hl
        have hl' : ¬ (r ++ t).length < ByteOrder.ofLE #v[l0, l1, l2] := by
          simp only [List.length_append]
          omega
        have htake : (r ++ t).take (ByteOrder.ofLE #v[l0, l1, l2]) =
            r.take (ByteOrder.ofLE #v[l0, l1, l2]) := List.take_append_of_le_length (by omega)
        have hdrop : (r ++ t).drop (ByteOrder.ofLE #v[l0, l1, l2]) =
            r.drop (ByteOrder.ofLE #v[l0, l1, l2]) ++ t := List.drop_append_of_le_length (by omega)
        cases hc : decodeChunk type (r.take (ByteOrder.ofLE #v[l0, l1, l2])) with
        | error e => simp [hc, Except.map] at h
        | ok o =>
          simp only [hc, Except.map, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [List.cons_append, readChunk, hl', ite_false, htake, hc, hdrop, Except.map]
  | [], h | [_], h | [_, _], h | [_, _, _], h => simp [readChunk] at h

/-- A loop that decodes with some fuel decodes the same with more. -/
theorem decodeChunks_of_le {l : List UInt8} {out : ByteArray} {f g : Nat}
    (h : decodeChunks l f = .ok out) (hfg : f ≤ g) : decodeChunks l g = .ok out := by
  induction f generalizing l out g with
  | zero =>
    match l with
    | [] => simpa using h
    | _ :: _ => simp at h
  | succ f ih =>
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    match l with
    | [] => simpa using h
    | b :: l =>
      rw [decodeChunks_cons_succ] at h ⊢
      cases hr : readChunk (b :: l) with
      | error e => simp [hr, bind, Except.bind] at h
      | ok r =>
        obtain ⟨o, rest⟩ := r
        cases hd : decodeChunks rest f with
        | error e => simp [hr, hd, Except.map, bind, Except.bind] at h
        | ok v =>
          simp only [hr, hd, Except.map, bind, Except.bind] at h
          simp only [ih (g := g) hd (by omega), Except.map, bind, Except.bind]
          exact h

/-- Two runs of chunks that decode, one after the other, decode to their two outputs in turn. -/
theorem decodeChunks_append {a b : List UInt8} {oa ob : ByteArray} {f g : Nat}
    (ha : decodeChunks a f = .ok oa) (hb : decodeChunks b g = .ok ob) :
    decodeChunks (a ++ b) (f + g) = .ok (oa ++ ob) := by
  induction f generalizing a oa with
  | zero =>
    match a with
    | [] =>
      simp only [decodeChunks_nil, Except.ok.injEq] at ha
      subst ha
      simpa using decodeChunks_of_le hb (by omega)
    | _ :: _ => simp at ha
  | succ f ih =>
    match a with
    | [] =>
      simp only [decodeChunks_nil, Except.ok.injEq] at ha
      subst ha
      simpa using decodeChunks_of_le hb (by omega)
    | x :: l =>
      rw [decodeChunks_cons_succ] at ha
      cases hr : readChunk (x :: l) with
      | error e => simp [hr, bind, Except.bind] at ha
      | ok r =>
        obtain ⟨o, rest⟩ := r
        cases hd : decodeChunks rest f with
        | error e => simp [hr, hd, Except.map, bind, Except.bind] at ha
        | ok v =>
          simp only [hr, hd, Except.map, bind, Except.bind, Except.ok.injEq] at ha
          subst ha
          rw [show f + 1 + g = (f + g) + 1 by omega, List.cons_append,
            decodeChunks_cons_succ, ← List.cons_append, readChunk_append b hr]
          simp only [ih hd, Except.map, bind, Except.bind, ByteArray.append_assoc]

/-- Two framed streams that decode, one after the other, decode to their two outputs in turn.

The stream identifier at the start of the second is a chunk that adds nothing (§4.1). -/
theorem decodeFramesList_append {a b : List UInt8} {oa ob : ByteArray}
    (ha : decodeFramesList a = .ok oa) (hb : decodeFramesList b = .ok ob) :
    decodeFramesList (a ++ b) = .ok (oa ++ ob) := by
  match a, b with
  | [], _ => simp [decodeFramesList] at ha
  | _, [] => simp [decodeFramesList] at hb
  | ta :: ra, tb :: rb =>
    simp only [decodeFramesList] at ha hb
    by_cases hta : ta = streamIdentifierType
    · by_cases htb : tb = streamIdentifierType
      · subst hta htb
        simp only [beq_self_eq_true, ite_true] at ha hb
        simp only [List.cons_append, decodeFramesList, beq_self_eq_true, ite_true]
        rw [show (streamIdentifierType :: (ra ++ streamIdentifierType :: rb)).length =
          (streamIdentifierType :: ra).length + (streamIdentifierType :: rb).length by
            simp only [List.length_cons, List.length_append]; omega]
        exact decodeChunks_append ha hb
      · simp [htb] at hb
    · simp [hta] at ha

/-- Two framed streams that decode, one after the other, decode to their two outputs in turn. -/
theorem decodeFrames_append {a b oa ob : ByteArray} (ha : decodeFrames a = .ok oa)
    (hb : decodeFrames b = .ok ob) : decodeFrames (a ++ b) = .ok (oa ++ ob) := by
  simp only [decodeFrames] at ha hb ⊢
  have hab : (a ++ b).data.toList = a.data.toList ++ b.data.toList := by
    simp [ByteArray.data_append]
  rw [hab]
  exact decodeFramesList_append ha hb

/-! ## Rejected streams -/

/-- A stream that decodes starts with the ten bytes of the stream identifier (§1, §4.1). -/
theorem decodeFramesList_ok_prefix {bs : List UInt8} {out : ByteArray}
    (h : decodeFramesList bs = .ok out) : streamIdentifier <+: bs := by
  match bs, h with
  | t :: l0 :: l1 :: l2 :: rest, h =>
      simp only [decodeFramesList] at h
      split at h
      · rename_i ht
        have ht : t = 0xff := by simpa [streamIdentifierType] using ht
        subst ht
        -- The three length bytes, read as a number.
        have hb : ByteOrder.ofLE #v[l0, l1, l2] = l0.toNat + 256 * (l1.toNat + 256 * l2.toNat) := by
          simp [EthLib.Base.ByteOrder.ofLE_eq_foldr]
        rw [List.length_cons, decodeChunks_cons_succ] at h
        cases hr : readChunk (255 :: l0 :: l1 :: l2 :: rest) with
        | error e => simp [hr, bind, Except.bind] at h
        | ok r =>
          simp only [readChunk, hb] at hr
          split at hr
          · simp at hr
          · rename_i hlen
            cases hc : decodeChunk 255 (rest.take (l0.toNat + 256 * (l1.toNat + 256 * l2.toNat)))
              with
            | error e => simp [hc, Except.map] at hr
            | ok out' =>
              simp [decodeChunk, compressedType, uncompressedType, streamIdentifierType,
                streamIdentifier] at hc
              split at hc
              · rename_i htake
                -- The six bytes of "sNaPpY" fix the length at 6, so the header is `06 00 00`.
                have hv : l0.toNat + 256 * (l1.toNat + 256 * l2.toNat) = 6 := by
                  have := congrArg List.length htake
                  simp at this
                  omega
                have b0 := l0.toNat_lt
                have b1 := l1.toNat_lt
                have b2 := l2.toNat_lt
                rw [hv] at htake
                have e0 : l0 = 6 := UInt8.toNat_inj.mp (by simp; omega)
                have e1 : l1 = 0 := UInt8.toNat_inj.mp (by simp; omega)
                have e2 : l2 = 0 := UInt8.toNat_inj.mp (by simp; omega)
                subst e0 e1 e2
                have hsplit := List.take_append_drop 6 rest
                rw [htake] at hsplit
                exact ⟨rest.drop 6, congrArg (fun l => 255 :: 6 :: 0 :: 0 :: l) hsplit⟩
              · simp at hc
      · simp at h
  | [], h => simp [decodeFramesList] at h
  | [_], h | [_, _], h | [_, _, _], h =>
      revert h
      simp only [decodeFramesList]
      split <;> simp [decodeChunks_cons_succ, readChunk, bind, Except.bind]

/-- A chunk that fails to decode after the stream identifier rejects the stream with its error. -/
theorem decodeFramesList_chunk_error {type : UInt8} {body : List UInt8} {e : FrameError}
    (rest : List UInt8) (h : body.length < 2 ^ 24) (hc : decodeChunk type body = .error e) :
    decodeFramesList
        (streamIdentifier ++ (type :: (ByteOrder.toLE 3 body.length).toList ++ body ++ rest)) =
      .error e := by
  rw [decodeFramesList_streamIdentifier]
  exact decodeChunks_chunk_error rest _ h hc

/-! ## Rejected chunks -/

/-- A reserved unskippable chunk, of type `0x02` to `0x7f`, is rejected (§4.5). -/
theorem decodeChunk_reservedUnskippable {type : UInt8} (body : List UInt8)
    (hlo : 0x02 ≤ type) (hhi : type < 0x80) :
    decodeChunk type body = .error (.reservedUnskippable type) := by
  have hlo := UInt8.le_iff_toNat_le.mp hlo
  have hhi' := UInt8.lt_iff_toNat_lt.mp hhi
  have h0 : type ≠ compressedType := fun h => by subst h; simp [compressedType] at hlo
  have h1 : type ≠ uncompressedType := fun h => by subst h; simp [uncompressedType] at hlo
  have hff : type ≠ streamIdentifierType := fun h => by
    subst h; simp [streamIdentifierType] at hhi'
  simp [decodeChunk, h0, h1, hff, hhi]

/-- A padding chunk (§4.4) or a reserved skippable chunk (§4.6) adds nothing. -/
theorem decodeChunk_skippable {type : UInt8} (body : List UInt8)
    (hlo : 0x80 ≤ type) (hff : type ≠ streamIdentifierType) :
    decodeChunk type body = .ok [] := by
  have hlo' := UInt8.le_iff_toNat_le.mp hlo
  have h0 : type ≠ compressedType := fun h => by subst h; simp [compressedType] at hlo'
  have h1 : type ≠ uncompressedType := fun h => by subst h; simp [uncompressedType] at hlo'
  have hlt : ¬ type < 0x80 := fun h => by
    have := UInt8.lt_iff_toNat_lt.mp h; omega
  simp [decodeChunk, h0, h1, hff, hlt]

/-- An uncompressed chunk with more than 65536 data bytes is rejected (§4.3). -/
theorem decodeChunk_uncompressed_tooLarge {body : List UInt8}
    (h : maxChunkLength < body.length - 4) :
    decodeChunk uncompressedType body = .error (.chunkTooLarge (body.length - 4)) := by
  have h4 : ¬ body.length < 4 := by simp [maxChunkLength] at h; omega
  simp [decodeChunk, compressedType, uncompressedType, h4, h]

/-- A compressed chunk whose block declares more than 65536 bytes is rejected (§4.2). -/
theorem decodeChunk_compressed_tooLarge {body rest : List UInt8} {declared : Nat}
    (h4 : 4 ≤ body.length) (hpre : readPreamble (body.drop 4) = .ok (declared, rest))
    (h : maxChunkLength < declared) :
    decodeChunk compressedType body = .error (.chunkTooLarge declared) := by
  simp [decodeChunk, show ¬ body.length < 4 by omega, hpre, h]

/-- An uncompressed chunk is rejected if its checksum is not the masked CRC-32C of its data (§3). -/
theorem decodeChunk_uncompressed_checksumMismatch {checksum data : List UInt8}
    (hcs : checksum.length = 4) (hd : data.length ≤ maxChunkLength)
    (hne : UInt32.ofNat (ByteOrder.ofLE checksum.toArray.toVector) ≠ maskedCrc ⟨data.toArray⟩) :
    decodeChunk uncompressedType (checksum ++ data) =
      .error (.checksumMismatch (UInt32.ofNat (ByteOrder.ofLE checksum.toArray.toVector))
        (maskedCrc ⟨data.toArray⟩)) := by
  simp only [EthLib.Base.ByteOrder.ofLE_toVector] at hne
  simp [decodeChunk, compressedType, uncompressedType, hcs, verifyChecksum,
    EthLib.Base.ByteOrder.ofLE_toVector, hne,
    show ¬ maxChunkLength < data.length by omega]

/-- A compressed chunk is rejected if its checksum does not match its decompressed data (§3). -/
theorem decodeChunk_compressed_checksumMismatch {checksum block data : List UInt8}
    (hcs : checksum.length = 4) (hb : decompressList block = .ok data)
    (hd : data.length ≤ maxChunkLength)
    (hne : UInt32.ofNat (ByteOrder.ofLE checksum.toArray.toVector) ≠ maskedCrc ⟨data.toArray⟩) :
    decodeChunk compressedType (checksum ++ block) =
      .error (.checksumMismatch (UInt32.ofNat (ByteOrder.ofLE checksum.toArray.toVector))
        (maskedCrc ⟨data.toArray⟩)) := by
  obtain ⟨rest, hpre⟩ := Block.decompressList_length_eq_declared hb
  simp only [EthLib.Base.ByteOrder.ofLE_toVector] at hne
  simp [decodeChunk, hcs, hpre, hb, verifyChecksum, EthLib.Base.ByteOrder.ofLE_toVector, hne,
    show ¬ maxChunkLength < data.length by omega]

/-! ## Error codes -/

section

open EthLib.Networking.Snappy

/-- Two errors with one code come from one constructor. -/
theorem _root_.EthLib.Networking.Snappy.FrameError.code_injective
    (e₁ e₂ : FrameError) (h : e₁.code = e₂.code) :
    e₁.ctorIdx = e₂.ctorIdx := by
  code_injective FrameError.code

/-- A frame error never has the code of a block error, so one Python class carries both. -/
theorem _root_.EthLib.Networking.Snappy.FrameError.code_ne_block
    (e : FrameError) (r : SnappyError) : e.code ≠ r.code := by
  cases e <;> cases r <;> simp only [FrameError.code, SnappyError.code] <;> decide

end


/-! ## The size -/

/-- An uncompressed chunk adds eight framing bytes to its data. -/
theorem length_uncompressedChunk (data : List UInt8) :
    (uncompressedChunk data).length = 8 + data.length := by
  simp only [uncompressedChunk, List.length_append, List.length_cons, Vector.length_toList]

/-- Chunk-by-chunk encoding length stays between linear lower and upper chunk bounds. -/
theorem length_encodeChunks_between
    -- `chunk` writes the chunk of one piece.
    {chunk : List UInt8 → List UInt8}
    -- Linear coefficients for the lower and upper chunk-length bounds.
    {lo hi : Nat}
    -- Each chunk lies between `8 + lo * piece.length` and `8 + hi * piece.length`.
    (hchunk : ∀ piece : List UInt8,
      8 + lo * piece.length ≤ (chunk piece).length ∧
      (chunk piece).length ≤ 8 + hi * piece.length)
    -- `data` is the data to encode, and `fuel` is at least its length.
    (data : List UInt8) {fuel : Nat} (hfuel : data.length ≤ fuel) :
    -- The encoded chunks have length between the summed lower and upper bounds.
    lo * data.length + 8 * ((data.length + 65535) / 65536) ≤ (encodeChunks chunk data fuel).length ∧
      (encodeChunks chunk data fuel).length ≤
        hi * data.length + 8 * ((data.length + 65535) / 65536) := by
  induction fuel generalizing data with
  | zero =>
    have hnil : data = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hfuel)
    simp [hnil, encodeChunks]
  | succ fuel ih =>
    cases data with
    | nil => simp [encodeChunks]
    | cons b bs =>
      have htake : ((b :: bs).take maxChunkLength).length = min 65536 (b :: bs).length := by
        rw [List.length_take, maxChunkLength]
      have hdrop : ((b :: bs).drop maxChunkLength).length =
          (b :: bs).length - min 65536 (b :: bs).length := by
        rw [List.length_drop, maxChunkLength]
        omega
      have hdropLe : ((b :: bs).drop maxChunkLength).length ≤ fuel := by
        have hpos : 1 ≤ min 65536 (b :: bs).length := Nat.le_min.mpr ⟨by omega, by simp⟩
        omega
      have ihStep := ih ((b :: bs).drop maxChunkLength) hdropLe
      have hpiece := hchunk ((b :: bs).take maxChunkLength)
      rw [htake] at hpiece
      simp only [encodeChunks, List.length_append, hdrop] at ihStep ⊢
      by_cases hbig : 65536 ≤ (b :: bs).length
      · have hmin : min 65536 (b :: bs).length = 65536 := Nat.min_eq_left hbig
        rw [hmin] at ihStep hpiece
        have hlo : lo * 65536 + lo * ((b :: bs).length - 65536) = lo * (b :: bs).length := by
          rw [← Nat.mul_add, Nat.add_sub_of_le hbig]
        have hhi : hi * 65536 + hi * ((b :: bs).length - 65536) = hi * (b :: bs).length := by
          rw [← Nat.mul_add, Nat.add_sub_of_le hbig]
        omega
      · have hmin : min 65536 (b :: bs).length = (b :: bs).length :=
          Nat.min_eq_right (Nat.le_of_not_le hbig)
        rw [hmin] at ihStep hpiece
        have hlen1 : 1 ≤ (b :: bs).length := by simp
        simp only [Nat.sub_self, Nat.mul_zero, Nat.zero_add] at ihStep
        omega

/-- An uncompressed framed stream has size `10 + n + 8 * ceil(n / 65536)` for `n` input bytes. -/
theorem size_encodeFramesUncompressed (d : ByteArray) :
    (encodeFramesUncompressed d).size = 10 + d.size + 8 * ((d.size + 65535) / 65536) := by
  have hlen : d.data.toList.length = d.size := Array.length_toList
  have hbounds := length_encodeChunks_between (chunk := uncompressedChunk) (lo := 1) (hi := 1)
    (fun x => by rw [length_uncompressedChunk]; omega) d.data.toList (Nat.le_of_eq hlen)
  have hsize : d.size = d.data.size := rfl
  rw [hlen, hsize] at hbounds
  rw [hsize]
  simp only [encodeFramesUncompressed, ByteArray.size, List.size_toArray, List.length_append,
    streamIdentifier, List.length_cons, List.length_nil]
  omega

end EthLib.Networking.Proofs.Snappy.Frame
