module

public import EthLib.Networking.Proofs.Snappy.Frame
public import EthLib.Networking.Proofs.Snappy.FrameEncode

/-!
# `Networking.Proofs.Snappy.Read`

Properties of the reader that stops a framed stream once it holds a given number of bytes.

The chunks it reads form a stream on their own, and that stream decodes to its output.

When those chunks hold the bytes it needs, bytes after them are left unread.

The encoders write a stream that the reader reads whole, with no bytes left after it.

For a positive need, valid chunks stop at the first chunk that reaches it, or finish whole below it.
-/

@[expose] public section

namespace EthLib.Networking.Proofs.Snappy.Read

open EthLib.Networking.Snappy
open EthLib.Networking.Proofs.Snappy.Frame
open EthLib.Base (ByteOrder.ofLE ByteOrder.toLE)

/-! ## One chunk -/

/-- The reader after some output ends with that output in front of what the reader alone gives. -/
theorem readChunks_go (need : Nat) (bs : List UInt8) (fuel : Nat) (out : ByteArray) :
    readChunks.go need bs fuel out =
      (readChunks need bs fuel).map fun read => (out ++ read.1, read.2) := by
  induction fuel generalizing need bs out with
  | zero =>
    cases bs <;> simp [readChunks, readChunks.go, Except.map, ByteArray.append_empty]
  | succ fuel ih =>
    cases bs with
    | nil => simp [readChunks, readChunks.go, Except.map, ByteArray.append_empty]
    | cons b l =>
      rw [readChunks]
      simp only [readChunks.go]
      cases readChunk (b :: l) with
      | error e => rfl
      | ok r =>
        obtain ⟨chunk, rest⟩ := r
        by_cases hn : need ≤ chunk.length
        · simp [hn, Except.map, ByteArray.empty_append]
        · simp only [hn, ite_false, ih]
          cases readChunks (need - chunk.length) rest fuel <;>
            simp [Except.map, ByteArray.append_assoc, ByteArray.empty_append]

/-- The reader of an empty stream gives no bytes and leaves none. -/
@[simp] theorem readChunks_nil (need fuel : Nat) : readChunks need [] fuel = .ok (.empty, []) := by
  cases fuel <;> rfl

/-- Out of fuel, the reader rejects a stream that is not empty. -/
@[simp] theorem readChunks_cons_zero (need : Nat) (b : UInt8) (l : List UInt8) :
    readChunks need (b :: l) 0 = .error (.headerTruncated (l.length + 1)) := rfl

/-- With fuel left, the reader reads the first chunk of a stream that is not empty. -/
theorem readChunks_cons_succ (need : Nat) (b : UInt8) (l : List UInt8) (fuel : Nat) :
    -- With one more unit of fuel, the reader of `need` bytes reads the stream `b :: l` as follows.
    readChunks need (b :: l) (fuel + 1) =
      -- It reads the first chunk of the stream.
      match readChunk (b :: l) with
      -- A chunk that fails gives its error.
      | .error e => .error e
      -- A chunk that decodes to `out` leaves the bytes `rest`.
      | .ok (out, rest) =>
        -- When `out` holds the bytes still needed, the reader stops with `out` and `rest`.
        if need ≤ out.length then .ok (⟨out.toArray⟩, rest)
        -- Else it reads on with one unit less of fuel, and puts `out` before what it reads.
        else (readChunks (need - out.length) rest fuel).map
          fun read => (⟨out.toArray⟩ ++ read.1, read.2) := by
  rw [readChunks, readChunks.go]
  cases readChunk (b :: l) with
  | error e => rfl
  | ok r =>
    obtain ⟨chunk, rest⟩ := r
    by_cases hn : need ≤ chunk.length
    · simp [hn, ByteArray.empty_append]
    · simp only [hn, ite_false, readChunks_go, ByteArray.empty_append]

/-- A chunk that decodes stops the reader when its output holds the bytes still needed.

Otherwise the reader goes on after it, for the bytes that remain. -/
theorem readChunks_chunk_ok {type : UInt8} {body out : List UInt8} (need : Nat)
    (rest : List UInt8) (fuel : Nat) (h : body.length < 2 ^ 24)
    (hc : decodeChunk type body = .ok out) :
    readChunks need (type :: (ByteOrder.toLE 3 body.length).toList ++ body ++ rest) (fuel + 1) =
      if need ≤ out.length then .ok (⟨out.toArray⟩, rest)
      else (readChunks (need - out.length) rest fuel).map
        fun read => (⟨out.toArray⟩ ++ read.1, read.2) := by
  have := readChunk_chunk_ok rest h hc
  simp only [List.cons_append] at this ⊢
  rw [readChunks_cons_succ, this]

/-- A reader that succeeds with some fuel succeeds the same with more. -/
theorem readChunks_of_le {need f g : Nat} {bs : List UInt8} {r : ByteArray × List UInt8}
    (h : readChunks need bs f = .ok r) (hfg : f ≤ g) : readChunks need bs g = .ok r := by
  induction f generalizing need bs r g with
  | zero =>
    match bs with
    | [] => simpa using h
    | _ :: _ => simp at h
  | succ f ih =>
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    match bs with
    | [] => simpa using h
    | b :: l =>
      rw [readChunks_cons_succ] at h ⊢
      cases hr : readChunk (b :: l) with
      | error e => simp [hr] at h
      | ok c =>
        obtain ⟨o, rest⟩ := c
        by_cases hn : need ≤ o.length
        · simpa [hr, hn] using h
        · cases hd : readChunks (need - o.length) rest f with
          | error e => simp [hr, hn, hd, Except.map] at h
          | ok v =>
            simp only [hr, hn, hd, ite_false, Except.map] at h
            simp only [hn, ih (g := g) hd (by omega), ite_false, Except.map]
            exact h

/-! ## The chunks read form a stream -/

/-- The reader reads a run of whole chunks, which decodes to its output, and leaves the rest. -/
theorem readChunks_sound {need fuel : Nat} {bs rest : List UInt8} {out : ByteArray}
    (h : readChunks need bs fuel = .ok (out, rest)) :
    ∃ read, bs = read ++ rest ∧ decodeChunks read fuel = .ok out := by
  induction fuel generalizing need bs out rest with
  | zero =>
    match bs with
    | [] =>
      simp only [readChunks_nil, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], rfl, by simp⟩
    | _ :: _ => simp at h
  | succ fuel ih =>
    match bs with
    | [] =>
      simp only [readChunks_nil, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], rfl, by simp⟩
    | b :: l =>
      rw [readChunks_cons_succ] at h
      cases hr : readChunk (b :: l) with
      | error e => simp [hr] at h
      | ok c =>
        obtain ⟨o, rest'⟩ := c
        obtain ⟨chunk, hbs, -, hch⟩ := readChunk_ok_split hr
        by_cases hn : need ≤ o.length
        · simp only [hr, hn, ite_true, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨chunk, hbs, ?_⟩
          rw [decodeChunks_of_readChunk fuel hch]
          simp [Except.map]
        · cases hd : readChunks (need - o.length) rest' fuel with
          | error e => simp [hr, hn, hd, Except.map] at h
          | ok c' =>
            simp only [hr, hn, hd, ite_false, Except.map, Except.ok.injEq,
              Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨read, hread, hdec⟩ := ih hd
            refine ⟨chunk ++ read, ?_, ?_⟩
            · rw [hbs, hread, List.append_assoc]
            · rw [decodeChunks_of_readChunk fuel (by simpa using readChunk_append read hch), hdec]
              rfl

/-- A stream that the reader reads whole decodes to the reader's output. -/
theorem decodeFramesList_of_readFrames {n : Nat} {bs : List UInt8} {out : ByteArray}
    (h : readFrames n bs = .ok (out, [])) : decodeFramesList bs = .ok out := by
  match bs with
  | [] => simp [readFrames] at h
  | type :: tail =>
    simp only [readFrames] at h
    split at h
    · rename_i htype
      obtain ⟨read, hread, hdec⟩ := readChunks_sound h
      rw [List.append_nil] at hread
      subst hread
      simp only [decodeFramesList, htype, ite_true]
      exact hdec
    · simp at h

/-! ## Bytes after the chunks -/

/-- Nonempty chunks that the reader reads whole, with the bytes it needs, stop it.

So bytes after them are left unread. -/
theorem readChunks_append {need fuel : Nat} {a b : List UInt8} {out : ByteArray} (ha : a ≠ [])
    (h : readChunks need a fuel = .ok (out, [])) (hn : need ≤ out.size) :
    readChunks need (a ++ b) fuel = .ok (out, b) := by
  induction fuel generalizing need a out with
  | zero =>
    match a with
    | [] => contradiction
    | _ :: _ => simp at h
  | succ fuel ih =>
    match a with
    | [] => contradiction
    | x :: l =>
      rw [readChunks_cons_succ] at h
      cases hr : readChunk (x :: l) with
      | error e => simp [hr] at h
      | ok c =>
        obtain ⟨o, rest⟩ := c
        have hra := readChunk_append b hr
        by_cases hno : need ≤ o.length
        · simp only [hr, hno, ite_true, Except.ok.injEq,
            Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [List.cons_append, readChunks_cons_succ, ← List.cons_append, hra]
          simp [hno]
        · cases hd : readChunks (need - o.length) rest fuel with
          | error e => simp [hr, hno, hd, Except.map] at h
          | ok c' =>
            obtain ⟨o', r'⟩ := c'
            simp only [hr, hno, hd, ite_false, Except.map, Except.ok.injEq,
              Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            rw [ByteArray.size_append] at hn
            change need ≤ o.toArray.size + o'.size at hn
            rw [List.size_toArray] at hn
            -- The chunks after the first one hold the bytes still needed, so there are some.
            have hne : rest ≠ [] := by
              intro hnil
              rw [hnil, readChunks_nil, Except.ok.injEq, Prod.mk.injEq] at hd
              obtain ⟨rfl, -⟩ := hd
              rw [ByteArray.size_empty] at hn
              omega
            have := ih hne hd (by omega)
            rw [List.cons_append, readChunks_cons_succ, ← List.cons_append, hra]
            simp [hno, this, Except.map]

/-- A stream that the reader reads whole, with the bytes it needs, leaves the bytes after it. -/
theorem readFrames_append {n : Nat} {a b : List UInt8} {out : ByteArray}
    (h : readFrames n a = .ok (out, [])) (hn : n ≤ out.size) :
    readFrames n (a ++ b) = .ok (out, b) := by
  match a with
  | [] => simp [readFrames] at h
  | type :: tail =>
    simp only [readFrames] at h
    split at h
    · rename_i htype
      have happ := readChunks_append (b := b) (List.cons_ne_nil _ _) h hn
      simp only [List.cons_append, readFrames, htype, ite_true]
      -- The longer stream gives the reader more fuel than it needs.
      exact readChunks_of_le happ (by simp)
    · simp at h

/-! ## The bytes that the reader reads -/

/-- A reader that succeeds with some fuel does the same with any fuel at least its stream's length.

Each chunk holds at least four bytes, so that fuel is never short. -/
theorem readChunks_of_length_le {need f g : Nat} {bs : List UInt8} {r : ByteArray × List UInt8}
    (h : readChunks need bs f = .ok r) (hg : bs.length ≤ g) : readChunks need bs g = .ok r := by
  induction f generalizing need bs r g with
  | zero =>
    match bs with
    | [] => simpa using h
    | _ :: _ => simp at h
  | succ f ih =>
    match bs with
    | [] => simpa using h
    | b :: l =>
      obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by simp at hg; omega⟩
      rw [readChunks_cons_succ] at h ⊢
      cases hr : readChunk (b :: l) with
      | error e => simp [hr] at h
      | ok c =>
        obtain ⟨o, rest⟩ := c
        obtain ⟨chunk, hbs, hlen, -⟩ := readChunk_ok_split hr
        by_cases hn : need ≤ o.length
        · simpa [hr, hn] using h
        · cases hd : readChunks (need - o.length) rest f with
          | error e => simp [hr, hn, hd, Except.map] at h
          | ok v =>
            -- The rest of the stream is shorter than the stream by the first chunk.
            have hrest : rest.length ≤ g := by
              have := congrArg List.length hbs
              simp only [List.length_append] at this
              omega
            simp only [hr, hn, hd, ite_false, Except.map] at h
            simp only [hn, ih hd hrest, ite_false, Except.map]
            exact h

/-- The bytes that the reader takes give the same output read alone, and the rest follows them.

That run is empty only when the stream is. -/
theorem readChunks_split {need fuel : Nat} {bs rest : List UInt8} {out : ByteArray}
    (h : readChunks need bs fuel = .ok (out, rest)) :
    ∃ read, bs = read ++ rest ∧ (read = [] → bs = []) ∧
      readChunks need read fuel = .ok (out, []) := by
  induction fuel generalizing need bs out rest with
  | zero =>
    match bs with
    | [] =>
      simp only [readChunks_nil, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], rfl, fun _ => rfl, by simp⟩
    | _ :: _ => simp at h
  | succ fuel ih =>
    match bs with
    | [] =>
      simp only [readChunks_nil, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], rfl, fun _ => rfl, by simp⟩
    | b :: l =>
      rw [readChunks_cons_succ] at h
      cases hr : readChunk (b :: l) with
      | error e => simp [hr] at h
      | ok c =>
        obtain ⟨o, rest'⟩ := c
        obtain ⟨chunk, hbs, hlen, hch⟩ := readChunk_ok_split hr
        obtain ⟨x, xs, rfl⟩ : ∃ x xs, chunk = x :: xs :=
          ⟨chunk.head (by rintro rfl; simp at hlen), chunk.tail, (List.cons_head_tail _).symm⟩
        by_cases hn : need ≤ o.length
        · simp only [hr, hn, ite_true, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨x :: xs, hbs, by simp, ?_⟩
          rw [readChunks_cons_succ, hch]
          simp [hn]
        · cases hd : readChunks (need - o.length) rest' fuel with
          | error e => simp [hr, hn, hd, Except.map] at h
          | ok c' =>
            simp only [hr, hn, hd, ite_false, Except.map, Except.ok.injEq,
              Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨read, hread, -, hdec⟩ := ih hd
            refine ⟨x :: xs ++ read, ?_, by simp, ?_⟩
            · rw [hbs, hread, List.append_assoc]
            · have happ := readChunk_append read hch
              rw [List.nil_append] at happ
              rw [List.cons_append, readChunks_cons_succ, ← List.cons_append, happ]
              simp [hn, hdec, Except.map]

/-- The reader reads a framed stream that it reads alone, and leaves the bytes after it. -/
theorem readFrames_split {n : Nat} {bs rest : List UInt8} {out : ByteArray}
    (h : readFrames n bs = .ok (out, rest)) :
    ∃ read, bs = read ++ rest ∧ readFrames n read = .ok (out, []) := by
  match bs with
  | [] => simp [readFrames] at h
  | type :: tail =>
    simp only [readFrames] at h
    split at h
    · rename_i htype
      obtain ⟨read, hread, hne, hdec⟩ := readChunks_split h
      -- The run read starts with the stream identifier, so it is not empty.
      match read, hread with
      | [], _ => exact absurd (hne rfl) (List.cons_ne_nil _ _)
      | x :: xs, hread =>
        refine ⟨x :: xs, hread, ?_⟩
        simp only [List.cons_append, List.cons.injEq] at hread
        obtain ⟨rfl, -⟩ := hread
        simp only [readFrames, htype, ite_true]
        exact readChunks_of_length_le hdec (Nat.le_refl _)
    · simp at h

/-! ## The encoders -/

/-- The encoder writes no chunk for no data. -/
theorem encodeChunks_nil (chunk : List UInt8 → List UInt8) (n : Nat) :
    encodeChunks chunk [] n = [] := by
  cases n <;> rfl

/-- The reader reads the chunks of the encoder whole, when both fuels are large enough. -/
theorem readChunks_encodeChunks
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
    -- `n` is the fuel of the encoder, and `fuel` that of the reader.
    {n fuel : Nat}
    -- The fuel of the encoder is at least the data length.
    (hn : data.length ≤ n)
    -- The fuel of the reader is at least the length of the encoded chunks.
    (hfuel : (encodeChunks chunk data n).length ≤ fuel) :
    -- Reading up to the data length gives the data, with no bytes left.
    readChunks data.length (encodeChunks chunk data n) fuel = .ok (⟨data.toArray⟩, []) := by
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
          rw [readChunks_chunk_ok _ tail fuel hbl hdec]
          have hpl : piece.length = min maxChunkLength (bs.length + 1) := by
            simp [piece, List.length_take]
          by_cases hle : (b :: bs).length ≤ piece.length
          · -- The first chunk holds all the data, and no chunk follows it.
            have hshort : (b :: bs).length ≤ maxChunkLength := by
              simp only [List.length_cons] at hle ⊢
              omega
            have hpiece : piece = b :: bs := List.take_of_length_le hshort
            have htail : tail = [] := by
              simp only [tail, List.drop_eq_nil_of_le hshort, encodeChunks_nil]
            rw [hpiece, htail]
            simp
          · -- The first chunk holds 65536 bytes, and the reader goes on for the rest.
            simp only [hle, ↓reduceIte]
            have hrest : (b :: bs).length - piece.length =
                ((b :: bs).drop maxChunkLength).length := by
              simp only [List.length_drop, List.length_cons] at hpl hle ⊢
              omega
            have hdrop : ((b :: bs).drop maxChunkLength).length ≤ n := by
              simp only [List.length_drop, List.length_cons, maxChunkLength] at hn ⊢
              omega
            rw [hrest, ih _ hdrop (show tail.length ≤ fuel by omega)]
            simp only [Except.map, Except.ok.injEq, Prod.mk.injEq, and_true]
            apply ByteArray.ext
            simp only [ByteArray.data_append, piece, List.append_toArray, List.take_append_drop]

/-- The reader reads a stream of the encoder whole: the identifier, then the chunks of the data. -/
theorem readFrames_streamIdentifier_encodeChunks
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
    -- `n` is the fuel of the encoder.
    {n : Nat}
    -- The fuel of the encoder is at least the data length.
    (hn : data.length ≤ n) :
    -- Reading the identifier and the chunks up to the data length gives the data, no bytes left.
    readFrames data.length (streamIdentifier ++ encodeChunks chunk data n) =
      .ok (⟨data.toArray⟩, []) := by
  have hid : streamIdentifier ++ encodeChunks chunk data n =
      streamIdentifierType :: (ByteOrder.toLE 3 (streamIdentifier.drop 4).length).toList ++
        streamIdentifier.drop 4 ++ encodeChunks chunk data n := rfl
  have hc : decodeChunk streamIdentifierType (streamIdentifier.drop 4) = .ok [] := rfl
  -- The stream starts with the identifier, so the reader reads chunks, with its length as fuel.
  have hstart : readFrames data.length (streamIdentifier ++ encodeChunks chunk data n) =
      readChunks data.length (streamIdentifier ++ encodeChunks chunk data n)
        ((encodeChunks chunk data n).length + 9 + 1) := by
    have hcons : streamIdentifier ++ encodeChunks chunk data n =
        streamIdentifierType :: (streamIdentifier.drop 1 ++ encodeChunks chunk data n) := rfl
    rw [hcons]
    simp [readFrames, streamIdentifier]
  rw [hstart, hid, readChunks_chunk_ok _ _ _ (by decide) hc]
  by_cases h0 : data.length ≤ ([] : List UInt8).length
  · -- No data: the stream is the identifier alone.
    have hnil : data = [] := List.eq_nil_of_length_eq_zero (by simpa using h0)
    subst hnil
    simp [encodeChunks_nil]
  · have hread := readChunks_encodeChunks hchunk data hn
      (Nat.le_add_right (encodeChunks chunk data n).length 9)
    simp only [List.length_nil] at h0
    simp only [List.length_nil, Nat.sub_zero, h0, ↓reduceIte, hread]
    rfl

/-- The reader reads a stream of the uncompressed encoder whole. -/
theorem readFrames_encodeFramesUncompressed (d : ByteArray) :
    readFrames d.size (encodeFramesUncompressed d).data.toList = .ok (d, []) := by
  have hs : d.size = d.data.toList.length := Array.length_toList.symm
  simp only [encodeFramesUncompressed, List.toList_toArray]
  rw [hs]
  exact readFrames_streamIdentifier_encodeChunks (fun _ h => uncompressedChunk_spec h) _
    (Nat.le_of_eq hs.symm)

/-- The reader reads a stream of the encoder that compresses whole. -/
theorem readFrames_encodeFrames (d : ByteArray) :
    readFrames d.size (encodeFrames d).data.toList = .ok (d, []) := by
  have hs : d.size = d.data.toList.length := Array.length_toList.symm
  simp only [encodeFrames, List.toList_toArray]
  rw [hs]
  exact readFrames_streamIdentifier_encodeChunks
    (fun _ h => Proofs.Snappy.FrameEncode.dataChunk_spec h) _ (Nat.le_of_eq hs.symm)


/-! ## Valid chunk sequences at and below a positive threshold -/

/-- A valid chunk has at least one wire byte. -/
private theorem wire_ne_nil_of_readChunk {wire out : List UInt8}
    (valid : readChunk wire = .ok (out, [])) : wire ≠ [] := by
  intro empty
  simp [empty, readChunk] at valid

/-- Each valid chunk adds at least one wire byte, so chunk count is at most wire length. -/
private theorem length_le_wire_of_readChunk (entries : List (List UInt8 × List UInt8))
    (valid : ∀ entry ∈ entries, readChunk entry.1 = .ok (entry.2, [])) :
    entries.length ≤ (entries.flatMap Prod.fst).length := by
  induction entries with
  | nil => simp
  | cons entry rest ih =>
    have restBound := ih (fun other mem => valid other (List.mem_cons_of_mem entry mem))
    have pos := List.length_pos_iff.mpr (wire_ne_nil_of_readChunk (valid entry List.mem_cons_self))
    simp only [List.flatMap_cons, List.length_append, List.length_cons] at *
    omega

/-- One step of the chunk loop on a standalone valid chunk followed by a tail. -/
private theorem readChunks_of_readChunk_append {wire out : List UInt8}
    (valid : readChunk wire = .ok (out, [])) (need fuel : Nat) (tail : List UInt8) :
    readChunks need (wire ++ tail) (fuel + 1) =
      if need ≤ out.length then .ok (⟨out.toArray⟩, tail)
      else (readChunks (need - out.length) tail fuel).map
        (fun read => (⟨out.toArray⟩ ++ read.1, read.2)) := by
  have parsed : readChunk (wire ++ tail) = .ok (out, tail) := by
    simpa using readChunk_append tail valid
  cases wire with
  | nil => simp [readChunk] at valid
  | cons head rest =>
    rw [List.cons_append, readChunks_cons_succ, ← List.cons_append, parsed]

/-- Reading valid chunks stops at the first chunk whose decoded bytes reach the need. -/
private theorem readChunks_of_chunks_reaching
    -- The chunks before the stopping chunk, the stopping chunk, and any bytes after it.
    (pre : List (List UInt8 × List UInt8)) (last : List UInt8 × List UInt8) (tail : List UInt8)
    -- The byte need and remaining loop fuel.
    (need fuel : Nat)
    -- Each chunk decodes on its own with no leftover bytes.
    (valid : ∀ entry ∈ pre ++ [last], readChunk entry.1 = .ok (entry.2, []))
    -- Enough fuel remains to process the prefix and the stopping chunk.
    (room : pre.length < fuel)
    -- The prefix decodes to fewer bytes than needed.
    (short : (pre.flatMap Prod.snd).length < need)
    -- Adding the stopping chunk reaches or exceeds the need.
    (reaches : need ≤ (pre.flatMap Prod.snd).length + last.2.length) :
    -- The chunk loop returns all decoded bytes through the stopping chunk and the tail.
    readChunks need ((pre ++ [last]).flatMap Prod.fst ++ tail) fuel =
      .ok (⟨((pre ++ [last]).flatMap Prod.snd).toArray⟩, tail) := by
  induction pre generalizing need fuel with
  | nil =>
    obtain ⟨rem, rfl⟩ : ∃ rem, fuel = rem + 1 := ⟨fuel - 1, by omega⟩
    have lastOk := valid last (by simp)
    have enough : need ≤ last.2.length := by simpa using reaches
    simpa [enough] using readChunks_of_readChunk_append lastOk need rem tail
  | cons entry rest ih =>
    obtain ⟨rem, rfl⟩ : ∃ rem, fuel = rem + 1 := ⟨fuel - 1, by omega⟩
    have headOk := valid entry (by simp)
    have below : ¬ need ≤ entry.2.length := by
      simp at short
      omega
    have next := ih (need - entry.2.length) rem
      (fun other mem => valid other (by simp [mem])) (by simpa using room)
      (by simp at short ⊢; omega) (by simp at reaches ⊢; omega)
    simp only [List.cons_append, List.flatMap_cons, List.append_assoc]
    rw [readChunks_of_readChunk_append headOk, ite_eq_right below]
    change (readChunks (need - entry.2.length) ((rest ++ [last]).flatMap Prod.fst ++ tail) rem).map
      _ = _
    rw [next]
    simp [Except.map, ByteArray.ext_iff, ByteArray.data_append]

/-- Reading valid chunks whose output stays below the need returns all bytes and empty tail. -/
private theorem readChunks_of_chunks_lt
    (entries : List (List UInt8 × List UInt8)) (need fuel : Nat)
    (valid : ∀ entry ∈ entries, readChunk entry.1 = .ok (entry.2, []))
    (room : entries.length ≤ fuel)
    (short : (entries.flatMap Prod.snd).length < need) :
    readChunks need (entries.flatMap Prod.fst) fuel =
      .ok (⟨(entries.flatMap Prod.snd).toArray⟩, []) := by
  induction entries generalizing need fuel with
  | nil => simp; rfl
  | cons entry rest ih =>
    obtain ⟨rem, rfl⟩ : ∃ rem, fuel = rem + 1 := ⟨fuel - 1, by simp at room; omega⟩
    have headOk := valid entry List.mem_cons_self
    have below : ¬ need ≤ entry.2.length := by
      simp at short
      omega
    have next := ih (need - entry.2.length) rem
      (fun other mem => valid other (List.mem_cons_of_mem entry mem)) (by simpa using room)
      (by simp at short ⊢; omega)
    change readChunks need (entry.1 ++ rest.flatMap Prod.fst) (rem + 1) = _
    rw [readChunks_of_readChunk_append headOk, ite_eq_right below, next]
    simp [Except.map, ByteArray.ext_iff, ByteArray.data_append]

/-- For a positive need, reading past the stream identifier enters the chunk loop on the rest. -/
private theorem readFrames_streamIdentifier_append (need : Nat) (rest : List UInt8)
    (needPos : 0 < need) :
    readFrames need (streamIdentifier ++ rest) = readChunks need rest (rest.length + 9) := by
  have idOk : readChunk streamIdentifier = .ok ([], []) := rfl
  have start : readFrames need (streamIdentifier ++ rest) =
      readChunks need (streamIdentifier ++ rest) (rest.length + 9 + 1) := by
    simp [readFrames, streamIdentifier, streamIdentifierType]
  rw [start, readChunks_of_readChunk_append idOk]
  simp [Nat.not_le.mpr needPos, Except.map]
  cases readChunks need rest (rest.length + 9) with
  | error err => rfl
  | ok read =>
    rcases read with ⟨bytes, tail⟩
    change Except.ok (ByteArray.empty ++ bytes, tail) =
      (Except.ok (bytes, tail) : Except FrameError (ByteArray × List UInt8))
    rw [ByteArray.empty_append]

/-- Valid chunks after the identifier stop at the first chunk that reaches a positive need. -/
theorem readFrames_of_chunks_reaching
    -- The positive number of decoded bytes requested.
    {need : Nat} (needPos : 0 < need)
    -- The chunks before the stopping chunk, the stopping chunk, and any bytes after it.
    (pre : List (List UInt8 × List UInt8)) (last : List UInt8 × List UInt8) (tail : List UInt8)
    -- Each chunk decodes on its own with no leftover bytes.
    (valid : ∀ entry ∈ pre ++ [last], readChunk entry.1 = .ok (entry.2, []))
    -- The prefix decodes to fewer bytes than needed.
    (short : (pre.flatMap Prod.snd).length < need)
    -- Adding the stopping chunk reaches or exceeds the need.
    (reaches : need ≤ (pre.flatMap Prod.snd).length + last.2.length) :
    -- The reader returns all decoded bytes through the stopping chunk and leaves the tail unread.
    readFrames need (streamIdentifier ++ (pre ++ [last]).flatMap Prod.fst ++ tail) =
      .ok (⟨((pre ++ [last]).flatMap Prod.snd).toArray⟩, tail) := by
  rw [List.append_assoc, readFrames_streamIdentifier_append need _ needPos]
  have bound := length_le_wire_of_readChunk (pre ++ [last]) valid
  exact readChunks_of_chunks_reaching pre last tail need _ valid
    (by simp at bound ⊢; omega) short reaches

/-- Valid chunks after the identifier that stay below a positive need are read whole. -/
theorem readFrames_of_chunks_lt
    -- The positive number of decoded bytes requested.
    {need : Nat} (needPos : 0 < need)
    -- The chunks after the stream identifier.
    (entries : List (List UInt8 × List UInt8))
    -- Each chunk decodes on its own with no leftover bytes.
    (valid : ∀ entry ∈ entries, readChunk entry.1 = .ok (entry.2, []))
    -- The whole stream decodes to fewer bytes than needed.
    (short : (entries.flatMap Prod.snd).length < need) :
    -- The reader returns the decoded bytes of all chunks with no remaining input.
    readFrames need (streamIdentifier ++ entries.flatMap Prod.fst) =
      .ok (⟨(entries.flatMap Prod.snd).toArray⟩, []) := by
  rw [readFrames_streamIdentifier_append need _ needPos]
  have bound := length_le_wire_of_readChunk entries valid
  exact readChunks_of_chunks_lt entries need _ valid
    (Nat.le_trans bound (Nat.le_add_right _ _)) short

end EthLib.Networking.Proofs.Snappy.Read
