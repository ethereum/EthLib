module

public import EthLib.Networking.ReqResp.Stream
public import EthLib.Networking.Proofs.ReqResp.Encoding
public import Mathlib.Data.List.Forall2
import EthLib.Base.Except
import EthLib.Base.Proofs.Bytes

/-!
# `Networking.Proofs.ReqResp.Stream`

Properties of the reader of a response stream, and of the handling of a request.

A successful chunk reads from the front of a stream exactly when its bytes decode alone.

The reader of a stream returns the chunks of a run of such bytes, then says why reading stopped.
-/

@[expose] public section

namespace EthLib.Networking.Proofs.ReqResp.Stream

open EthLib.Networking.ReqResp
open EthLib.Networking.Encoding.Varint
open EthLib.Networking.Proofs.Encoding.Varint
open EthLib.Networking.Proofs.Snappy.Read
open EthLib.Networking.Proofs.ReqResp.Encoding
open EthLib.Base (byteArray_mk_toArray_toList)

/-! ## One payload at the front of a stream -/

/-- A payload that decodes alone reads from the front of a stream, and leaves the bytes after it. -/
private theorem readPayload_append_of_decodePayload {maxPayloadSize typeMin typeBound : UInt64}
    {bs d : ByteArray} (h : decodePayload maxPayloadSize typeMin typeBound bs = .ok d)
    (more : List UInt8) :
    readPayload maxPayloadSize typeMin typeBound (bs.data.toList ++ more) = .ok (d, more) := by
  obtain ⟨declared, b, hv, hs, hty, hle, hmin, hb, hlen, hf⟩ := decodePayload_ok h
  have hL : bs.data.toList = encode declared ++ (split bs.data.toList).2 := by
    rw [encode_decode hv, split_append]
  generalize (split bs.data.toList).2 = R at hlen hf hL
  rw [hL, List.append_assoc]
  -- The header reads the declared length, and the bytes after it are the payload, then the rest.
  have hh : readPayloadHeader maxPayloadSize typeMin typeBound (encode declared ++ (R ++ more)) =
      .ok ⟨declared, b, R ++ more⟩ :=
    readPayloadHeader_eq_ok_iff.mpr ⟨by simp [split_encode, decode_encode],
      Std.le_min_iff.mpr ⟨hty, hle⟩, hmin, hb, by simp [split_encode]⟩
  -- The reader reads the payload from the bytes within the bound, and the rest stays unread.
  have hwindow : (R ++ more).take b.toNat = R ++ more.take (b.toNat - R.length) := by
    rw [List.take_append, List.take_of_length_le hlen]
  have hdrop : (R ++ more).drop b.toNat = more.drop (b.toNat - R.length) := by
    rw [List.drop_append, List.drop_eq_nil_of_le hlen, List.nil_append]
  have hframes := readFrames_append (b := more.take (b.toNat - R.length)) hf (by omega)
  have hsize : ¬ d.size ≠ declared.toNat := fun h => h hs
  simp only [readPayload, hh, bind, Except.bind, Except.mapError, hwindow, hframes, hsize,
    ite_false, hdrop, List.take_append_drop, pure, Except.pure]

/-- The reader reads a payload at the front of a stream exactly when its bytes decode alone.

The bytes after them are the rest of the stream. -/
theorem readPayload_eq_ok_iff {maxPayloadSize typeMin typeBound : UInt64} {l rest : List UInt8}
    {d : ByteArray} :
    readPayload maxPayloadSize typeMin typeBound l = .ok (d, rest) ↔
      ∃ p, l = p ++ rest ∧ decodePayload maxPayloadSize typeMin typeBound ⟨p.toArray⟩ = .ok d := by
  constructor
  · intro h
    -- The header reads, since the reader succeeds.
    obtain ⟨⟨declared, b, R⟩, hh⟩ :
        ∃ t, readPayloadHeader maxPayloadSize typeMin typeBound l = .ok t := by
      cases hh : readPayloadHeader maxPayloadSize typeMin typeBound l with
      | error e => simp [readPayload, hh, bind, Except.bind] at h
      | ok t => exact ⟨t, rfl⟩
    simp only [readPayload, hh, bind, Except.bind] at h
    obtain ⟨hv, hle, hmin, hb, hR⟩ := readPayloadHeader_eq_ok_iff.mp hh
    have hl : l = encode declared ++ R := by rw [encode_decode hv, hR, split_append]
    subst hl
    cases hf : Snappy.readFrames declared.toNat (R.take b.toNat) with
    | error e => simp [hf, Except.mapError] at h
    | ok r =>
      obtain ⟨data, unread⟩ := r
      by_cases h3 : data.size = declared.toNat
      · simp only [hf, h3, Except.mapError, ite_false, ne_eq,
          not_true_eq_false, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        -- The reader read a run of frames within the bound, and left the bytes after it.
        obtain ⟨c, hc, hfc⟩ := Snappy.Read.readFrames_split hf
        have hclen : c.length ≤ b.toNat := by
          have := congrArg List.length hc
          simp only [List.length_take, List.length_append] at this
          omega
        refine ⟨encode declared ++ c, ?_, ?_⟩
        · have hR' : R = c ++ (unread ++ R.drop b.toNat) := by
            rw [← List.append_assoc, ← hc, List.take_append_drop]
          conv_lhs => rw [hR']
          simp
        · have hh' : readPayloadHeader maxPayloadSize typeMin typeBound (encode declared ++ c) =
              .ok ⟨declared, b, c⟩ :=
            readPayloadHeader_eq_ok_iff.mpr ⟨by simp [split_encode, decode_encode], hle, hmin, hb,
              by simp [split_encode]⟩
          simp [decodePayload, hh', hfc, h3, Nat.not_lt.mpr hclen, bind, Except.bind,
            Except.mapError, pure, Except.pure]
      · simp [hf, h3, Except.mapError, throw, throwThe,
          MonadExceptOf.throw] at h
  · rintro ⟨p, rfl, hd⟩
    simpa using readPayload_append_of_decodePayload hd rest

/-- The reader reads nothing past the bound on compressed bytes after the length prefix `n`.

So its result depends only on the prefix and the first `32 + n + n / 6` bytes after it.

The bytes past them are left unread, after the bytes that the reader leaves. -/
theorem readPayload_encode_append {maxPayloadSize typeMin typeBound n bound : UInt64}
    (rest : List UInt8) (h : maxCompressedLen n = .ok bound) :
    readPayload maxPayloadSize typeMin typeBound (encode n ++ rest) =
      (readPayload maxPayloadSize typeMin typeBound (encode n ++ rest.take bound.toNat)).map
        fun r => (r.1, r.2 ++ rest.drop bound.toNat) := by
  by_cases h1 : min typeBound maxPayloadSize < n
  · simp [readPayload, readPayloadHeader, split_encode, decode_encode, h1, bind, Except.bind,
      Except.mapError, throw, throwThe, MonadExceptOf.throw, Except.map]
  by_cases h2 : n < typeMin
  · simp [readPayload, readPayloadHeader, split_encode, decode_encode, h1, h2, bind, Except.bind,
      Except.mapError, throw, throwThe, MonadExceptOf.throw, Except.map]
  -- The header reads the same length and bound, whatever bytes follow the prefix.
  have hh (more : List UInt8) :
      readPayloadHeader maxPayloadSize typeMin typeBound (encode n ++ more) =
        .ok ⟨n, bound, more⟩ :=
    readPayloadHeader_eq_ok_iff.mpr ⟨by simp [split_encode, decode_encode],
      UInt64.not_lt.mp h1, UInt64.not_lt.mp h2, h, by simp [split_encode]⟩
  simp only [readPayload, hh, bind, Except.bind, List.take_take, Nat.min_self,
    List.drop_take_self, List.append_nil]
  cases Snappy.readFrames n.toNat (rest.take bound.toNat) with
  | error e => simp [Except.mapError, Except.map]
  | ok r =>
    obtain ⟨data, unread⟩ := r
    by_cases h3 : data.size = n.toNat
    · simp [h3, Except.mapError, Except.map, pure, Except.pure]
    · simp [h3, Except.mapError, Except.map, throw, throwThe, MonadExceptOf.throw]

/-! ## One successful chunk at the front of a stream -/

section Chunk

variable {ε : Type} {lift : ReqRespError → ε} {maxPayloadSize : UInt64} {contextBytes : Nat}
  {bounds : ByteArray → Except ε LengthBounds}

/-- Bytes that, read alone, are one successful chunk, at the bounds of its context bytes. -/
def SuccessPart (maxPayloadSize : UInt64) (contextBytes : Nat)
    (bounds : ByteArray → Except ε LengthBounds) (p : List UInt8) (c : ResponseChunk) :
    Prop :=
  c.code = .success ∧ ∃ typeBounds, bounds c.context = .ok typeBounds ∧
    decodeResponseChunk maxPayloadSize contextBytes typeBounds.minLength typeBounds.maxLength
      ⟨p.toArray⟩ = .ok c

/-- The byte of a success reads as a success. -/
private theorem ofByte_success_toByte :
    ResponseCode.ofByte ResponseCode.success.toByte = .success := by
  decide

/-- A successful chunk that decodes alone reads after its code, and leaves the bytes after it. -/
private theorem readSuccessChunk_append_of_successPart {p : List UInt8} {c : ResponseChunk}
    (h : SuccessPart maxPayloadSize contextBytes bounds (ResponseCode.success.toByte :: p) c)
    (more : List UInt8) :
    readSuccessChunk lift maxPayloadSize contextBytes bounds (p ++ more) = .ok (c, more) := by
  obtain ⟨hcode, typeBounds, hb, hd⟩ := h
  obtain ⟨-, hctx, q, hq, hdq⟩ := decodeResponseChunk_eq_ok_iff.mp hd
  obtain ⟨code, context, payload⟩ := c
  simp only at hcode hctx hq hdq hb
  subst hcode
  simp only [ite_true] at hctx hdq
  have hp := readPayload_append_of_decodePayload hdq more
  -- The bytes after the code are the context bytes, then the payload.
  have hbytes : p = context.data.toList ++ q.data.toList := by
    have := congrArg (fun a : ByteArray => a.data.toList) hq
    simpa [ByteArray.data_append] using this
  subst hbytes
  have hlen : context.data.toList.length = contextBytes := by rw [Array.length_toList]; exact hctx
  have hnot : ¬ (context.data.toList ++ (q.data.toList ++ more)).length < contextBytes := by
    simp only [List.length_append, hlen]
    omega
  rw [List.append_assoc]
  simp only [readSuccessChunk, hnot, ite_false, List.drop_left' hlen, List.take_left' hlen,
    byteArray_mk_toArray_toList, hb, hp, bind, Except.bind, Except.mapError, pure, Except.pure]

/-- The reader reads a successful chunk after its code exactly when its bytes decode alone.

They decode at the bounds that the context bytes select, and the rest of the stream follows. -/
theorem readSuccessChunk_eq_ok_iff {l rest : List UInt8} {c : ResponseChunk} :
    readSuccessChunk lift maxPayloadSize contextBytes bounds l = .ok (c, rest) ↔
      ∃ p, l = p ++ rest ∧
        SuccessPart maxPayloadSize contextBytes bounds (ResponseCode.success.toByte :: p) c := by
  constructor
  · intro h
    simp only [readSuccessChunk] at h
    by_cases hlt : l.length < contextBytes
    · simp [hlt, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    cases hbd : bounds ⟨(l.take contextBytes).toArray⟩ with
    | error e => simp [hlt, hbd, bind, Except.bind] at h
    | ok typeBounds =>
      cases hp : readPayload maxPayloadSize typeBounds.minLength typeBounds.maxLength
          (l.drop contextBytes) with
      | error e => simp [hlt, hbd, hp, bind, Except.bind, Except.mapError] at h
      | ok r =>
        obtain ⟨payload, after⟩ := r
        simp only [hlt, hbd, hp, ite_false, bind, Except.bind, Except.mapError, pure,
          Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨q, hq, hd⟩ := readPayload_eq_ok_iff.mp hp
        have htake : (l.take contextBytes).length = contextBytes := by
          simp only [List.length_take]
          omega
        refine ⟨l.take contextBytes ++ q, ?_, rfl, typeBounds, hbd, ?_⟩
        · rw [List.append_assoc, ← hq, List.take_append_drop]
        · simp only [decodeResponseChunk, ofByte_success_toByte]
          have hnot : contextBytes ≤ min contextBytes l.length + q.length := by omega
          simp [hnot, List.drop_left' htake, List.take_left' htake, hd, bind, Except.bind,
            pure, Except.pure]
  · rintro ⟨p, rfl, hs⟩
    exact readSuccessChunk_append_of_successPart hs rest

end Chunk

/-! ## The stream reader -/

section Loop

variable {ε : Type} {lift : ReqRespError → ε} {maxPayloadSize : UInt64} {contextBytes : Nat}
  {bounds : ByteArray → Except ε LengthBounds}

/-- The loop returns the chunks read before it, then those it reads itself. -/
private theorem go_acc (left : Nat) (l : List UInt8) (read : List ResponseChunk) :
    readResponseStream.go lift maxPayloadSize contextBytes bounds left l read =
      { chunks := read.reverse ++
          (readResponseStream.go lift maxPayloadSize contextBytes bounds left l []).chunks
        stop :=
          (readResponseStream.go lift maxPayloadSize contextBytes bounds left l []).stop } := by
  induction left generalizing l read with
  | zero => cases l <;> simp [readResponseStream.go]
  | succ left ih =>
    match l with
    | [] => simp [readResponseStream.go]
    | b :: bs =>
      simp only [readResponseStream.go]
      split
      · split
        · simp
        · rw [ih _ (_ :: read), ih _ [_]]
          simp
      · simp

/-- The loop reads at most as many chunks as it has left. -/
private theorem length_go_le (left : Nat) (l : List UInt8) :
    (readResponseStream.go lift maxPayloadSize contextBytes bounds left l []).chunks.length ≤
      left := by
  induction left generalizing l with
  | zero => cases l <;> simp [readResponseStream.go]
  | succ left ih =>
    match l with
    | [] => simp [readResponseStream.go]
    | b :: bs =>
      simp only [readResponseStream.go]
      split
      · split
        · simp
        · rw [go_acc]
          simpa using ih _
      · simp

/-- Why the loop stopped, from the number of chunks it read and the bytes after them. -/
private def Stopped (lift : ReqRespError → ε) (maxPayloadSize : UInt64) (contextBytes : Nat)
    (bounds : ByteArray → Except ε LengthBounds) (left count : Nat) (tail : List UInt8) :
    StreamEnd ε → Prop
  | .endOfStream => tail = []
  | .requestedCount => count = left ∧ tail ≠ []
  | .invalidChunk e => count < left ∧ ∃ b rest, tail = b :: rest ∧
    ResponseCode.ofByte b = .success ∧
    readSuccessChunk lift maxPayloadSize contextBytes bounds rest = .error e
  | .errorCode code message => count < left ∧ code ≠ .success ∧ ∃ b rest, tail = b :: rest ∧
    ResponseCode.ofByte b = code ∧
    message = (readPayload maxPayloadSize 0 MAX_ERROR_MESSAGE_SIZE rest).map (·.1)

/-- One more chunk read, with one more left, keeps the reason. -/
private theorem stopped_succ {left count : Nat} {tail : List UInt8} {s : StreamEnd ε}
    (h : Stopped lift maxPayloadSize contextBytes bounds left count tail s) :
    Stopped lift maxPayloadSize contextBytes bounds (left + 1) (count + 1) tail s := by
  cases s <;> simp only [Stopped] at h ⊢ <;> first | exact h | exact ⟨by omega, h.2⟩

/-- The loop, from no chunk read, reads a run of successful chunks, then stops for a reason. -/
private theorem go_spec (left : Nat) (l : List UInt8) :
    ∃ parts tail, l = parts.flatten ++ tail ∧
      List.Forall₂ (SuccessPart maxPayloadSize contextBytes bounds) parts
        (readResponseStream.go lift maxPayloadSize contextBytes bounds left l []).chunks ∧
      Stopped lift maxPayloadSize contextBytes bounds left
        (readResponseStream.go lift maxPayloadSize contextBytes bounds left l []).chunks.length
        tail (readResponseStream.go lift maxPayloadSize contextBytes bounds left l []).stop := by
  induction left generalizing l with
  | zero =>
    cases l with
    | nil => exact ⟨[], [], rfl, by simp [readResponseStream.go], by simp [readResponseStream.go,
        Stopped]⟩
    | cons b bs => exact ⟨[], b :: bs, rfl, by simp [readResponseStream.go],
        by simp [readResponseStream.go, Stopped]⟩
  | succ left ih =>
    match l with
    | [] => exact ⟨[], [], rfl, by simp [readResponseStream.go], by simp [readResponseStream.go,
        Stopped]⟩
    | b :: bs =>
      by_cases hs : ResponseCode.ofByte b = .success
      · cases hr : readSuccessChunk lift maxPayloadSize contextBytes bounds bs with
        | error e =>
          refine ⟨[], b :: bs, rfl, ?_, ?_⟩
          · simp [readResponseStream.go, hs, hr]
          · simp [readResponseStream.go, hs, hr, Stopped]
        | ok cr =>
          obtain ⟨chunk, rest⟩ := cr
          have hgo : readResponseStream.go lift maxPayloadSize contextBytes bounds (left + 1)
              (b :: bs) [] =
              readResponseStream.go lift maxPayloadSize contextBytes bounds left rest [chunk] := by
            simp [readResponseStream.go, hs, hr]
          rw [hgo, go_acc]
          obtain ⟨parts, tail, hl, hf, hstop⟩ := ih rest
          obtain ⟨p, hp, hsp⟩ := readSuccessChunk_eq_ok_iff.mp hr
          -- The code byte of a success is the byte of that code.
          have hb : b = ResponseCode.success.toByte := by rw [← toByte_ofByte b, hs]
          refine ⟨(b :: p) :: parts, tail, by rw [hp, hl]; simp, ?_, ?_⟩
          · exact List.Forall₂.cons (by rw [hb]; exact hsp) hf
          · simpa using stopped_succ hstop
      · refine ⟨[], b :: bs, rfl, ?_, ?_⟩
        · simp [readResponseStream.go, hs]
        · simp [readResponseStream.go, hs, Stopped]

/-- The loop reads a run of successful chunks one after the other, then goes on after them. -/
private theorem go_flatten {parts : List (List UInt8)} {chunks : List ResponseChunk}
    (h : List.Forall₂ (SuccessPart maxPayloadSize contextBytes bounds) parts chunks)
    {left : Nat} (hlen : chunks.length ≤ left) (tail : List UInt8) (read : List ResponseChunk) :
    readResponseStream.go lift maxPayloadSize contextBytes bounds left (parts.flatten ++ tail)
        read =
      readResponseStream.go lift maxPayloadSize contextBytes bounds (left - chunks.length) tail
        (chunks.reverse ++ read) := by
  induction h generalizing left read with
  | nil => simp
  | @cons p c ps cs hpc _ ih =>
    obtain ⟨left, rfl⟩ : ∃ k, left = k + 1 := ⟨left - 1, by simp at hlen; omega⟩
    -- A chunk that decodes starts with its code, so the stream is not empty.
    have hcode := hpc.1
    obtain ⟨_, _, hd⟩ := hpc.2
    obtain ⟨hc, -, q, hq, -⟩ := decodeResponseChunk_eq_ok_iff.mp hd
    have hcons : p = c.code.toByte :: (c.context.data.toList ++ q.data.toList) := by
      have := congrArg (fun a : ByteArray => a.data.toList) hq
      simpa [ByteArray.data_append] using this
    rw [hcode] at hc hcons
    subst hcons
    have hread := readSuccessChunk_append_of_successPart (lift := lift) hpc (ps.flatten ++ tail)
    rw [List.flatten_cons, List.append_assoc]
    simp only [List.cons_append] at hread ⊢
    simp only [readResponseStream.go, hc, ite_true, hread]
    rw [ih (by simp at hlen; omega)]
    simp

/-- The bytes of a stream, as a list, are those of the stream rebuilt from them. -/
private theorem stream_eq {bs : ByteArray} {l : List UInt8} (h : bs.data.toList = l) :
    bs = ⟨l.toArray⟩ := by
  rw [← h, byteArray_mk_toArray_toList]

/-- Every read is a run of successful chunks that each decode alone, then the bytes after them.

At the end of the stream no byte follows them. -/
theorem exists_parts_readResponseStream (maxChunks : Nat) (bs : ByteArray) :
    ∃ parts tail, bs.data.toList = parts.flatten ++ tail ∧
      List.Forall₂ (SuccessPart maxPayloadSize contextBytes bounds) parts
        (readResponseStream lift maxPayloadSize contextBytes bounds maxChunks bs).chunks ∧
      ((readResponseStream lift maxPayloadSize contextBytes bounds maxChunks bs).stop =
        .endOfStream → tail = []) := by
  obtain ⟨parts, tail, hl, hf, hs⟩ := go_spec (lift := lift) (maxPayloadSize := maxPayloadSize)
    (contextBytes := contextBytes) (bounds := bounds) maxChunks bs.data.toList
  refine ⟨parts, tail, hl, hf, fun h => ?_⟩
  simp only [readResponseStream] at h
  rw [h] at hs
  exact hs

/-- Every chunk read is a success: the reader stops at an error code without a chunk. -/
theorem code_eq_success_of_mem_readResponseStream {maxChunks : Nat} {bs : ByteArray}
    {c : ResponseChunk}
    (h : c ∈ (readResponseStream lift maxPayloadSize contextBytes bounds maxChunks bs).chunks) :
    c.code = .success := by
  obtain ⟨parts, -, -, hf, -⟩ := exists_parts_readResponseStream (lift := lift)
    (maxPayloadSize := maxPayloadSize) (contextBytes := contextBytes) (bounds := bounds)
    maxChunks bs
  -- Each chunk is matched by a part that reads alone as a success.
  generalize (readResponseStream lift maxPayloadSize contextBytes bounds maxChunks bs).chunks = cs
    at hf h
  induction hf with
  | nil => simp at h
  | cons hpc _ ih =>
    rcases List.mem_cons.mp h with rfl | hm
    · exact hpc.1
    · exact ih hm

/-- No read returns more chunks than the requester asked for. -/
theorem length_readResponseStream_le (maxChunks : Nat) (bs : ByteArray) :
    (readResponseStream lift maxPayloadSize contextBytes bounds maxChunks bs).chunks.length ≤
      maxChunks :=
  length_go_le maxChunks bs.data.toList

/-- The reader stops at the end of the stream exactly when the stream is a run of chunks.

Each is a success that decodes alone, and the requester asked for at least that many. -/
theorem readResponseStream_eq_endOfStream_iff {maxChunks : Nat} {bs : ByteArray}
    {chunks : List ResponseChunk} :
    readResponseStream lift maxPayloadSize contextBytes bounds maxChunks bs =
        { chunks, stop := .endOfStream } ↔
      chunks.length ≤ maxChunks ∧ ∃ parts, bs.data.toList = parts.flatten ∧
        List.Forall₂ (SuccessPart maxPayloadSize contextBytes bounds) parts chunks := by
  constructor
  · intro h
    obtain ⟨parts, tail, hl, hf, hs⟩ := go_spec (lift := lift) (maxPayloadSize := maxPayloadSize)
      (contextBytes := contextBytes) (bounds := bounds) maxChunks bs.data.toList
    have hlen := length_go_le (lift := lift) (maxPayloadSize := maxPayloadSize)
      (contextBytes := contextBytes) (bounds := bounds) maxChunks bs.data.toList
    simp only [readResponseStream] at h
    rw [h] at hf hs hlen
    simp only [Stopped] at hs
    subst hs
    exact ⟨hlen, parts, by simpa using hl, hf⟩
  · rintro ⟨hlen, parts, hl, hf⟩
    simp only [readResponseStream, hl]
    rw [← List.append_nil parts.flatten, go_flatten hf hlen]
    simp [readResponseStream.go]

/-- The reader stops at the requested count exactly when it read that many chunks.

They form a run of successes that each decode alone, and bytes remain after them. -/
theorem readResponseStream_eq_requestedCount_iff {maxChunks : Nat} {bs : ByteArray}
    {chunks : List ResponseChunk} :
    readResponseStream lift maxPayloadSize contextBytes bounds maxChunks bs =
        { chunks, stop := .requestedCount } ↔
      chunks.length = maxChunks ∧ ∃ parts tail, bs.data.toList = parts.flatten ++ tail ∧
        tail ≠ [] ∧ List.Forall₂ (SuccessPart maxPayloadSize contextBytes bounds) parts chunks := by
  constructor
  · intro h
    obtain ⟨parts, tail, hl, hf, hs⟩ := go_spec (lift := lift) (maxPayloadSize := maxPayloadSize)
      (contextBytes := contextBytes) (bounds := bounds) maxChunks bs.data.toList
    simp only [readResponseStream] at h
    rw [h] at hf hs
    simp only [Stopped] at hs
    exact ⟨hs.1, parts, tail, hl, hs.2, hf⟩
  · rintro ⟨hlen, parts, tail, hl, htail, hf⟩
    simp only [readResponseStream, hl]
    rw [go_flatten hf (Nat.le_of_eq hlen), hlen, Nat.sub_self]
    obtain ⟨b, rest, rfl⟩ := List.exists_cons_of_ne_nil htail
    simp [readResponseStream.go]

/-- The reader stops at an invalid chunk exactly when a success that fails to read follows a run. -/
theorem readResponseStream_eq_invalidChunk_iff {maxChunks : Nat} {bs : ByteArray}
    {chunks : List ResponseChunk} {e : ε} :
    -- The reader returns these chunks and stops at an invalid chunk with this error.
    readResponseStream lift maxPayloadSize contextBytes bounds maxChunks bs =
        { chunks, stop := .invalidChunk e } ↔
      -- The requester asked for more chunks than the run holds.
      chunks.length < maxChunks ∧
      -- The bytes split into the run, a code byte and the rest.
      ∃ parts b rest, bs.data.toList = parts.flatten ++ b :: rest ∧
        -- Each part of the run decodes alone as its success chunk.
        List.Forall₂ (SuccessPart maxPayloadSize contextBytes bounds) parts chunks ∧
        -- The code byte is a success.
        ResponseCode.ofByte b = .success ∧
        -- The chunk after the code byte fails to read with this error.
        readSuccessChunk lift maxPayloadSize contextBytes bounds rest = .error e := by
  constructor
  · intro h
    obtain ⟨parts, tail, hl, hf, hs⟩ := go_spec (lift := lift) (maxPayloadSize := maxPayloadSize)
      (contextBytes := contextBytes) (bounds := bounds) maxChunks bs.data.toList
    simp only [readResponseStream] at h
    rw [h] at hf hs
    simp only [Stopped] at hs
    obtain ⟨hlen, b, rest, rfl, hb, he⟩ := hs
    exact ⟨hlen, parts, b, rest, hl, hf, hb, he⟩
  · rintro ⟨hlen, parts, b, rest, hl, hf, hb, he⟩
    simp only [readResponseStream, hl]
    rw [go_flatten hf (Nat.le_of_lt hlen)]
    obtain ⟨k, hk⟩ : ∃ k, maxChunks - chunks.length = k + 1 := ⟨maxChunks - chunks.length - 1,
      by omega⟩
    rw [hk]
    simp [readResponseStream.go, hb, he]

/-- The reader stops at an error code exactly when a chunk with that code follows a run. -/
theorem readResponseStream_eq_errorCode_iff {maxChunks : Nat} {bs : ByteArray}
    {chunks : List ResponseChunk} {code : ResponseCode}
    {message : Except ReqRespError ByteArray} :
    -- The reader returns these chunks and stops at this code with this message.
    readResponseStream lift maxPayloadSize contextBytes bounds maxChunks bs =
        { chunks, stop := .errorCode code message } ↔
      -- The requester asked for more chunks than the run holds.
      chunks.length < maxChunks ∧
      -- The code is not a success.
      code ≠ .success ∧
      -- The bytes split into the run, a code byte and the rest.
      ∃ parts b rest, bs.data.toList = parts.flatten ++ b :: rest ∧
        -- Each part of the run decodes alone as its success chunk.
        List.Forall₂ (SuccessPart maxPayloadSize contextBytes bounds) parts chunks ∧
        -- The code byte reads as the code.
        ResponseCode.ofByte b = code ∧
        -- The message is the error message read from the rest, or why it fails validation.
        message = (readPayload maxPayloadSize 0 MAX_ERROR_MESSAGE_SIZE rest).map (·.1) := by
  constructor
  · intro h
    obtain ⟨parts, tail, hl, hf, hs⟩ := go_spec (lift := lift) (maxPayloadSize := maxPayloadSize)
      (contextBytes := contextBytes) (bounds := bounds) maxChunks bs.data.toList
    simp only [readResponseStream] at h
    rw [h] at hf hs
    simp only [Stopped] at hs
    obtain ⟨hlen, hcode, b, rest, rfl, hb, hm⟩ := hs
    exact ⟨hlen, hcode, parts, b, rest, hl, hf, hb, hm⟩
  · rintro ⟨hlen, hcode, parts, b, rest, hl, hf, rfl, rfl⟩
    simp only [readResponseStream, hl]
    rw [go_flatten hf (Nat.le_of_lt hlen)]
    obtain ⟨k, hk⟩ : ∃ k, maxChunks - chunks.length = k + 1 := ⟨maxChunks - chunks.length - 1,
      by omega⟩
    rw [hk]
    simp [readResponseStream.go, hcode]

end Loop

/-! ## Chunks of the encoder -/

/-- Successful chunks of the encoder, one after the other, read back as those chunks. -/
theorem readResponseStream_encodeResponseChunk {ε : Type} {lift : ReqRespError → ε}
    {maxPayloadSize : UInt64} {contextBytes : Nat}
    {bounds : ByteArray → Except ε LengthBounds} {maxChunks : Nat} {cs : List ResponseChunk}
    -- The cap fits in 63 bits.
    (hcap : maxPayloadSize.toNat < 2 ^ 63)
    -- Each chunk is a success.
    (hc : ∀ c ∈ cs, c.code = .success ∧
      -- Its context bytes have the length of the method.
      c.context.size = contextBytes ∧
      -- Its payload fits the cap.
      c.payload.size ≤ maxPayloadSize.toNat ∧
      -- Its context bytes select bounds.
      ∃ typeBounds, bounds c.context = .ok typeBounds ∧
        -- Its payload fits those bounds.
        typeBounds.minLength.toNat ≤ c.payload.size ∧
          c.payload.size ≤ typeBounds.maxLength.toNat)
    -- The requester asked for at least that many chunks.
    (hlen : cs.length ≤ maxChunks) :
    -- The reader returns the chunks and stops at the end of the stream.
    readResponseStream lift maxPayloadSize contextBytes bounds maxChunks
        ⟨(cs.flatMap fun c => (encodeResponseChunk c).data.toList).toArray⟩ =
      { chunks := cs, stop := .endOfStream } := by
  refine readResponseStream_eq_endOfStream_iff.mpr
    ⟨hlen, cs.map fun c => (encodeResponseChunk c).data.toList, by simp [List.flatMap], ?_⟩
  rw [List.forall₂_map_left_iff]
  refine List.forall₂_same.mpr fun c hm => ?_
  obtain ⟨hs, hctx, hp, typeBounds, hb, hmin, hty⟩ := hc c hm
  refine ⟨hs, typeBounds, hb, ?_⟩
  rw [byteArray_mk_toArray_toList]
  exact decodeResponseChunk_encodeResponseChunk hcap (by rw [hs]; rfl) (by simp [hs, hctx]) hp
    (by simpa [hs] using hty) (fun _ => hmin)

/-- The error chunk of an invalid request reads back at the requester as its code and message.

The requester stops at that code, with no chunk, if it asked for at least one chunk. -/
theorem readResponseStream_encodeResponseChunk_invalidRequestChunk {ε : Type}
    {lift : ReqRespError → ε} {maxPayloadSize : UInt64} {contextBytes : Nat}
    {bounds : ByteArray → Except ε LengthBounds} {maxChunks : Nat}
    (hmax : 0 < maxChunks) :
    readResponseStream lift maxPayloadSize contextBytes bounds maxChunks
        (encodeResponseChunk invalidRequestChunk) =
      { chunks := [], stop := .errorCode .invalidRequest (.ok ByteArray.empty) } := by
  obtain ⟨k, rfl⟩ : ∃ k, maxChunks = k + 1 := ⟨maxChunks - 1, by omega⟩
  simp [readResponseStream, readResponseStream.go, encodeResponseChunk, invalidRequestChunk,
    readPayload, readPayloadHeader, encodePayload, ByteArray.data_append, split_encode,
    decode_encode, ResponseCode.toByte, ResponseCode.ofByte]
  -- The empty message declares length 0, which no upper bound refuses.
  have hn : ¬ (min MAX_ERROR_MESSAGE_SIZE maxPayloadSize < 0) := UInt64.not_lt_zero
  simp [hn, Except.mapError, bind, Except.bind, maxCompressedLen]
  rfl

/-! ## The responding side -/

/-- With bounds, a request gives its SSZ bytes exactly when its payload decodes alone. -/
theorem handleRequest_some_eq_payload_iff {maxPayloadSize : UInt64} {typeBounds : LengthBounds}
    {bs d : ByteArray} :
    handleRequest maxPayloadSize (some typeBounds) bs = .payload d ↔
      decodePayload maxPayloadSize typeBounds.minLength typeBounds.maxLength bs = .ok d := by
  cases h : decodePayload maxPayloadSize typeBounds.minLength typeBounds.maxLength bs <;>
    simp [handleRequest, h]

/-- Without request content, only the empty request gives a payload, and that payload is empty.

Any byte makes the request invalid. -/
theorem handleRequest_none_eq_payload_iff {maxPayloadSize : UInt64} {bs d : ByteArray} :
    handleRequest maxPayloadSize none bs = .payload d ↔
      bs = ByteArray.empty ∧ d = ByteArray.empty := by
  by_cases h : bs = ByteArray.empty <;> simp [handleRequest, h, eq_comm]

end EthLib.Networking.Proofs.ReqResp.Stream
