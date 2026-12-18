module

public import EthLib.Networking.ReqResp.Encoding
public import EthLib.Networking.Proofs.Encoding.Varint
public import EthLib.Networking.Proofs.Snappy.Frame
public import EthLib.Networking.Proofs.Snappy.FrameEncode
public import EthLib.Networking.Proofs.Snappy.Read
import EthLib.Base.Except
import EthLib.Base.Proofs.CodeInjective
import EthLib.Base.Proofs.Bytes

/-!
# `Networking.Proofs.ReqResp.Encoding`

Properties of the `ssz_snappy` encoding of requests and responses.
-/

@[expose] public section

namespace EthLib.Networking.Proofs.ReqResp.Encoding

open EthLib.Networking.ReqResp
open EthLib.Networking.Encoding.Varint
open EthLib.Networking.Proofs.Encoding.Varint
open EthLib.Networking.Proofs
open EthLib.Networking.Proofs.Snappy.Read
open EthLib.Base (byteArray_mk_toArray_toList)

/-! ## The bound on the compressed size -/

/-- Below 2^63, the bound `32 + n + n / 6` does not overflow. -/
theorem maxCompressedLen_eq {n : UInt64} (h : n.toNat < 2 ^ 63) :
    ∃ b, maxCompressedLen n = .ok b ∧ b.toNat = 32 + n.toNat + n.toNat / 6 := by
  have hadd : (32 + n).toNat = 32 + n.toNat := by
    rw [UInt64.toNat_add]; simp; omega
  have hsum : (32 + n + n / 6).toNat = 32 + n.toNat + n.toNat / 6 := by
    rw [UInt64.toNat_add, hadd, UInt64.toNat_div]; simp; omega
  refine ⟨32 + n + n / 6, ?_, hsum⟩
  simp only [maxCompressedLen, Base.Uint64.addChecked, Base.Uint64.divChecked, bind,
    Except.bind]
  rw [ite_eq_left (by simp; omega)]
  dsimp only
  rw [ite_eq_right (by decide)]
  dsimp only
  rw [ite_eq_left (by rw [hadd, UInt64.toNat_div]; simp; omega)]

/-! ## The header of a payload -/

/-- The header reads exactly when its length prefix decodes to a length within the bounds.

It returns that length, the bound on the compressed bytes for it, and the bytes after the prefix.
-/
theorem readPayloadHeader_eq_ok_iff {maxPayloadSize declared b : UInt64} {typeBounds : LengthBounds}
    {bs rest : List UInt8} :
    readPayloadHeader maxPayloadSize typeBounds bs =
        .ok { declaredLength := declared, maxCompressedLength := b, afterPrefix := rest } ↔
      decode (split bs).1 = .ok declared ∧ declared ≤ min typeBounds.maxLength maxPayloadSize ∧
        typeBounds.minLength ≤ declared ∧ maxCompressedLen declared = .ok b ∧ rest = (split
          bs).2 := by
  unfold readPayloadHeader
  generalize split bs = sp
  obtain ⟨header, R⟩ := sp
  cases hv : decode header with
  | error e => simp [hv, bind, Except.bind, Except.mapError]
  | ok v =>
    by_cases h1 : min typeBounds.maxLength maxPayloadSize < v
    · simp [hv, h1, bind, Except.bind, Except.mapError, throw, throwThe, MonadExceptOf.throw]
      rintro rfl
      exact fun h => absurd h1 (UInt64.not_lt.mpr h)
    by_cases h2 : v < typeBounds.minLength
    · simp [hv, h1, h2, bind, Except.bind, Except.mapError, throw, throwThe, MonadExceptOf.throw]
      rintro rfl - h
      exact absurd h2 (UInt64.not_lt.mpr h)
    cases hm : maxCompressedLen v with
    | error e =>
      simp [hv, h1, h2, hm, bind, Except.bind, Except.mapError]
      rintro rfl
      simp [hm]
    | ok b' =>
      simp only [hv, h1, h2, hm, bind, Except.bind, Except.mapError, pure, Except.pure, ite_false,
        Except.ok.injEq, PayloadHeader.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl, rfl⟩
        exact ⟨rfl, UInt64.not_lt.mp h1, UInt64.not_lt.mp h2, hm, rfl⟩
      · rintro ⟨h, -, -, hb, rfl⟩
        cases h
        rw [hm] at hb
        cases hb
        exact ⟨rfl, rfl, rfl⟩

/-! ## What a decoded payload satisfies -/

/-- A payload that decodes has its declared length, and that length is within both bounds.

It is also at least the smallest encoding of the type.

The compressed bytes after the prefix are within the bound for that length.

The reader reads all of them, its output is the payload, and no byte is left after it. -/
theorem decodePayload_ok {maxPayloadSize : UInt64} {typeBounds : LengthBounds} {bs d : ByteArray}
    (h : decodePayload maxPayloadSize typeBounds bs = .ok d) :
    ∃ declared b, decode (split bs.data.toList).1 = .ok declared ∧
      d.size = declared.toNat ∧ declared ≤ typeBounds.maxLength ∧ declared ≤ maxPayloadSize ∧
      typeBounds.minLength ≤ declared ∧ maxCompressedLen declared = .ok b ∧
      (split bs.data.toList).2.length ≤ b.toNat ∧
      Snappy.readFrames declared.toNat (split bs.data.toList).2 = .ok (d, []) := by
  simp only [decodePayload] at h
  obtain ⟨⟨declared, b, rest⟩, hh, h⟩ := EthLib.Base.bind_ok_iff.mp h
  obtain ⟨hv, hle, hmin, hb, rfl⟩ := readPayloadHeader_eq_ok_iff.mp hh
  obtain ⟨hty, hcap⟩ := Std.le_min_iff.mp hle
  dsimp only at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  rename_i hc
  cases hf : Snappy.readFrames declared.toNat (split bs.data.toList).2 with
  | error e => simp [hf, bind, Except.bind, Except.mapError] at h
  | ok r =>
    obtain ⟨data, trailing⟩ := r
    simp only [hf, bind, Except.bind, Except.mapError] at h
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    rename_i hsz
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    rename_i htr
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp only [ne_eq, Decidable.not_not] at hsz htr
    subst htr
    exact ⟨declared, b, hv, hsz, hty, hcap, hmin, hb, Nat.not_lt.mp hc, hf⟩

/-- The decoder accepts exactly the encoding of a length within the bounds, then compressed bytes.

The length is at most the smaller of the largest encoding and the cap, and at least the smallest.

The compressed bytes are within the bound for that length.

The reader reads all of them, its output is the payload, and no byte is left after it.

A cap below 2^63 keeps the bound on the compressed bytes within 64 bits.
-/
theorem decodePayload_eq_ok_iff {maxPayloadSize : UInt64} {typeBounds : LengthBounds}
    {bs d : ByteArray}
    -- The payload cap is below `2^63`.
    (hcap : maxPayloadSize.toNat < 2 ^ 63) :
    -- The decoder gives `d` exactly when:
    decodePayload maxPayloadSize typeBounds bs = .ok d ↔
      -- the size of `d` is at most the maximum length and the cap,
      d.size ≤ (min typeBounds.maxLength maxPayloadSize).toNat ∧
      -- the size of `d` is at least the minimum length,
      typeBounds.minLength.toNat ≤ d.size ∧
      -- and the bytes are the encoded size, then compressed bytes `rest`,
      ∃ rest, bs.data.toList = encode (UInt64.ofNat d.size) ++ rest ∧
        -- within the bound on the compressed bytes for that size,
        rest.length ≤ 32 + d.size + d.size / 6 ∧
        -- that the frame reader reads in full to `d`.
        Snappy.readFrames d.size rest = .ok (d, []) := by
  constructor
  · intro h
    obtain ⟨declared, b, hv, hs, hty, hle, hmin, hb, hlen, hf⟩ := decodePayload_ok h
    have hdeclared : UInt64.ofNat d.size = declared := by rw [hs, UInt64.ofNat_toNat]
    -- The declared length is within the cap, so the compressed bound does not overflow.
    have hcap' := UInt64.le_iff_toNat_le.mp hle
    obtain ⟨b', hb', hbv⟩ := maxCompressedLen_eq (n := declared) (by omega)
    obtain rfl : b = b' := Except.ok.inj (hb.symm.trans hb')
    refine ⟨?_, ?_, (split bs.data.toList).2, ?_, ?_, by rwa [hs]⟩
    · rw [hs, UInt64.min_def]
      split
      · exact UInt64.le_iff_toNat_le.mp hty
      · exact hcap'
    · rw [hs]
      exact UInt64.le_iff_toNat_le.mp hmin
    · -- The prefix decodes to the declared length, so it is the encoding of that length.
      rw [hdeclared, encode_decode hv]
      exact (List.take_append_drop _ _).symm
    · rw [hs]
      omega
  · rintro ⟨hbound, hmin, rest, hbs, hlen, hf⟩
    -- The length is within the cap, so 64 bits hold it and its bound on the compressed bytes.
    have hle : (min typeBounds.maxLength maxPayloadSize).toNat ≤ maxPayloadSize.toNat := by
      rw [UInt64.min_def]
      split
      · rename_i hle
        exact UInt64.le_iff_toNat_le.mp hle
      · exact Nat.le_refl _
    have hs : (UInt64.ofNat d.size).toNat = d.size :=
      UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)
    obtain ⟨b, hb, hbv⟩ := maxCompressedLen_eq (n := UInt64.ofNat d.size) (by omega)
    rw [hs] at hbv
    have hgt : UInt64.ofNat d.size ≤ min typeBounds.maxLength maxPayloadSize := by
      rw [UInt64.le_iff_toNat_le, hs]
      omega
    have hlt : typeBounds.minLength ≤ UInt64.ofNat d.size := by
      rw [UInt64.le_iff_toNat_le, hs]
      omega
    -- The header reads the length, its bound on the compressed bytes, and the bytes after it.
    have hh := readPayloadHeader_eq_ok_iff (bs := encode (UInt64.ofNat d.size) ++ rest)
      (rest := rest) (maxPayloadSize := maxPayloadSize) (typeBounds := typeBounds) |>.mpr
        ⟨by rw [split_encode, decode_encode], hgt, hlt, hb,
        by rw [split_encode]⟩
    have hc : ¬ b.toNat < rest.length := by omega
    have hsize : ¬ d.size ≠ (UInt64.ofNat d.size).toNat := by
      rw [hs]
      exact fun h => h rfl
    rw [← hs] at hf
    simp only [decodePayload, hbs, hh, hf, bind, Except.bind, Except.mapError, hc, hsize,
      ite_false, pure, Except.pure, ne_eq, not_true_eq_false]

/-! ## Bytes after a payload -/

/-- A payload that decodes stops at its last chunk, so any byte after it makes the message invalid.

This holds even for chunks that add no bytes, such as padding or a second stream identifier. -/
theorem decodePayload_append_ne_ok {maxPayloadSize : UInt64} {typeBounds : LengthBounds}
    {bs extra d : ByteArray} (hcap : maxPayloadSize.toNat < 2 ^ 63)
    (h : decodePayload maxPayloadSize typeBounds bs = .ok d) (hextra : extra.size ≠ 0)
    (d' : ByteArray) : decodePayload maxPayloadSize typeBounds (bs ++ extra) ≠ .ok d' := by
  intro h'
  obtain ⟨hbound, -, rest, hbs, -, hf⟩ := (decodePayload_eq_ok_iff hcap).mp h
  obtain ⟨hbound', -, rest', hbs', -, hf'⟩ := (decodePayload_eq_ok_iff hcap).mp h'
  -- Both messages start with the same length prefix, so they declare the same length.
  have hcat : (bs ++ extra).data.toList = bs.data.toList ++ extra.data.toList := by
    simp [ByteArray.data_append]
  rw [hcat, hbs, List.append_assoc] at hbs'
  have hsplit := congrArg split hbs'
  rw [split_encode, split_encode] at hsplit
  obtain ⟨henc, hrest⟩ := Prod.mk.inj hsplit
  have hof : UInt64.ofNat d.size = UInt64.ofNat d'.size := by
    simpa [decode_encode] using congrArg decode henc
  have hmax : (min typeBounds.maxLength maxPayloadSize).toNat < 2 ^ 64 :=
      (min typeBounds.maxLength _).toNat_lt
  have hsize : d'.size = d.size := by
    have := congrArg UInt64.toNat hof
    rwa [UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega),
      UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega), eq_comm] at this
  -- The reader stops where the first message ends, and leaves the extra bytes.
  rw [hsize, ← hrest, readFrames_append hf (Nat.le_refl _)] at hf'
  obtain ⟨-, hnil⟩ := Prod.mk.inj (Except.ok.inj hf')
  apply hextra
  have hlen := congrArg List.length hnil
  rwa [Array.length_toList] at hlen

/-- A payload with more compressed bytes than the bound for its declared length is rejected. -/
theorem decodePayload_compressedTooLong
    -- The payload cap, the type bounds, the declared length and the bound `b` are any.
    {maxPayloadSize declared b : UInt64} {typeBounds : LengthBounds}
    -- `bs` is the encoded payload, a varint prefix and then the compressed bytes.
    {bs : ByteArray}
    -- The varint prefix of the bytes decodes to the declared length.
    (hv : decode (split bs.data.toList).1 = .ok declared)
    -- The declared length is at most the type bound and at most the payload cap.
    (hle : declared ≤ min typeBounds.maxLength maxPayloadSize)
    -- The declared length is at least the smallest encoding of the type.
    (hmin : typeBounds.minLength ≤ declared)
    -- The bound on the compressed size of the declared length is `b`.
    (hb : maxCompressedLen declared = .ok b)
    -- More than `b` bytes follow the prefix.
    (hlong : b.toNat < (split bs.data.toList).2.length) :
    -- The decoder rejects the payload as too long, with that count of bytes and the bound.
    decodePayload maxPayloadSize typeBounds bs =
      .error (.compressedTooLong (split bs.data.toList).2.length b.toNat) := by
  have hh := readPayloadHeader_eq_ok_iff.mpr ⟨hv, hle, hmin, hb, rfl⟩
  simp [decodePayload, hh, bind, Except.bind, hlong, throw, throwThe, MonadExceptOf.throw]

/-- A payload whose declared length is above either bound is rejected. -/
theorem decodePayload_lengthOutOfBounds
    {maxPayloadSize declared : UInt64} {typeBounds : LengthBounds}
    {bs : ByteArray} (hv : decode (split bs.data.toList).1 = .ok declared)
    (hgt : min typeBounds.maxLength maxPayloadSize < declared) :
    decodePayload maxPayloadSize typeBounds bs =
      .error (.lengthOutOfBounds declared (min typeBounds.maxLength maxPayloadSize)) := by
  simp only [decodePayload, readPayloadHeader]
  generalize split bs.data.toList = sp at hv ⊢
  obtain ⟨header, rest⟩ := sp
  simp [hv, bind, Except.bind, Except.mapError, hgt, throw, throwThe, MonadExceptOf.throw]

/-- A payload whose declared length is below the smallest encoding of its type is rejected.

The decoder checks the upper bounds first, so the length must pass them. -/
theorem decodePayload_lengthBelowMinimum
    {maxPayloadSize declared : UInt64} {typeBounds : LengthBounds}
    {bs : ByteArray} (hv : decode (split bs.data.toList).1 = .ok declared)
    (hle : declared ≤ min typeBounds.maxLength maxPayloadSize)
      (hlt : declared < typeBounds.minLength) :
    decodePayload maxPayloadSize typeBounds bs =
      .error (.lengthBelowMinimum declared typeBounds.minLength) := by
  simp only [decodePayload, readPayloadHeader]
  generalize split bs.data.toList = sp at hv ⊢
  obtain ⟨header, rest⟩ := sp
  simp [hv, bind, Except.bind, Except.mapError, UInt64.not_lt.mpr hle, hlt, throw, throwThe,
    MonadExceptOf.throw]

/-! ## The uncompressed encoder -/

/-- Uncompressed chunks add eight bytes to each block of up to 65536 bytes. -/
theorem length_encodeChunks_uncompressedChunk_le (data : List UInt8) (fuel : Nat) :
    (Snappy.encodeChunks Snappy.uncompressedChunk data fuel).length ≤
      data.length + 8 * ((data.length + 65535) / 65536) := by
  induction fuel generalizing data with
  | zero => cases data <;> simp [Snappy.encodeChunks]
  | succ fuel ih =>
    cases data with
    | nil => simp [Snappy.encodeChunks]
    | cons b bs =>
      have := ih ((b :: bs).drop Snappy.maxChunkLength)
      simp only [Snappy.encodeChunks, Snappy.uncompressedChunk, List.length_append,
        List.length_cons, Vector.length_toList, List.length_take, List.length_drop,
        Snappy.maxChunkLength] at this ⊢
      omega

/-- The uncompressed frames of `n` bytes fit in the bound `32 + n + n / 6`. -/
theorem size_encodeFramesUncompressed_le (d : ByteArray) :
    (Snappy.encodeFramesUncompressed d).size ≤ 32 + d.size + d.size / 6 := by
  have := length_encodeChunks_uncompressedChunk_le d.data.toList d.data.size
  simp only [Array.length_toList] at this
  simp only [Snappy.encodeFramesUncompressed, ByteArray.size, List.size_toArray, List.length_append,
    Snappy.streamIdentifier, List.length_cons, List.length_nil]
  omega

/-- A payload of the uncompressed encoder decodes back, when it fits the bounds. -/
theorem decodePayload_encodePayloadUncompressed {maxPayloadSize : UInt64}
    {typeBounds : LengthBounds}
    {d : ByteArray}
    (hcap : maxPayloadSize.toNat < 2 ^ 63) (hp : d.size ≤ maxPayloadSize.toNat)
    (ht : d.size ≤ typeBounds.maxLength.toNat)
    (hm : typeBounds.minLength.toNat ≤ d.size) :
    decodePayload maxPayloadSize typeBounds (encodePayloadUncompressed d) = .ok d := by
  refine (decodePayload_eq_ok_iff hcap).mpr
    ⟨?_, hm, (Snappy.encodeFramesUncompressed d).data.toList, ?_, ?_, ?_⟩
  · rw [UInt64.min_def]
    split <;> omega
  · simp [encodePayloadUncompressed]
  · rw [Array.length_toList]
    exact size_encodeFramesUncompressed_le d
  · exact readFrames_encodeFramesUncompressed d

/-- A payload of the encoder that compresses decodes back, when it fits the bounds. -/
theorem decodePayload_encodePayload {maxPayloadSize : UInt64} {typeBounds : LengthBounds}
    {d : ByteArray}
    (hcap : maxPayloadSize.toNat < 2 ^ 63) (hp : d.size ≤ maxPayloadSize.toNat)
    (ht : d.size ≤ typeBounds.maxLength.toNat)
    (hm : typeBounds.minLength.toNat ≤ d.size) :
    decodePayload maxPayloadSize typeBounds (encodePayload d) = .ok d := by
  refine (decodePayload_eq_ok_iff hcap).mpr
    ⟨?_, hm, (Snappy.encodeFrames d).data.toList, ?_, ?_, ?_⟩
  · rw [UInt64.min_def]
    split <;> omega
  · simp [encodePayload]
  · rw [Array.length_toList]
    exact Nat.le_trans (Snappy.FrameEncode.size_encodeFrames_le d)
      (size_encodeFramesUncompressed_le d)
  · exact readFrames_encodeFrames d

/-! ## Response codes and chunks -/

/-- Every byte reads back as itself through its response code. -/
theorem toByte_ofByte (b : UInt8) : (ResponseCode.ofByte b).toByte = b := by
  by_cases h0 : b = 0 <;> by_cases h1 : b = 1 <;> by_cases h2 : b = 2 <;>
    by_cases h3 : b = 3 <;> by_cases h4 : b < 128 <;>
    simp [ResponseCode.ofByte, ResponseCode.toByte, h0, h1, h2, h3, h4]

/-- Two bytes with one response code are one byte. -/
theorem ofByte_injective : Function.Injective ResponseCode.ofByte := fun a b h => by
  rw [← toByte_ofByte a, ← toByte_ofByte b, h]

/-- A response code reads back from its own byte exactly when its byte is in its range.

A reserved code needs a byte from 4 to 127, and a request-specific code a byte from 128.

The four named codes always read back. -/
theorem ofByte_toByte_eq_iff (c : ResponseCode) :
    ResponseCode.ofByte c.toByte = c ↔
      (∀ k, c = .reserved k → 4 ≤ k.toNat ∧ k.toNat < 128) ∧
        (∀ k, c = .requestSpecific k → 128 ≤ k.toNat) := by
  cases c with
  | reserved k | requestSpecific k =>
    have h0 : k = 0 ↔ k.toNat = 0 := by rw [← UInt8.toNat_inj]; rfl
    have h1 : k = 1 ↔ k.toNat = 1 := by rw [← UInt8.toNat_inj]; rfl
    have h2 : k = 2 ↔ k.toNat = 2 := by rw [← UInt8.toNat_inj]; rfl
    have h3 : k = 3 ↔ k.toNat = 3 := by rw [← UInt8.toNat_inj]; rfl
    simp only [ResponseCode.ofByte, ResponseCode.toByte, h0, h1, h2, h3, UInt8.lt_iff_toNat_lt]
    by_cases a : k.toNat = 0 <;> by_cases b : k.toNat = 1 <;> by_cases c : k.toNat = 2 <;>
      by_cases d : k.toNat = 3 <;> by_cases e : k.toNat < 128 <;> simp [a, b, c, d, e] <;> omega
  | _ => simp [ResponseCode.ofByte, ResponseCode.toByte]

/-- A code byte, the context bytes and payload bytes that decode back make a chunk that decodes. -/
private theorem decodeResponseChunk_append
    -- `contextBytes` is the count of context bytes of the method.
    {contextBytes : Nat}
    -- `maxPayloadSize` is the payload cap, and `typeBounds` holds the bounds of the type.
    {maxPayloadSize : UInt64} {typeBounds : LengthBounds}
    -- `c` is the chunk, and `p` holds the payload bytes.
    {c : ResponseChunk} {p : ByteArray}
    -- The code reads back from its byte, so a reserved or request-specific code is in its range.
    (hc : ResponseCode.ofByte c.code.toByte = c.code)
    -- A success carries the context bytes of the method, and an error carries none.
    (hctx : c.context.size = if c.code = .success then contextBytes else 0)
    -- `p` decodes to the payload, at the type bounds on a success, else at the error bounds.
    (hd : decodePayload maxPayloadSize
      { minLength := if c.code = .success then typeBounds.minLength else 0
        maxLength := if c.code = .success then typeBounds.maxLength else MAX_ERROR_MESSAGE_SIZE }
      p = .ok c.payload) :
    -- The code byte, the context bytes and the payload bytes decode to the chunk.
    decodeResponseChunk maxPayloadSize contextBytes typeBounds
      (⟨#[c.code.toByte]⟩ ++ c.context ++ p) = .ok c := by
  obtain ⟨code, context, payload⟩ := c
  simp only at hc hctx hd
  have hbytes : (⟨#[code.toByte]⟩ ++ context ++ p : ByteArray).data.toList =
      code.toByte :: (context.data.toList ++ p.data.toList) := by
    simp [ByteArray.data_append]
  simp only [decodeResponseChunk, hbytes, hc]
  by_cases hs : code = .success
  · subst hs
    simp only [ite_true] at hctx hd
    subst hctx
    have hlen : context.data.toList.length = context.size := Array.length_toList
    rw [List.drop_left' hlen, List.take_left' hlen, byteArray_mk_toArray_toList,
      byteArray_mk_toArray_toList]
    simp [hlen, hd, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  · simp only [hs, ite_false] at hctx hd
    have hctx' : context = ByteArray.empty := by
      obtain ⟨⟨l⟩⟩ := context
      cases l with
      | nil => rfl
      | cons _ _ => simp [ByteArray.size] at hctx
    subst hctx'
    rw [show ByteArray.empty.data.toList = [] from rfl, List.nil_append,
      byteArray_mk_toArray_toList]
    cases code with
    | success => contradiction
    | _ => simp [hd, bind, Except.bind, pure, Except.pure]

/-- A response chunk of the uncompressed encoder decodes back. -/
theorem decodeResponseChunk_encodeResponseChunkUncompressed
    -- `contextBytes` is the count of context bytes of the method.
    {contextBytes : Nat}
    -- The payload cap, the bounds of the message type and the chunk `c` are any.
    {maxPayloadSize : UInt64} {typeBounds : LengthBounds} {c : ResponseChunk}
    -- The payload cap is less than 2^63.
    (hcap : maxPayloadSize.toNat < 2 ^ 63)
    -- The code reads back from its byte, so a reserved or request-specific code is in its range.
    (hc : ResponseCode.ofByte c.code.toByte = c.code)
    -- A success carries the context bytes of the method, and an error carries none.
    (hctx : c.context.size = if c.code = .success then contextBytes else 0)
    -- The payload is at most the payload cap.
    (hp : c.payload.size ≤ maxPayloadSize.toNat)
    -- The payload is at most the type bound on a success, and at most 256 bytes on an error.
    (ht : c.payload.size ≤
      (if c.code = .success then typeBounds.maxLength else MAX_ERROR_MESSAGE_SIZE).toNat)
    -- On a success, the payload is at least the smallest encoding of the type.
    (hm : c.code = .success → typeBounds.minLength.toNat ≤ c.payload.size) :
    -- The encoded chunk decodes to the chunk.
    decodeResponseChunk maxPayloadSize contextBytes typeBounds
      (encodeResponseChunkUncompressed c) = .ok c := by
  refine decodeResponseChunk_append hc hctx (decodePayload_encodePayloadUncompressed hcap hp ht ?_)
  split
  · exact hm ‹_›
  · exact Nat.zero_le _

/-- A response chunk of the encoder that compresses decodes back. -/
theorem decodeResponseChunk_encodeResponseChunk
    -- `contextBytes` is the count of context bytes of the method.
    {contextBytes : Nat}
    -- The payload cap, the bounds of the message type and the chunk `c` are any.
    {maxPayloadSize : UInt64} {typeBounds : LengthBounds} {c : ResponseChunk}
    -- The payload cap is less than 2^63.
    (hcap : maxPayloadSize.toNat < 2 ^ 63)
    -- The code reads back from its byte, so a reserved or request-specific code is in its range.
    (hc : ResponseCode.ofByte c.code.toByte = c.code)
    -- A success carries the context bytes of the method, and an error carries none.
    (hctx : c.context.size = if c.code = .success then contextBytes else 0)
    -- The payload is at most the payload cap.
    (hp : c.payload.size ≤ maxPayloadSize.toNat)
    -- The payload is at most the type bound on a success, and at most 256 bytes on an error.
    (ht : c.payload.size ≤
      (if c.code = .success then typeBounds.maxLength else MAX_ERROR_MESSAGE_SIZE).toNat)
    -- On a success, the payload is at least the smallest encoding of the type.
    (hm : c.code = .success → typeBounds.minLength.toNat ≤ c.payload.size) :
    -- The encoded chunk decodes to the chunk.
    decodeResponseChunk maxPayloadSize contextBytes typeBounds (encodeResponseChunk c) =
      .ok c := by
  refine decodeResponseChunk_append hc hctx (decodePayload_encodePayload hcap hp ht ?_)
  split
  · exact hm ‹_›
  · exact Nat.zero_le _

/-- The bytes that decode to a chunk are its code byte, its context bytes and a payload. -/
theorem decodeResponseChunk_eq_ok_iff
    -- `contextBytes` is the count of context bytes of the method.
    {contextBytes : Nat}
    -- `maxPayloadSize` is the payload cap, and `typeBounds` holds the bounds of the type.
    {maxPayloadSize : UInt64} {typeBounds : LengthBounds}
    -- The bytes `bs` and the chunk `c` are any.
    {bs : ByteArray} {c : ResponseChunk} :
    -- The bytes decode to the chunk exactly when the facts below hold.
    decodeResponseChunk maxPayloadSize contextBytes typeBounds bs = .ok c ↔
      -- The code reads back from its byte, so a reserved or request-specific code is in its range.
      ResponseCode.ofByte c.code.toByte = c.code ∧
        -- A success carries the context bytes of the method, and an error carries none.
        c.context.size = (if c.code = .success then contextBytes else 0) ∧
        -- The bytes are the code byte, the context bytes and some payload bytes `p`.
        ∃ p : ByteArray, bs = ⟨#[c.code.toByte]⟩ ++ c.context ++ p ∧
          -- `p` decodes to the payload, at the type bounds on a success, else at the error bounds.
          decodePayload maxPayloadSize
            { minLength := if c.code = .success then typeBounds.minLength else 0
              maxLength :=
                if c.code = .success then typeBounds.maxLength else MAX_ERROR_MESSAGE_SIZE }
            p = .ok c.payload := by
  constructor
  · intro h
    obtain ⟨⟨l⟩⟩ := bs
    unfold decodeResponseChunk at h
    cases l with
    | nil => simp [throw, throwThe, MonadExceptOf.throw] at h
    | cons b rest =>
      have hb : (ResponseCode.ofByte b).toByte = b := toByte_ofByte b
      simp only at h
      split at h
      · rename_i hcode
        rw [hcode] at hb
        split at h
        · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
        · rename_i long
          cases hp : decodePayload maxPayloadSize typeBounds
              ⟨(rest.drop contextBytes).toArray⟩ with
          | error e => simp [hp, bind, Except.bind] at h
          | ok payload =>
            simp only [hp, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
            subst h
            refine ⟨rfl, ?_, ⟨(rest.drop contextBytes).toArray⟩, ?_, by simpa using hp⟩
            · simp only [ite_true, ByteArray.size, List.size_toArray, List.length_take]
              omega
            · subst hb
              apply ByteArray.ext
              simp
      · rename_i _ hne
        cases hp : decodePayload maxPayloadSize
            { minLength := 0, maxLength := MAX_ERROR_MESSAGE_SIZE } ⟨rest.toArray⟩ with
        | error e => simp [hp, bind, Except.bind] at h
        | ok payload =>
          simp only [hp, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
          subst h
          have hs : ResponseCode.ofByte b ≠ .success := hne
          refine ⟨by rw [hb], by simp [hs], ⟨rest.toArray⟩, ?_, by simpa [hs] using hp⟩
          apply ByteArray.ext
          simp [hb]
  · rintro ⟨hc, hctx, p, rfl, hd⟩
    exact decodeResponseChunk_append hc hctx hd

/-! ## Error codes -/

/-- Two errors with one code come from one constructor. -/
theorem code_injective (e₁ e₂ : ReqRespError) (h : e₁.code = e₂.code) :
    e₁.ctorIdx = e₂.ctorIdx := by
  code_injective ReqRespError.code

/-- No error has code 0, which the bindings keep for a failure with no error code. -/
theorem code_ne_zero (e : ReqRespError) : e.code ≠ 0 := by
  cases e <;> simp only [ReqRespError.code] <;> decide

end EthLib.Networking.Proofs.ReqResp.Encoding
