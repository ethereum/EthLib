module

public import EthLib.Base.Uint64
public import EthLib.Networking.Encoding.Varint
public import EthLib.Networking.Snappy.Frame
public import EthLib.Networking.Snappy.FrameEncode

/-!
# `Networking.ReqResp.Encoding`

The `ssz_snappy` encoding of consensus-layer requests and responses.

A payload is the SSZ bytes of a message, sent as a varint length, then a Snappy framed stream.

The stream follows the framing format of Snappy:
<https://github.com/google/snappy/blob/946606459314e55d029c85f9a8c46f8809467f0f/framing_format.txt>

These definitions take the whole message at once.

The payload cap `MAX_PAYLOAD_SIZE` is a value of the network configuration, which they take.

A peer reads a stream and may stop at the first byte past a bound.

How many bytes it reads before it decides is not part of these definitions.
-/

@[expose] public section

namespace EthLib.Networking.ReqResp

open EthLib.Base (ArithError)
open EthLib.Base.Uint64 (addChecked divChecked)
open EthLib.Networking.Encoding

/-- The largest error message, in bytes.

It is the `LIMIT = 256` of `ErrorMessage`, in §Types of the Phase 0 networking specification. -/
def MAX_ERROR_MESSAGE_SIZE : UInt64 := 256

/-- The most compressed bytes a reader accepts after a declared length `n`: `32 + n + n / 6`.

It is `max_compressed_len` of §Maximum message sizes of the Phase 0 networking specification.

That is the worst-case size of a Snappy block of `n` bytes, from [`snappy.cc`][snappy].

The sum is a 64-bit integer, so a value of 2^64 or more is an error.

[snappy]: https://github.com/google/snappy/blob/946606459314e55d029c85f9a8c46f8809467f0f/snappy.cc#L224 -/
def maxCompressedLen (n : UInt64) : Except ArithError UInt64 := do
  -- `32 + n + n / 6`, where each sum is a checked 64-bit addition.
  addChecked (← addChecked 32 n) (← divChecked n 6)

/-- The largest gossip message a peer accepts, framing included, for the payload cap of the network.

It allows 1024 bytes of overhead above the largest compressed payload, and at least 1 MiB.

It is `max_message_size`, in §Maximum message sizes of the Phase 0 networking specification. -/
def maxMessageSize (maxPayloadSize : UInt64) : Except ArithError UInt64 := do
  -- The compressed bound of the largest payload, plus 1024 bytes of framing and encoding.
  let framed ← addChecked (← maxCompressedLen maxPayloadSize) 1024
  -- At least 1 MiB, in case the payload cap is small.
  return max framed 1048576

/-- The first byte of a response chunk.

The codes are those of §Responding side of the Phase 0 networking specification. -/
inductive ResponseCode where
  /-- 0: the payload is the requested message. -/
  | success
  /-- 1: the request was malformed or could not be understood. -/
  | invalidRequest
  /-- 2: the responder failed while it processed the request. -/
  | serverError
  /-- 3: the responder does not have the requested resource. -/
  | resourceUnavailable
  /-- 4 to 127: reserved, and an error to a reader that does not know the code. -/
  | reserved (code : UInt8)
  /-- 128 to 255: an error that one request type may define. -/
  | requestSpecific (code : UInt8)
  deriving Repr, DecidableEq

namespace ResponseCode

/-- The response code of a byte. -/
def ofByte (b : UInt8) : ResponseCode :=
  -- The response code is one unsigned byte.
  --
  -- 0 to 3 are the named codes, and 4 to 127 are reserved.
  --
  -- 128 to 255 are request-specific, as the grammar of a response chunk lists them.
  if b = 0 then .success
  else if b = 1 then .invalidRequest
  else if b = 2 then .serverError
  else if b = 3 then .resourceUnavailable
  else if b < 128 then .reserved b
  else .requestSpecific b

/-- The byte of a response code. -/
def toByte : ResponseCode → UInt8
  | .success => 0
  | .invalidRequest => 1
  | .serverError => 2
  | .resourceUnavailable => 3
  | .reserved code => code
  | .requestSpecific code => code

end ResponseCode

/-- Every way a request or a response chunk can be rejected. -/
inductive ReqRespError where
  /-- The length prefix is not a valid varint. -/
  | varint (error : Varint.VarintError)
  /-- The declared length is above the bound of the message type or the payload cap. -/
  | lengthOutOfBounds (declared bound : UInt64)
  /-- The declared length is below the smallest SSZ encoding of the message type. -/
  | lengthBelowMinimum (declared minimum : UInt64)
  /-- The bound on the compressed size is 2^64 or more. -/
  | arith (error : ArithError)
  /-- More compressed bytes follow the prefix than the declared length allows. -/
  | compressedTooLong (size bound : Nat)
  /-- The bytes after the prefix are not a valid Snappy framed stream. -/
  | frame (error : Snappy.FrameError)
  /-- The stream decodes to more or fewer bytes than the declared length. -/
  | lengthMismatch (declared : UInt64) (size : Nat)
  /-- A response chunk has no response code. -/
  | missingCode
  /-- A response chunk ends inside its context bytes.

  The method needs `needed` context bytes, and only `available` follow the response code. -/
  | contextTruncated (needed available : Nat)
  /-- Bytes follow the chunk that completes the declared length, with their count. -/
  | trailingBytes (count : Nat)
  /-- A request of a protocol without request content carries bytes, with their count. -/
  | unexpectedRequestBytes (count : Nat)
  deriving Repr, DecidableEq

/-- The stable code of an error, one per constructor, for the C exports.

The code ignores the arguments of the constructor, which the message carries.

A new constructor takes a new code, so that each code keeps its meaning. -/
def ReqRespError.code : ReqRespError → UInt32
  | .varint _ => 1
  | .lengthOutOfBounds .. => 2
  | .arith _ => 3
  | .compressedTooLong .. => 4
  | .frame _ => 5
  | .lengthMismatch .. => 6
  | .missingCode => 7
  | .contextTruncated .. => 8
  | .lengthBelowMinimum .. => 9
  | .trailingBytes _ => 10
  | .unexpectedRequestBytes _ => 11

/-- The least and the largest length of a payload, before the payload cap applies. -/
structure LengthBounds where
  /-- The least length, in bytes. -/
  minLength : UInt64
  /-- The largest length, in bytes. -/
  maxLength : UInt64
deriving DecidableEq, Repr

/-- The bounds of an error message: none below, and at most the largest error message. -/
def errorMessageBounds : LengthBounds := { minLength := 0, maxLength := MAX_ERROR_MESSAGE_SIZE }

/-- A length prefix that was read: its declared length, the bound that it sets, and what follows. -/
structure PayloadHeader where
  /-- The length of the SSZ bytes that the prefix declares. -/
  declaredLength : UInt64
  /-- The most compressed bytes to read after the prefix: `32 + n + n / 6` for its length `n`. -/
  maxCompressedLength : UInt64
  /-- The bytes after the prefix: the framed stream, and any bytes after it. -/
  afterPrefix : List UInt8
  deriving DecidableEq, Repr

/-- A payload's declared length, the bound on its compressed bytes, and the bytes after its header.

The declared length is within the payload cap and the encoding bounds of the SSZ type. -/
def readPayloadHeader (maxPayloadSize : UInt64) (typeBounds : LengthBounds) (bs : List UInt8) :
    Except ReqRespError PayloadHeader := do
  -- The header is the length `n` of the SSZ bytes, an unsigned varint of at most ten bytes.
  --
  -- It must be the shortest varint of its value.
  --
  -- The specification only recommends this; requiring it gives each length exactly one prefix.
  let (header, rest) := Varint.split bs
  let declared ← (Varint.decode header).mapError .varint
  -- `n` is at most the smaller of the largest encoding of the type and the payload cap.
  let bound := min typeBounds.maxLength maxPayloadSize
  if bound < declared then throw (.lengthOutOfBounds declared bound)
  -- `n` is at least the smallest encoding, since a shorter payload cannot be of that type.
  if declared < typeBounds.minLength then throw (.lengthBelowMinimum declared typeBounds.minLength)
  -- At most `32 + n + n / 6` bytes may follow the header.
  let compressedBound ← (maxCompressedLen declared).mapError .arith
  return {
    declaredLength := declared
    maxCompressedLength := compressedBound
    afterPrefix := rest }

/-- The SSZ bytes of a payload, given the payload cap and the encoding bounds of its SSZ type.

The caller deserializes the bytes, since it knows their SSZ type.

The reader of a payload stops at the chunk that completes the declared length.

Any byte after that chunk makes the payload invalid. -/
def decodePayload (maxPayloadSize : UInt64) (typeBounds : LengthBounds) (bs : ByteArray) :
    Except ReqRespError ByteArray := do
  -- The header, within the bounds, and the bound `32 + n + n / 6` on the bytes after it.
  let header ← readPayloadHeader maxPayloadSize typeBounds bs.data.toList
  let declared := header.declaredLength
  let compressedBound := header.maxCompressedLength
  let rest := header.afterPrefix
  if compressedBound.toNat < rest.length then
    throw (.compressedTooLong rest.length compressedBound.toNat)
  -- The stream is read until it holds `n` bytes.
  let (data, trailing) ← (Snappy.readFrames declared.toNat rest).mapError .frame
  -- It must then hold exactly `n` bytes: an early end, or a last chunk past `n`, is invalid.
  if data.size ≠ declared.toNat then throw (.lengthMismatch declared data.size)
  -- Any byte after the chunk that completes `n` bytes is invalid, even a chunk that adds none.
  if trailing ≠ [] then throw (.trailingBytes trailing.length)
  return data

/-- A payload that decodes to `data`: its length as a varint, then uncompressed Snappy frames.

It is the inverse that proofs, tests and bindings use, not a compressor. -/
def encodePayloadUncompressed (data : ByteArray) : ByteArray :=
  -- The varint of the SSZ length, then the framed stream of the SSZ bytes.
  ⟨(Varint.encode (UInt64.ofNat data.size)).toArray⟩ ++ Snappy.encodeFramesUncompressed data

/-- A payload that decodes to `data`: its length as a varint, then a stream that compresses.

A chunk of the stream is compressed when that makes it shorter. -/
def encodePayload (data : ByteArray) : ByteArray :=
  -- The varint of the SSZ length, then the framed stream of the SSZ bytes.
  ⟨(Varint.encode (UInt64.ofNat data.size)).toArray⟩ ++ Snappy.encodeFrames data

/-- One chunk of a response: its code, its context bytes and its SSZ bytes.

On an error code, the payload is the error message. -/
structure ResponseChunk where
  /-- The response code. -/
  code : ResponseCode
  /-- The context bytes, such as a fork digest, which select the SSZ type of the payload. -/
  context : ByteArray
  /-- The SSZ bytes of the message, or of the error message. -/
  payload : ByteArray
  deriving DecidableEq

/-- One response chunk, given the number of context bytes that the method sends.

A success carries that many context bytes, and its payload has the bounds of the message type.

Both payloads are also at most the payload cap.

An error carries no context bytes, and its payload is an error message of at most 256 bytes.

A chunk is a response code, then context bytes, then a payload. -/
def decodeResponseChunk (maxPayloadSize : UInt64) (contextBytes : Nat) (typeBounds : LengthBounds)
    (bs : ByteArray) : Except ReqRespError ResponseChunk :=
  match bs.data.toList with
  -- A chunk starts with its response code, one byte.
  | [] => throw .missingCode
  | b :: rest =>
    match ResponseCode.ofByte b with
    -- Success: the context bytes, then the payload of the message type.
    | .success => do
      if rest.length < contextBytes then throw (.contextTruncated contextBytes rest.length)
      let payload ←
        decodePayload maxPayloadSize typeBounds ⟨(rest.drop contextBytes).toArray⟩
      return { code := .success, context := ⟨(rest.take contextBytes).toArray⟩, payload }
    -- An error code: no context bytes, then an error message of at most 256 bytes.
    | code => do
      let payload ←
        decodePayload maxPayloadSize errorMessageBounds ⟨rest.toArray⟩
      return { code, context := ByteArray.empty, payload }

/-- A response chunk that decodes to `chunk`, with its payload in uncompressed Snappy frames.

It is the inverse that proofs, tests and bindings use, not a compressor. -/
def encodeResponseChunkUncompressed (chunk : ResponseChunk) : ByteArray :=
  -- The response code, the context bytes, then the payload.
  ⟨#[chunk.code.toByte]⟩ ++ chunk.context ++ encodePayloadUncompressed chunk.payload

/-- A response chunk that decodes to `chunk`, with its payload in a stream that compresses.

The code and the context bytes are written as they are.

It does not check that the context bytes or the payload fit the method or the code. -/
def encodeResponseChunk (chunk : ResponseChunk) : ByteArray :=
  -- The response code, the context bytes, then the payload.
  ⟨#[chunk.code.toByte]⟩ ++ chunk.context ++ encodePayload chunk.payload

end EthLib.Networking.ReqResp
