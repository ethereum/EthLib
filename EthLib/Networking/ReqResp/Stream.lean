module

public import EthLib.Networking.ReqResp.Encoding

/-!
# `Networking.ReqResp.Stream`

The response stream of a request and response protocol, and what each side does with its bytes.

A response is zero or more response chunks, one after the other, on one stream.

The source is the phase 0 networking specification, section Req/Resp interaction.

The bounds of a payload follow its section SSZ-snappy encoding strategy.

From Altair, the context bytes can select the payload type, and so its bounds.

That rule is in the Altair networking specification, section Req-Resp interaction.

A byte after a payload starts the next chunk, so the reader reads it as a response code.

So a chunk of the framing format after a payload reads as an error code, not as an invalid chunk.
-/

@[expose] public section

namespace EthLib.Networking.ReqResp

open EthLib.Networking.Encoding

-- Each check of a length against a bound reads only as many elements as the bound.
attribute [local instance high] Snappy.decideLeLength Snappy.decideLengthLt

/-! ## One chunk at the front of a stream -/

/-- The SSZ bytes of the payload at the front of a stream, and the bytes after it.

The payload has the bounds of its SSZ type and the payload cap.

Bytes may follow the payload, and the reader reads none past the bound on compressed bytes. -/
def readPayload (maxPayloadSize typeMin typeBound : UInt64) (bs : List UInt8) :
    Except ReqRespError (ByteArray × List UInt8) := do
  -- The header, within the bounds, and the bound `32 + n + n / 6` on the bytes read after it.
  let header ← readPayloadHeader maxPayloadSize typeMin typeBound bs
  let declared := header.declaredLength
  let compressedBound := header.maxCompressedLength
  let rest := header.afterPrefix
  -- The reader reads the framed stream from those bytes alone, until they hold `n` bytes.
  --
  -- A chunk that runs past them is cut, and the reader rejects it.
  let window := rest.take compressedBound.toNat
  let (data, unread) ← (Snappy.readFrames declared.toNat window).mapError .frame
  -- The stream must then hold exactly `n` bytes: an early end or a last chunk past `n` is invalid.
  if data.size ≠ declared.toNat then throw (.lengthMismatch declared data.size)
  -- The bytes after the chunk that completes `n` bytes are the rest of the stream.
  return (data, unread ++ rest.drop compressedBound.toNat)

/-- The successful chunk whose bytes follow its success code, and the bytes after it.

It has the context bytes of the method, then a payload at the bounds that they select, if any.

Bytes may follow the chunk. -/
def readSuccessChunk {ε : Type} (lift : ReqRespError → ε) (maxPayloadSize : UInt64)
    (contextBytes : Nat) (bounds : ByteArray → Except ε LengthBounds)
    (afterCode : List UInt8) : Except ε (ResponseChunk × List UInt8) := do
  -- The context bytes of the method come first.
  --
  -- An error of the encoding enters the caller's errors through the given map.
  if afterCode.length < contextBytes then
    throw (lift (.contextTruncated contextBytes afterCode.length))
  let context : ByteArray := ⟨(afterCode.take contextBytes).toArray⟩
  -- From Altair, the context bytes can select the SSZ type of the payload, and so its bounds.
  --
  -- The header must be checked against those bounds before the payload is read.
  let typeBounds ← bounds context
  -- Then the payload of the message type.
  let (payload, after) ←
    (readPayload maxPayloadSize typeBounds.minLength typeBounds.maxLength
      (afterCode.drop contextBytes)).mapError lift
  return ({ code := .success, context, payload }, after)

/-! ## The requesting side -/

/-- Why a requester stops reading a response stream. -/
inductive StreamEnd (ε : Type) where
  /-- The responder closed the stream: no byte follows the last chunk read. -/
  | endOfStream
  /-- The next chunk has this response code, other than success.

  The message is the error message read, or why it fails validation.

  The reader reads no byte after the message, though the stream must end there.

  A byte after a payload is read as this code, even a byte of the framing format. -/
  | errorCode (code : ResponseCode) (message : Except ReqRespError ByteArray)
  /-- The requester read the most chunks it asked for, and bytes remain unread. -/
  | requestedCount
  /-- The next chunk is a success that fails validation, for this reason.

  The requester must then ignore the response, as bad behavior of the server.

  So the chunks read before it are only advisory. -/
  | invalidChunk (error : ε)

/-- The successful chunks that a requester reads from a response stream, and why reading stopped. -/
structure StreamRead (ε : Type) where
  /-- The successful chunks read, in stream order. -/
  chunks : List ResponseChunk
  /-- Why reading stopped. -/
  stop : StreamEnd ε

/-- The successful chunks that a requester reads from a response stream, and why reading stopped.

It reads at most the requested number of chunks, an error chunk included.

So with no chunk requested, it stops before it reads any chunk, even an error chunk.

It stops at the end of the stream, at an error chunk, or at a success that fails validation. -/
def readResponseStream {ε : Type} (lift : ReqRespError → ε) (maxPayloadSize : UInt64)
    (contextBytes : Nat) (bounds : ByteArray → Except ε LengthBounds) (maxChunks : Nat)
    (bs : ByteArray) : StreamRead ε :=
  go maxChunks bs.data.toList []
where
  /-- The loop, with the number of chunks still to read, and the chunks read so far, newest first.

  It calls itself last, so its stack does not grow with the number of chunks. -/
  go : Nat → List UInt8 → List ResponseChunk → StreamRead ε
    -- The requester stops, case 2: the responder closed the stream after the last chunk.
    | _, [], read => { chunks := read.reverse, stop := .endOfStream }
    -- Case 4: the requester has read the most chunks it asked for.
    | 0, _ :: _, read => { chunks := read.reverse, stop := .requestedCount }
    | left + 1, b :: bs, read =>
      let code := ResponseCode.ofByte b
      if code = .success then
        -- The context bytes of the chunk select the bounds of its payload.
        match readSuccessChunk lift maxPayloadSize contextBytes bounds bs with
        -- Case 3: a part of the chunk fails validation, and the chunks before it are kept.
        | .error e => { chunks := read.reverse, stop := .invalidChunk e }
        | .ok (chunk, rest) => go left rest (chunk :: read)
      -- Case 1: an error code, whose message the requester may read before it stops.
      --
      -- The code alone ends the stream, so the reason has the code even if the message is invalid.
      else
        { chunks := read.reverse
          stop := .errorCode code
              ((readPayload maxPayloadSize 0 MAX_ERROR_MESSAGE_SIZE bs).map (·.1)) }

/-! ## The responding side -/

/-- The error chunk with which a responder answers an invalid request.

Its code is 1, InvalidRequest, and its error message is empty. -/
def invalidRequestChunk : ResponseChunk :=
  { code := .invalidRequest, context := ByteArray.empty, payload := ByteArray.empty }

/-- What a responder does with the bytes of a request. -/
inductive RequestHandling where
  /-- The SSZ bytes of a payload within the rules of its header and length.

  The responder still deserializes them, and responds in error if that fails. -/
  | payload (ssz : ByteArray)
  /-- The request is invalid, for this reason, and the responder answers with InvalidRequest. -/
  | respondInError (error : ReqRespError)
  deriving DecidableEq

/-- What a responder does with the bytes that the requester writes before it closes its side.

The bounds are those of the request payload, or none for a protocol without request content.

With bounds, the bytes hold one payload, and nothing may follow it.

Without, the requester writes no byte, and any byte makes the request invalid. -/
def handleRequest (maxPayloadSize : UInt64) (bounds : Option LengthBounds)
    (bs : ByteArray) : RequestHandling :=
  match bounds with
  -- No request content: the stream ends at once, and the payload has no bytes.
  | none =>
    if bs.size = 0 then .payload ByteArray.empty
    else .respondInError (.unexpectedRequestBytes bs.size)
  -- The responder, steps 1 and 2: the header, exactly the declared length, then the end.
  | some typeBounds =>
    match decodePayload maxPayloadSize typeBounds.minLength typeBounds.maxLength bs with
    | .ok ssz => .payload ssz
    -- Invalid data in steps 1 and 2: the responder must respond in error, with InvalidRequest.
    | .error e => .respondInError e

end EthLib.Networking.ReqResp
