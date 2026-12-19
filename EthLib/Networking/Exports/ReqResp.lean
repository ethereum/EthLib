module

public import EthLib.Base.Exports.PyValue
public import EthLib.Networking.ReqResp.Encoding
public import EthLib.Networking.ReqResp.Stream

/-!
# `Exports.ReqResp`

C-ABI exports for the `ssz_snappy` encoding of requests and responses.

Each decoder takes the whole message.

The encoders compress each chunk of a payload when that makes it shorter, and cannot fail.

A rejected message comes back as the code and the message of its error.

A response chunk comes back as a tuple of its code, its context bytes and its payload.
-/

public section

namespace EthLib.Networking.ReqResp.Exports

open EthLib.Exports (ExportError Result PyValue pyExport toPy toResult)


/-- A message for a rejection, phrased for someone reading a Python traceback. -/
def message : ReqRespError → String
  | .varint e => s!"length prefix is not a valid varint: {reprStr e}"
  | .lengthOutOfBounds declared bound => s!"declared length {declared} is above {bound}"
  | .lengthBelowMinimum declared minimum => s!"declared length {declared} is below {minimum}"
  | .arith _ => "bound on the compressed size is 2^64 or more"
  | .compressedTooLong size bound => s!"{size} compressed bytes, more than {bound}"
  | .frame e => s!"payload is not a valid Snappy framed stream: {reprStr e}"
  | .lengthMismatch declared size => s!"payload has {size} bytes, not the declared {declared}"
  | .missingCode => "response chunk has no response code"
  | .contextTruncated needed available =>
    s!"response chunk has {available} context bytes, not the {needed} of the method"
  | .trailingBytes count => s!"{count} bytes follow the last chunk of the payload"
  | .unexpectedRequestBytes count => s!"request without content carries {count} bytes"

/-- A rejection reaches Python with its code, and its message names the fault. -/
instance : ExportError ReqRespError where
  code := ReqRespError.code
  message := message

/-! ## Sizes -/

@[export eth_reqresp_const_max_error_message_size]
def constMaxErrorMessageSize (_ : Unit) : UInt64 := MAX_ERROR_MESSAGE_SIZE

/-! ## Operations -/

/-- The bound on the compressed size of `n` bytes. -/
@[export eth_reqresp_max_compressed_len]
def maxCompressedLenExport (n : UInt64) : Result UInt64 :=
  toResult none ((maxCompressedLen n).mapError ReqRespError.arith)

/-- The SSZ bytes of a request or response payload, given the payload cap of the network. -/
@[export eth_reqresp_decode_payload]
def decodePayloadExport (maxPayloadSize typeMin typeBound : UInt64) (bs : ByteArray) :
    Result ByteArray :=
  toResult none
    (decodePayload maxPayloadSize { minLength := typeMin, maxLength := typeBound } bs)

/-- The code, the context bytes and the payload of one response chunk. -/
def decodeResponseChunkOf (args : UInt64 × UInt64 × UInt64 × UInt64 × ByteArray) :
    Result (UInt8 × ByteArray × ByteArray) := do
  let (maxPayloadSize, contextBytes, typeMin, typeBound, bs) := args
  let chunk ← toResult none
    (decodeResponseChunk maxPayloadSize contextBytes.toNat
      { minLength := typeMin, maxLength := typeBound } bs)
  return (chunk.code.toByte, chunk.context, chunk.payload)

/-- The code, the context bytes and the payload of one response chunk.

The arguments are the payload cap of the network and the number of context bytes.

Then come the bounds of the payload and the chunk. -/
@[export eth_reqresp_decode_response_chunk]
def decodeResponseChunkExport (args : PyValue) : Result PyValue :=
  pyExport decodeResponseChunkOf args

/-- The payload that holds the SSZ bytes, each chunk of its stream compressed when shorter. -/
@[export eth_reqresp_encode_payload]
def encodePayloadExport (data : ByteArray) : Result ByteArray :=
  pure (encodePayload data)

/-- The response chunk of a code byte, context bytes and a payload, compressed when shorter.

It does not check that the context bytes or the payload fit the code. -/
@[export eth_reqresp_encode_response_chunk]
def encodeResponseChunkExport (code : UInt8) (context payload : ByteArray) : Result ByteArray :=
  pure (encodeResponseChunk { code := .ofByte code, context, payload })

/-! ## Streams and requests -/

/-- The tuple of a response chunk: its code, its context bytes and its payload. -/
def chunkTuple (chunk : ResponseChunk) : UInt8 × ByteArray × ByteArray :=
  (chunk.code.toByte, chunk.context, chunk.payload)

/-- Why reading stopped, as Python receives it.

It is a name, the error of an invalid chunk, or the pair of an error code and its message.

That message is its bytes, or the error of a message that fails validation. -/
def streamEndOf {ε : Type} [ExportError ε] : StreamEnd ε → PyValue
  | .endOfStream => toPy "end_of_stream"
  | .requestedCount => toPy "requested_count"
  | .invalidChunk e => .failure (ExportError.code e, ExportError.message e)
  | .errorCode code message => toPy (code.toByte, toResult none message)

/-- The successful chunks read from a response stream, and why reading stopped. -/
def readResponseStreamOf (args : UInt64 × UInt64 × UInt64 × UInt64 × Nat × ByteArray) :
    Result (List (UInt8 × ByteArray × ByteArray) × PyValue) := do
  let (maxPayloadSize, contextBytes, typeMin, typeBound, maxChunks, bs) := args
  -- Every successful chunk has the same bounds, whatever its context bytes.
  let read := readResponseStream id maxPayloadSize contextBytes.toNat
    (fun _context => pure { minLength := typeMin, maxLength := typeBound }) maxChunks bs
  return (read.chunks.map chunkTuple, streamEndOf read.stop)

/-- The successful chunks read from a response stream, and why reading stopped.

The arguments are the payload cap, the number of context bytes and the bounds of every success.

Then come the most chunks that the requester asked for, and the bytes of the stream.

The reason is a name, the error of an invalid chunk, or an error code with its message.
-/
@[export eth_reqresp_read_response_stream]
def readResponseStreamExport (args : PyValue) : Result PyValue :=
  pyExport readResponseStreamOf args

/-- The SSZ bytes of a request within the header and length rules, or its error and error chunk. -/
def handleRequestOf (args : UInt64 × Option (UInt64 × UInt64) × ByteArray) :
    Result (Result ByteArray × Option (UInt8 × ByteArray × ByteArray)) := do
  let (maxPayloadSize, bounds, bs) := args
  -- The bounds come as the pair of the smallest and the largest length.
  let bounds := bounds.map fun (minLength, maxLength) => { minLength, maxLength }
  match handleRequest maxPayloadSize bounds bs with
  | .payload ssz => return (pure ssz, none)
  -- An invalid request is answered with the error chunk of code 1, InvalidRequest.
  | .respondInError e =>
    return (toResult none (.error e : Except ReqRespError ByteArray),
      some (chunkTuple invalidRequestChunk))

/-- The SSZ bytes of a request within the header and length rules, or its error and error chunk.

The caller still deserializes those bytes, and answers in error if that fails.

The arguments are the payload cap, the bounds of the request payload and the bytes of the request.

The bounds are `None` for a protocol without request content, which takes no bytes. -/
@[export eth_reqresp_handle_request]
def handleRequestExport (args : PyValue) : Result PyValue :=
  pyExport handleRequestOf args

end EthLib.Networking.ReqResp.Exports
