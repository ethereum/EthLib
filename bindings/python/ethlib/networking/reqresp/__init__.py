"""The ssz_snappy encoding of consensus-layer requests and responses."""

from typing import Final, NamedTuple, TypeVar

# Every domain links into one extension module.
# That module lives in the `cryptography` package.
from ethlib.cryptography import _native
from ethlib.errors import EthLibError, ReqRespError

# A payload is a varint of the SSZ length, then a Snappy framed stream of the SSZ bytes.
# A response chunk is a response code, then context bytes, then a payload.
#
# Each decoder takes the payload cap `MAX_PAYLOAD_SIZE` of the network's configuration.
# Each decoder takes the whole message, and the stream reader reads the chunks one after the other.
# A message that a decoder rejects raises `ReqRespError`, a `ValueError` with a code.
# The stream reader does not raise: it returns the error of an invalid chunk as why reading stopped.
# The encoders cannot fail.
MAX_ERROR_MESSAGE_SIZE: Final = _native.REQRESP_MAX_ERROR_MESSAGE_SIZE


class ResponseChunk(NamedTuple):
    """One response chunk: its code, its context bytes and its SSZ bytes."""

    code: int
    context: bytes
    payload: bytes


def max_compressed_len(n: int) -> int:
    """The largest Snappy-compressed size of n bytes: 32 + n + n // 6."""
    return _native.reqresp_max_compressed_len(n)


def decode_payload(max_payload_size: int, type_min: int, type_bound: int, data: bytes) -> bytes:
    """The SSZ bytes of a payload, given the payload cap and the encoding bounds of its SSZ type."""
    return _native.reqresp_decode_payload(max_payload_size, type_min, type_bound, data)


def decode_response_chunk(
    max_payload_size: int, context_bytes: int, type_min: int, type_bound: int, data: bytes
) -> ResponseChunk:
    """
    One response chunk, for a method that sends context_bytes context bytes on success.

    An error chunk carries no context bytes, and its payload is the error message.
    """
    return ResponseChunk(
        *_native.reqresp_decode_response_chunk(
            max_payload_size, context_bytes, type_min, type_bound, data
        )
    )


class ErrorCodeStop(NamedTuple):
    """An error code that stops a response stream, and its message or why the message is invalid."""

    code: int
    # The reader of this module gives a ReqRespError.
    # The consensus reader gives a ConsensusError with the code of that ReqRespError.
    message: bytes | EthLibError


class ResponseStream(NamedTuple):
    """The successful chunks that a requester reads from a stream, and why reading stopped."""

    chunks: list[ResponseChunk]
    # The name end_of_stream or requested_count, the error of an invalid chunk, or an error code.
    stop: str | ReqRespError | ErrorCodeStop


# The error class of the reader that stopped.
_E = TypeVar("_E", bound=EthLibError)


def _stream_stop(stop: str | _E | tuple[int, bytes | _E]) -> str | _E | ErrorCodeStop:
    """The reason why reading stopped, with an error code as an ErrorCodeStop."""
    return ErrorCodeStop(*stop) if isinstance(stop, tuple) else stop


def read_response_stream(
    max_payload_size: int,
    context_bytes: int,
    type_min: int,
    type_bound: int,
    max_chunks: int,
    data: bytes,
) -> ResponseStream:
    """The successful chunks of a stream, up to its end, an error, a bad chunk or max_chunks."""
    chunks, stop = _native.reqresp_read_response_stream(
        max_payload_size, context_bytes, type_min, type_bound, max_chunks, data
    )
    return ResponseStream([ResponseChunk(*chunk) for chunk in chunks], _stream_stop(stop))


class RequestHandling(NamedTuple):
    """The SSZ bytes of a request within the header and length rules, or its error and answer."""

    request: bytes | ReqRespError
    response: ResponseChunk | None


def handle_request(
    max_payload_size: int, bounds: tuple[int, int] | None, data: bytes
) -> RequestHandling:
    """What a responder does with a request, given its payload bounds or None for no content."""
    # The SSZ bytes are not deserialized: the caller does that, and answers in error if it fails.
    request, response = _native.reqresp_handle_request(max_payload_size, bounds, data)
    return RequestHandling(request, None if response is None else ResponseChunk(*response))


def encode_payload(ssz_bytes: bytes) -> bytes:
    """The length of SSZ bytes as a varint, then their Snappy stream, compressed where shorter."""
    return _native.reqresp_encode_payload(ssz_bytes)


def encode_response_chunk(chunk: ResponseChunk) -> bytes:
    """The bytes of a response chunk, with no check of its context or payload against its code."""
    return _native.reqresp_encode_response_chunk(chunk.code, chunk.context, chunk.payload)


__all__ = [
    "ReqRespError",
    "MAX_ERROR_MESSAGE_SIZE",
    "ResponseChunk",
    "max_compressed_len",
    "decode_payload",
    "decode_response_chunk",
    "ErrorCodeStop",
    "ResponseStream",
    "read_response_stream",
    "RequestHandling",
    "handle_request",
    "encode_payload",
    "encode_response_chunk",
]
