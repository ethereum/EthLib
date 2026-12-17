"""The ssz_snappy req/resp encoding against hand-built messages and a reference decoder."""

import random

import pytest

from ethlib import consensus
from ethlib.networking import reqresp
from raising import raises
from snappy_reference import CASES as SPEC_CASES, SpecCase, decode_block, spec_object

# Each message is built from the framing format of google/snappy and the protobuf varint.
# The framing format is framing_format.txt, so no value comes from the code under test.
# Each test names the rule that its message pins.

STREAM_IDENTIFIER = bytes([0xFF, 0x06, 0x00, 0x00]) + b"sNaPpY"

# The payload cap of the mainnet and minimal configurations: 10 MiB.
MAX_PAYLOAD_SIZE = 10 * 2**20


def _crc32c(data: bytes) -> int:
    # CRC-32C (Castagnoli), reflected polynomial 0x82f63b78, bit by bit.
    crc = 0xFFFFFFFF
    for byte in data:
        crc ^= byte
        for _ in range(8):
            crc = (crc >> 1) ^ (0x82F63B78 if crc & 1 else 0)
    return crc ^ 0xFFFFFFFF


def _masked_crc(data: bytes) -> int:
    crc = _crc32c(data)
    return ((((crc >> 15) | (crc << 17)) & 0xFFFFFFFF) + 0xA282EAD8) & 0xFFFFFFFF


def _chunk(chunk_type: int, body: bytes) -> bytes:
    return bytes([chunk_type]) + len(body).to_bytes(3, "little") + body


def _uncompressed(data: bytes, checksum: int | None = None) -> bytes:
    crc = _masked_crc(data) if checksum is None else checksum
    return _chunk(0x01, crc.to_bytes(4, "little") + data)


def _compressed_literal(data: bytes) -> bytes:
    # A Snappy block of one literal: the length as a varint, then the tag (len - 1) << 2.
    assert 0 < len(data) <= 60
    block = bytes([len(data), (len(data) - 1) << 2]) + data
    return _chunk(0x00, _masked_crc(data).to_bytes(4, "little") + block)


def _varint(n: int) -> bytes:
    out = bytearray()
    while n >= 0x80:
        out.append((n & 0x7F) | 0x80)
        n >>= 7
    out.append(n)
    return bytes(out)


PAYLOAD = bytes.fromhex("deadbeef")


def test_crc32c_check_value():
    # The check value of CRC-32C on the ASCII string "123456789".
    assert _crc32c(b"123456789") == 0xE3069283


@pytest.mark.parametrize("name", ["mainnet", "minimal"])
def test_max_payload_size(name: str):
    # Both configurations carry the cap of 10 MiB.
    assert consensus.config(name)["MAX_PAYLOAD_SIZE"] == MAX_PAYLOAD_SIZE


def test_max_compressed_len():
    # 32 + n + n // 6 at the payload cap of 10 MiB.
    assert reqresp.max_compressed_len(10 * 2**20) == 32 + 10485760 + 1747626
    assert reqresp.max_compressed_len(0) == 32


def test_max_compressed_len_overflow():
    with raises(ValueError, "bound on the compressed size is 2^64 or more"):
        reqresp.max_compressed_len(2**64 - 1)


def test_framed_payload_bytes():
    # deadbeef in one uncompressed chunk, written out in full.
    # The checksum 0x91a0ce90 is CRC-32C 0xf1dc778e, rotated right by 15 bits, plus 0xa282ead8.
    message = bytes.fromhex("04ff060000734e615070590108000090cea091deadbeef")
    assert message == _varint(4) + STREAM_IDENTIFIER + _uncompressed(PAYLOAD)
    assert reqresp.decode_payload(MAX_PAYLOAD_SIZE, 0, 4, message) == PAYLOAD


def test_uncompressed_chunk():
    message = _varint(4) + STREAM_IDENTIFIER + _uncompressed(PAYLOAD)
    assert reqresp.decode_payload(MAX_PAYLOAD_SIZE, 0, 100, message) == PAYLOAD


def test_compressed_chunk():
    message = _varint(4) + STREAM_IDENTIFIER + _compressed_literal(PAYLOAD)
    assert reqresp.decode_payload(MAX_PAYLOAD_SIZE, 0, 100, message) == PAYLOAD


def test_two_chunks():
    chunks = _uncompressed(PAYLOAD[:1]) + _uncompressed(PAYLOAD[1:])
    message = _varint(4) + STREAM_IDENTIFIER + chunks
    assert reqresp.decode_payload(MAX_PAYLOAD_SIZE, 0, 4, message) == PAYLOAD


def test_empty_payload():
    assert reqresp.decode_payload(MAX_PAYLOAD_SIZE, 0, 0, _varint(0) + STREAM_IDENTIFIER) == b""


def test_length_above_type_bound():
    message = _varint(4) + STREAM_IDENTIFIER + _uncompressed(PAYLOAD)
    with raises(ValueError, "declared length 4 is above 3"):
        reqresp.decode_payload(MAX_PAYLOAD_SIZE, 0, 3, message)


def test_length_above_payload_cap():
    # A declared length of 10 MiB + 1 exceeds the cap, before any frame is read.
    message = _varint(10 * 2**20 + 1) + STREAM_IDENTIFIER
    with raises(ValueError, "declared length 10485761 is above 10485760"):
        reqresp.decode_payload(MAX_PAYLOAD_SIZE, 0, 2**30, message)


def test_length_above_configured_cap():
    # A network that sets a cap of 3 bytes refuses a payload of 4 that the type allows.
    message = _varint(4) + STREAM_IDENTIFIER + _uncompressed(PAYLOAD)
    with raises(ValueError, "declared length 4 is above 3"):
        reqresp.decode_payload(3, 0, 100, message)


def test_length_within_raised_cap():
    # A network that sets a cap of 20 MiB reads a length of 10 MiB + 1 past the cap check.
    # Its empty stream then holds no bytes, so the payload fails its declared length instead.
    message = _varint(10 * 2**20 + 1) + STREAM_IDENTIFIER
    with raises(ValueError, "payload has 0 bytes, not the declared 10485761"):
        reqresp.decode_payload(20 * 2**20, 0, 2**30, message)


def test_length_at_payload_cap():
    # A declared length of 10 MiB passes the cap, and fails later: the stream is empty.
    message = _varint(10 * 2**20) + STREAM_IDENTIFIER
    with raises(ValueError, "payload has 0 bytes, not the declared 10485760"):
        reqresp.decode_payload(MAX_PAYLOAD_SIZE, 0, 2**30, message)


def test_length_below_type_minimum():
    # The header rule bounds the declared length below too, by the smallest encoding of the type.
    message = _varint(4) + STREAM_IDENTIFIER + _uncompressed(PAYLOAD)
    with raises(ValueError, "declared length 4 is below 5"):
        reqresp.decode_payload(MAX_PAYLOAD_SIZE, 5, 100, message)


def test_length_at_type_minimum():
    message = _varint(4) + STREAM_IDENTIFIER + _uncompressed(PAYLOAD)
    assert reqresp.decode_payload(MAX_PAYLOAD_SIZE, 4, 100, message) == PAYLOAD


def test_length_at_both_bounds():
    # A fixed-size type has one encoding size, so both bounds are equal.
    message = _varint(4) + STREAM_IDENTIFIER + _uncompressed(PAYLOAD)
    assert reqresp.decode_payload(MAX_PAYLOAD_SIZE, 4, 4, message) == PAYLOAD


def test_empty_payload_below_type_minimum():
    with raises(ValueError, "declared length 0 is below 1"):
        reqresp.decode_payload(MAX_PAYLOAD_SIZE, 1, 100, _varint(0) + STREAM_IDENTIFIER)


def test_stream_shorter_than_declared():
    message = _varint(5) + STREAM_IDENTIFIER + _uncompressed(PAYLOAD)
    with raises(ValueError, "payload has 4 bytes, not the declared 5"):
        reqresp.decode_payload(MAX_PAYLOAD_SIZE, 0, 100, message)


def test_stream_longer_than_declared():
    message = _varint(3) + STREAM_IDENTIFIER + _uncompressed(PAYLOAD)
    with raises(ValueError, "payload has 4 bytes, not the declared 3"):
        reqresp.decode_payload(MAX_PAYLOAD_SIZE, 0, 100, message)


def test_three_million_padding_chunks():
    # The compressed bound of the largest payload leaves room for three million empty chunks.
    message = _varint(MAX_PAYLOAD_SIZE) + STREAM_IDENTIFIER + bytes.fromhex("fe000000") * 3_000_000
    with raises(ValueError, f"payload has 0 bytes, not the declared {MAX_PAYLOAD_SIZE}"):
        reqresp.decode_payload(MAX_PAYLOAD_SIZE, 0, MAX_PAYLOAD_SIZE, message)


def test_compressed_bytes_at_the_bound():
    # Declared length 4 allows 32 + 4 + 4 // 6 = 36 bytes.
    # The identifier (10), a padding chunk of 4 + 10 and the data chunk (12) make 36.
    message = _varint(4) + STREAM_IDENTIFIER + _chunk(0xFE, bytes(10)) + _uncompressed(PAYLOAD)
    assert reqresp.decode_payload(MAX_PAYLOAD_SIZE, 0, 4, message) == PAYLOAD


def test_compressed_bytes_above_the_bound():
    # One more padding byte makes 37 bytes after the prefix.
    message = _varint(4) + STREAM_IDENTIFIER + _chunk(0xFE, bytes(11)) + _uncompressed(PAYLOAD)
    with raises(ValueError, "37 compressed bytes, more than 36"):
        reqresp.decode_payload(MAX_PAYLOAD_SIZE, 0, 4, message)


# A reader must reject any bytes that remain after it has read the declared n SSZ bytes.
# The reader stops at the chunk that completes n bytes, so any byte after it is rejected.
# That holds for chunks that add no bytes too: padding, skippable chunks and stream identifiers.
# An empty data chunk adds no bytes either.


@pytest.mark.parametrize(
    "after",
    [
        pytest.param(_chunk(0xFE, b""), id="padding"),
        pytest.param(_chunk(0x80, b"x"), id="skippable"),
        pytest.param(STREAM_IDENTIFIER, id="stream_identifier"),
        pytest.param(_uncompressed(b""), id="empty_data_chunk"),
        pytest.param(b"\x00", id="one_byte"),
        pytest.param(_uncompressed(b"\x01"), id="data_chunk"),
    ],
)
def test_bytes_after_the_payload(after: bytes):
    message = _varint(4) + STREAM_IDENTIFIER + _uncompressed(PAYLOAD) + after
    with raises(ValueError, f"{len(after)} bytes follow the last chunk of the payload"):
        reqresp.decode_payload(MAX_PAYLOAD_SIZE, 0, 100, message)


def test_bytes_after_a_compressed_payload():
    message = _varint(4) + STREAM_IDENTIFIER + _compressed_literal(PAYLOAD) + _chunk(0xFE, b"")
    with raises(ValueError, "4 bytes follow the last chunk of the payload"):
        reqresp.decode_payload(MAX_PAYLOAD_SIZE, 0, 100, message)


def test_last_chunk_past_the_length_with_bytes_after():
    # The length is checked before the bytes after the chunk, so the overshoot is reported.
    message = _varint(3) + STREAM_IDENTIFIER + _uncompressed(PAYLOAD) + _chunk(0xFE, b"")
    with raises(ValueError, "payload has 4 bytes, not the declared 3"):
        reqresp.decode_payload(MAX_PAYLOAD_SIZE, 0, 100, message)


def test_bytes_after_an_empty_payload():
    # With n = 0 the reader reads the stream identifier alone, and a padding chunk after it remains.
    message = _varint(0) + STREAM_IDENTIFIER + _chunk(0xFE, bytes(18))
    with raises(ValueError, "22 bytes follow the last chunk of the payload"):
        reqresp.decode_payload(MAX_PAYLOAD_SIZE, 0, 0, message)


def test_chunks_before_the_last_data_chunk():
    # Chunks that add no bytes are read while bytes are still needed.
    padding = _chunk(0xFE, b"")
    message = _varint(4) + STREAM_IDENTIFIER + padding + STREAM_IDENTIFIER + _uncompressed(PAYLOAD)
    assert reqresp.decode_payload(MAX_PAYLOAD_SIZE, 0, 100, message) == PAYLOAD


def test_response_chunk_with_bytes_after():
    # A padding chunk after the payload of a response chunk is rejected too.
    chunk = bytes([0]) + _varint(4) + STREAM_IDENTIFIER + _uncompressed(PAYLOAD)
    with raises(ValueError, "4 bytes follow the last chunk of the payload"):
        reqresp.decode_response_chunk(MAX_PAYLOAD_SIZE, 0, 0, 100, chunk + _chunk(0xFE, b""))


# The messages of a varint and a framing error end with the inner error.
VARINT = "length prefix is not a valid varint: EthLib.Networking.Encoding.Varint.VarintError."
FRAME = "payload is not a valid Snappy framed stream: EthLib.Networking.Snappy.FrameError."


def test_non_minimal_varint():
    message = bytes([0x84, 0x00]) + STREAM_IDENTIFIER + _uncompressed(PAYLOAD)
    with raises(ValueError, VARINT + "nonMinimal 2"):
        reqresp.decode_payload(MAX_PAYLOAD_SIZE, 0, 100, message)


def test_varint_over_ten_bytes():
    message = bytes([0x80] * 10 + [0x00]) + STREAM_IDENTIFIER
    with raises(ValueError, VARINT + "tooLong"):
        reqresp.decode_payload(MAX_PAYLOAD_SIZE, 0, 100, message)


def test_bad_checksum():
    message = _varint(4) + STREAM_IDENTIFIER + _uncompressed(PAYLOAD, checksum=0)
    with raises(ValueError, FRAME + "checksumMismatch 0 2443234960"):
        reqresp.decode_payload(MAX_PAYLOAD_SIZE, 0, 100, message)


def test_missing_stream_identifier():
    message = _varint(4) + _uncompressed(PAYLOAD)
    with raises(ValueError, FRAME + "missingStreamIdentifier (some 1)"):
        reqresp.decode_payload(MAX_PAYLOAD_SIZE, 0, 100, message)


def test_success_chunk_with_fork_digest():
    digest = bytes.fromhex("6a95a1a9")
    chunk = bytes([0]) + digest + _varint(4) + STREAM_IDENTIFIER + _uncompressed(PAYLOAD)
    assert reqresp.decode_response_chunk(MAX_PAYLOAD_SIZE, 4, 0, 100, chunk) == (0, digest, PAYLOAD)


def test_success_chunk_without_context():
    chunk = bytes([0]) + _varint(4) + STREAM_IDENTIFIER + _uncompressed(PAYLOAD)
    assert reqresp.decode_response_chunk(MAX_PAYLOAD_SIZE, 0, 0, 100, chunk) == (0, b"", PAYLOAD)


def test_error_chunk():
    # An error carries no context bytes, even on a method that sends a fork digest.
    message = b"bad request"
    chunk = bytes([1]) + _varint(len(message)) + STREAM_IDENTIFIER + _uncompressed(message)
    assert reqresp.decode_response_chunk(MAX_PAYLOAD_SIZE, 4, 0, 0, chunk) == (1, b"", message)


def test_request_specific_code():
    chunk = bytes([200]) + _varint(1) + STREAM_IDENTIFIER + _uncompressed(b"x")
    assert reqresp.decode_response_chunk(MAX_PAYLOAD_SIZE, 4, 0, 0, chunk) == (200, b"", b"x")


def test_error_message_too_long():
    message = bytes(reqresp.MAX_ERROR_MESSAGE_SIZE + 1)
    chunk = bytes([2]) + _varint(len(message)) + STREAM_IDENTIFIER + _uncompressed(message)
    with raises(ValueError, "declared length 257 is above 256"):
        reqresp.decode_response_chunk(MAX_PAYLOAD_SIZE, 0, 0, 1000, chunk)


def test_context_truncated():
    with raises(ValueError, "response chunk has 2 context bytes, not the 4 of the method"):
        reqresp.decode_response_chunk(MAX_PAYLOAD_SIZE, 4, 0, 100, bytes([0, 0x6A, 0x95]))


def test_missing_code():
    with raises(ValueError, "response chunk has no response code"):
        reqresp.decode_response_chunk(MAX_PAYLOAD_SIZE, 0, 0, 100, b"")


def test_success_chunk_below_type_minimum():
    digest = bytes.fromhex("6a95a1a9")
    chunk = bytes([0]) + digest + _varint(4) + STREAM_IDENTIFIER + _uncompressed(PAYLOAD)
    with raises(ValueError, "declared length 4 is below 8"):
        reqresp.decode_response_chunk(MAX_PAYLOAD_SIZE, 4, 8, 100, chunk)


def test_empty_error_message_ignores_type_minimum():
    # An error chunk carries an error message, not the payload type, so it may be empty.
    chunk = bytes([1]) + _varint(0) + STREAM_IDENTIFIER
    assert reqresp.decode_response_chunk(MAX_PAYLOAD_SIZE, 4, 8, 100, chunk) == (1, b"", b"")


# A frame decoder written here checks the encoders that compress.
# It reads blocks with the independent block decoder of the Snappy tests.
# It reads only data chunks, the only chunks that the encoders write.
# A compressor may write other bytes for the same data, so the tests compare the decoded data.
#
# Frames: https://github.com/google/snappy/blob/946606459314e55d029c85f9a8c46f8809467f0f/framing_format.txt


def _read_varint(data: bytes, at: int) -> tuple[int, int]:
    # The value of the varint at `at`, and the position after it.
    value, shift = 0, 0
    while True:
        byte = data[at]
        value |= (byte & 0x7F) << shift
        at += 1
        if byte < 0x80:
            return value, at
        shift += 7


def _decode_frames(stream: bytes) -> tuple[bytes, list[tuple[int, int]]]:
    # The data of a framed stream, and the type and data size of each of its data chunks.
    assert stream.startswith(STREAM_IDENTIFIER)
    data = bytearray()
    chunks: list[tuple[int, int]] = []
    at = len(STREAM_IDENTIFIER)
    while at < len(stream):
        chunk_type = stream[at]
        length = int.from_bytes(stream[at + 1 : at + 4], "little")
        body = stream[at + 4 : at + 4 + length]
        assert len(body) == length
        at += 4 + length
        # Type 0 is a compressed chunk, and type 1 an uncompressed one.
        assert chunk_type in (0x00, 0x01)
        piece = decode_block(body[4:]) if chunk_type == 0x00 else body[4:]
        assert len(piece) <= 65536
        assert body[:4] == _masked_crc(piece).to_bytes(4, "little")
        data += piece
        chunks.append((chunk_type, len(piece)))
    return bytes(data), chunks


def _decode_payload(payload: bytes) -> tuple[bytes, list[tuple[int, int]]]:
    # The data of a payload, checked against its length prefix, and the chunks of its stream.
    length, at = _read_varint(payload, 0)
    assert payload[:at] == _varint(length)
    data, chunks = _decode_frames(payload[at:])
    assert len(data) == length
    return data, chunks


def _noise(n: int) -> bytes:
    # Bytes that do not compress, from a seeded generator.
    return random.Random(2026).randbytes(n)


def test_reference_decoder():
    # The decoder reads the hand-built messages of the tests above.
    uncompressed = _varint(4) + STREAM_IDENTIFIER + _uncompressed(PAYLOAD)
    assert _decode_payload(uncompressed) == (PAYLOAD, [(1, 4)])
    compressed = _varint(4) + STREAM_IDENTIFIER + _compressed_literal(PAYLOAD)
    assert _decode_payload(compressed) == (PAYLOAD, [(0, 4)])
    # 32 zero bytes: a literal of one zero byte, then a copy of 31 bytes from 1 back.
    assert decode_block(bytes.fromhex("2000007a0100")) == bytes(32)


# Each input of the payload encoder, and the type and data size of each chunk that it writes.
# Each chunk holds at most 65536 bytes of data.
PAYLOADS = [
    pytest.param(b"", [], id="empty"),
    pytest.param(PAYLOAD, [(1, 4)], id="4 bytes"),
    pytest.param(bytes(100), [(0, 100)], id="100 zero bytes"),
    pytest.param(_noise(1000), [(1, 1000)], id="incompressible"),
    pytest.param(bytes(65537), [(0, 65536), (1, 1)], id="cut after 65536 bytes"),
    pytest.param(
        _noise(65536) + bytes(70_000), [(1, 65536), (0, 65536), (0, 4464)], id="three chunks"
    ),
]


@pytest.mark.parametrize(("data", "chunks"), PAYLOADS)
def test_encode_payload(data: bytes, chunks: list[tuple[int, int]]):
    payload = reqresp.encode_payload(data)
    assert _decode_payload(payload) == (data, chunks)
    assert reqresp.decode_payload(MAX_PAYLOAD_SIZE, len(data), len(data), payload) == data


# The SSZ objects of the 50 ssz_snappy files of consensus-spec-tests that the Snappy tests read.
# `tests/consensus/snappy/README.md` gives their origin.
@pytest.mark.parametrize("case", SPEC_CASES, ids=[case["file"] for case in SPEC_CASES])
def test_encode_payload_of_spec_objects(case: SpecCase):
    data = spec_object(case)
    decoded, _ = _decode_payload(reqresp.encode_payload(data))
    assert decoded == data


def test_encode_payload_wrong_type():
    with raises(TypeError, "data must be bytes"):
        # A wrong type on purpose: the test asserts the runtime rejection.
        reqresp.encode_payload(bytearray(b"x"))  # ty: ignore[invalid-argument-type]


RESPONSE_CHUNKS = [
    pytest.param(reqresp.ResponseChunk(0, bytes.fromhex("6a95a1a9"), bytes(100)), id="success"),
    pytest.param(reqresp.ResponseChunk(0, b"", PAYLOAD), id="success without context"),
    pytest.param(reqresp.ResponseChunk(1, b"", b"bad request"), id="invalid request"),
    pytest.param(reqresp.ResponseChunk(200, b"", b"x"), id="request specific"),
]


@pytest.mark.parametrize("chunk", RESPONSE_CHUNKS)
def test_encode_response_chunk(chunk: reqresp.ResponseChunk):
    encoded = reqresp.encode_response_chunk(chunk)
    # The code and the context bytes are written as they are, before the payload.
    head = bytes([chunk.code]) + chunk.context
    assert encoded.startswith(head)
    assert _decode_payload(encoded[len(head) :])[0] == chunk.payload
    size = len(chunk.payload)
    assert (
        reqresp.decode_response_chunk(MAX_PAYLOAD_SIZE, len(chunk.context), size, size, encoded)
        == chunk
    )


def test_encode_response_chunk_keeps_any_context():
    # The encoder does not check the context bytes against the code.
    chunk = reqresp.ResponseChunk(2, bytes.fromhex("6a95a1a9"), b"oops")
    encoded = reqresp.encode_response_chunk(chunk)
    assert encoded[:5] == bytes.fromhex("026a95a1a9")
    assert _decode_payload(encoded[5:])[0] == b"oops"


@pytest.mark.parametrize("code", [256, -1, 2**64], ids=["256", "negative", "2^64"])
def test_encode_response_chunk_code_out_of_range(code: int):
    with raises(OverflowError, "code must be in [0, 256)"):
        reqresp.encode_response_chunk(reqresp.ResponseChunk(code, b"", b""))


# Each chunk holds a field of the wrong type on purpose: the test asserts the runtime rejection.
WRONG_TYPES = [
    pytest.param(
        reqresp.ResponseChunk(b"\x00", b"", b""),  # ty: ignore[invalid-argument-type]
        "code must be int",
        id="code",
    ),
    pytest.param(
        reqresp.ResponseChunk(0, "", b""),  # ty: ignore[invalid-argument-type]
        "context and payload must be bytes",
        id="context",
    ),
    pytest.param(
        reqresp.ResponseChunk(0, b"", ""),  # ty: ignore[invalid-argument-type]
        "context and payload must be bytes",
        id="payload",
    ),
]


@pytest.mark.parametrize(("chunk", "message"), WRONG_TYPES)
def test_encode_response_chunk_wrong_type(chunk: reqresp.ResponseChunk, message: str):
    with raises(TypeError, message):
        reqresp.encode_response_chunk(chunk)


# A response is zero or more response chunks, one after the other, on one stream.
# The requester stops at an error code, the end of the stream or a chunk that fails validation.
# It also stops after the number of chunks that it asked for.
# Each stream below is hand-assembled from the framing format.
# The exceptions are the tests that read chunks of the encoder back.

DIGEST = bytes.fromhex("6a95a1a9")


def _success(payload: bytes, context: bytes = DIGEST) -> bytes:
    # Code 0, the context bytes, the varint of the length, then one uncompressed chunk.
    return bytes([0]) + context + _varint(len(payload)) + STREAM_IDENTIFIER + _uncompressed(payload)


def _error(code: int, message: bytes) -> bytes:
    # An error code, no context bytes, then the error message as a payload.
    return bytes([code]) + _varint(len(message)) + STREAM_IDENTIFIER + _uncompressed(message)


def _read(data: bytes, max_chunks: int = 10, context_bytes: int = 4) -> reqresp.ResponseStream:
    return reqresp.read_response_stream(MAX_PAYLOAD_SIZE, context_bytes, 0, 100, max_chunks, data)


def _assert_error(stop: object, code: int, message: str) -> None:
    assert isinstance(stop, reqresp.ReqRespError)
    assert (stop.code, stop.message) == (code, message)


def test_stream_of_two_chunks():
    stream = _success(PAYLOAD) + _success(b"\x01\x02")
    assert _read(stream) == (
        [
            reqresp.ResponseChunk(0, DIGEST, PAYLOAD),
            reqresp.ResponseChunk(0, DIGEST, b"\x01\x02"),
        ],
        "end_of_stream",
    )


def test_empty_stream():
    # A response may have no chunk: the responder closes the stream at once.
    assert _read(b"") == ([], "end_of_stream")


def test_stream_stops_at_the_error_chunk():
    # Only the last chunk may have an error code, so the reader stops there and reads nothing more.
    stream = _success(PAYLOAD) + _error(3, b"no blocks") + b"\xff\xff"
    assert _read(stream) == (
        [reqresp.ResponseChunk(0, DIGEST, PAYLOAD)],
        reqresp.ErrorCodeStop(3, b"no blocks"),
    )


def test_stream_stops_at_a_request_specific_code():
    # Codes from 128 are errors too.
    assert _read(_error(200, b"x") + _success(PAYLOAD)) == ([], reqresp.ErrorCodeStop(200, b"x"))


def test_stream_keeps_the_code_of_an_invalid_error_message():
    # The error code alone stops the reader, so a message above 256 bytes keeps the code.
    read = _read(_success(PAYLOAD) + _error(2, bytes(257)))
    assert read.chunks == [reqresp.ResponseChunk(0, DIGEST, PAYLOAD)]
    assert isinstance(read.stop, reqresp.ErrorCodeStop)
    assert read.stop.code == 2
    _assert_error(read.stop.message, 2, "declared length 257 is above 256")


def test_stream_keeps_the_code_of_an_error_without_message():
    # An error code with nothing after it still stops the reader with that code.
    read = _read(bytes([3]))
    assert read.chunks == []
    assert isinstance(read.stop, reqresp.ErrorCodeStop)
    assert read.stop.code == 3
    _assert_error(read.stop.message, 1, VARINT + "unterminated")


def test_stream_stops_at_the_requested_count():
    # The requester asked for two chunks, and a third remains unread.
    stream = _success(b"\x01") + _success(b"\x02") + _success(b"\x03")
    assert _read(stream, max_chunks=2) == (
        [reqresp.ResponseChunk(0, DIGEST, b"\x01"), reqresp.ResponseChunk(0, DIGEST, b"\x02")],
        "requested_count",
    )


def test_stream_with_exactly_the_requested_count():
    # The stream ends with the last requested chunk, so the reader sees its end.
    stream = _success(b"\x01") + _success(b"\x02")
    assert _read(stream, max_chunks=2).stop == "end_of_stream"


def test_stream_with_no_chunk_requested():
    # With no chunk requested, the reader stops before any chunk, even an error chunk.
    assert _read(_success(PAYLOAD), max_chunks=0) == ([], "requested_count")
    assert _read(_error(3, b"x"), max_chunks=0) == ([], "requested_count")
    assert _read(b"", max_chunks=0) == ([], "end_of_stream")


def test_error_chunk_counts_against_the_requested_count():
    # After the requested chunks, a following error chunk is not read.
    stream = _success(b"\x01") + _error(3, b"x")
    assert _read(stream, max_chunks=1) == (
        [reqresp.ResponseChunk(0, DIGEST, b"\x01")],
        "requested_count",
    )


def test_stream_stops_at_an_invalid_chunk():
    # The chunks before the invalid one are kept, and the error says why reading stopped.
    bad = bytes([0]) + DIGEST + _varint(4) + STREAM_IDENTIFIER + _uncompressed(PAYLOAD, checksum=0)
    read = _read(_success(b"\x01") + bad + _success(b"\x02"))
    assert read.chunks == [reqresp.ResponseChunk(0, DIGEST, b"\x01")]
    _assert_error(read.stop, 5, FRAME + "checksumMismatch 0 2443234960")


def test_stream_cut_inside_a_chunk():
    # The last data chunk declares 8 bytes, and the stream ends after 7 of them.
    read = _read(_success(PAYLOAD)[:-1])
    assert read.chunks == []
    _assert_error(read.stop, 5, FRAME + "chunkPastEnd 8 7")


def test_stream_cut_inside_the_context_bytes():
    read = _read(_success(PAYLOAD) + bytes([0]) + DIGEST[:2])
    assert read.chunks == [reqresp.ResponseChunk(0, DIGEST, PAYLOAD)]
    _assert_error(read.stop, 8, "response chunk has 2 context bytes, not the 4 of the method")


def test_stream_chunk_above_the_type_bound():
    read = _read(_success(bytes(101)))
    _assert_error(read.stop, 2, "declared length 101 is above 100")


def test_stream_reads_no_byte_past_the_compressed_bound():
    # Declared length 4 allows 32 + 4 + 4 // 6 = 36 bytes after the prefix.
    # The identifier (10) and a padding chunk of 4 + 11 leave 11 of the 12 bytes of the data chunk.
    # The reader reads no further, so it sees its data chunk cut after 7 of 8 bytes.
    padded = _varint(4) + STREAM_IDENTIFIER + _chunk(0xFE, bytes(11)) + _uncompressed(PAYLOAD)
    read = _read(bytes([0]) + padded, context_bytes=0)
    _assert_error(read.stop, 5, FRAME + "chunkPastEnd 8 7")
    # The decoder of one chunk counts every byte after the prefix instead.
    with raises(ValueError, "37 compressed bytes, more than 36"):
        reqresp.decode_response_chunk(MAX_PAYLOAD_SIZE, 0, 0, 100, bytes([0]) + padded)


def test_stream_reads_padding_after_a_payload_as_the_next_chunk():
    # A chunk of the framing format after a payload starts the next response chunk.
    # Here the padding chunk fe000000 reads as the error code 254, then a message of length 0.
    # That message has no stream identifier, so it fails, and the reason keeps the code.
    read = _read(_success(PAYLOAD) + _chunk(0xFE, b""))
    assert read.chunks == [reqresp.ResponseChunk(0, DIGEST, PAYLOAD)]
    assert isinstance(read.stop, reqresp.ErrorCodeStop)
    assert read.stop.code == 254
    _assert_error(read.stop.message, 5, FRAME + "missingStreamIdentifier (some 0)")


@pytest.mark.parametrize("chunk", RESPONSE_CHUNKS)
def test_stream_of_one_chunk_reads_as_the_chunk_decoder(chunk: reqresp.ResponseChunk):
    # A chunk that the decoder of one chunk accepts is a stream of one chunk.
    encoded = reqresp.encode_response_chunk(chunk)
    size = len(chunk.payload)
    decoded = reqresp.decode_response_chunk(
        MAX_PAYLOAD_SIZE, len(chunk.context), size, size, encoded
    )
    read = reqresp.read_response_stream(
        MAX_PAYLOAD_SIZE, len(chunk.context), size, size, 1, encoded
    )
    if chunk.code == 0:
        assert read == ([decoded], "end_of_stream")
    else:
        assert read == ([], reqresp.ErrorCodeStop(decoded.code, decoded.payload))


def test_stream_of_encoded_chunks():
    # Chunks of the encoder, one after the other, read back as those chunks.
    chunks = [reqresp.ResponseChunk(0, DIGEST, _noise(n)) for n in (0, 1, 70000, 5)]
    stream = b"".join(reqresp.encode_response_chunk(chunk) for chunk in chunks)
    assert reqresp.read_response_stream(MAX_PAYLOAD_SIZE, 4, 0, 70000, 4, stream) == (
        chunks,
        "end_of_stream",
    )


def test_stream_of_encoded_chunks_then_an_error():
    chunks = [reqresp.ResponseChunk(0, DIGEST, bytes(10)), reqresp.ResponseChunk(2, b"", b"oops")]
    stream = b"".join(reqresp.encode_response_chunk(chunk) for chunk in chunks)
    assert reqresp.read_response_stream(MAX_PAYLOAD_SIZE, 4, 0, 100, 4, stream + b"\x00") == (
        chunks[:1],
        reqresp.ErrorCodeStop(2, b"oops"),
    )


# A responder reads one payload, and the requester half-closes the stream after it.
# A protocol without request content, such as GetMetaData, takes no bytes at all.
# An invalid request gets the error chunk with code 1, InvalidRequest, and an empty message.

REQUEST = _varint(4) + STREAM_IDENTIFIER + _uncompressed(PAYLOAD)
INVALID_REQUEST = reqresp.ResponseChunk(1, b"", b"")


def test_handle_valid_request():
    assert reqresp.handle_request(MAX_PAYLOAD_SIZE, (0, 100), REQUEST) == (PAYLOAD, None)


def test_handle_request_without_content():
    # No request content: the empty request is processed, as no SSZ bytes.
    assert reqresp.handle_request(MAX_PAYLOAD_SIZE, None, b"") == (b"", None)


@pytest.mark.parametrize("data", [b"\x00", REQUEST])
def test_handle_request_without_content_rejects_bytes(data: bytes):
    # Any byte makes a request without content invalid, even a valid payload.
    request, response = reqresp.handle_request(MAX_PAYLOAD_SIZE, None, data)
    _assert_error(request, 11, f"request without content carries {len(data)} bytes")
    assert response == INVALID_REQUEST


def test_handle_request_with_content_rejects_the_empty_request():
    # With bounds, even a type of size zero needs its length prefix.
    request, response = reqresp.handle_request(MAX_PAYLOAD_SIZE, (0, 0), b"")
    _assert_error(request, 1, VARINT + "unterminated")
    assert response == INVALID_REQUEST


@pytest.mark.parametrize(
    ("data", "code", "message"),
    [
        pytest.param(
            REQUEST + _chunk(0xFE, b""),
            10,
            "4 bytes follow the last chunk of the payload",
            id="bytes after",
        ),
        pytest.param(REQUEST[:-1], 5, FRAME + "chunkPastEnd 8 7", id="cut"),
        pytest.param(
            _varint(101) + STREAM_IDENTIFIER, 2, "declared length 101 is above 100", id="long"
        ),
        pytest.param(b"", 1, VARINT + "unterminated", id="empty"),
    ],
)
def test_handle_invalid_request(data: bytes, code: int, message: str):
    request, response = reqresp.handle_request(MAX_PAYLOAD_SIZE, (0, 100), data)
    _assert_error(request, code, message)
    assert response == INVALID_REQUEST


def test_invalid_request_chunk_reads_back():
    # The error chunk is code 1, the varint 0, then a stream with the identifier alone.
    encoded = reqresp.encode_response_chunk(INVALID_REQUEST)
    assert encoded == bytes([1]) + _varint(0) + STREAM_IDENTIFIER
    assert _read(encoded) == ([], reqresp.ErrorCodeStop(1, b""))
