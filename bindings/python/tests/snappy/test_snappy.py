"""Snappy blocks and framed streams against hand-built cases and python-snappy output."""

# The two accepted framed streams and the block of 123456789 come from python-snappy.
# The version is python-snappy 0.7.3, on cramjam 2.14.0.
# Every other case is built by hand from format_description.txt and framing_format.txt.
# Both files are in google/snappy.

import random

import pytest

from ethlib.networking import snappy
from raising import raises

A = b"\x41"

# ---- Blocks ---------------------------------------------------------------------------------

# Each block and its data.
BLOCKS = [
    # A literal of two bytes, its length in the tag.
    ("02044142", b"AB"),
    # Two literals in a row, which §2 permits.
    ("0200410042", b"AB"),
    # A literal of 61 bytes, the shortest whose length takes one extra byte (tag 60).
    ("3df03c" + "41" * 61, A * 61),
    # A literal of one byte whose length is written in four extra bytes (tag 63).
    ("01fc0000000041", A),
    # A copy with a one-byte offset: offset 1, length 4.
    ("0500410101", A * 5),
    # A copy with a one-byte offset of 256, so its top bits sit in the tag.
    ("8402f0ff" + bytes(range(256)).hex() + "2100", bytes(range(256)) + bytes([0, 1, 2, 3])),
    # A copy with a two-byte offset: offset 4, length 4.
    ("080c414243440e0400", b"ABCDABCD"),
    # A copy with a four-byte offset: offset 4, length 4.
    ("080c414243440f04000000", b"ABCDABCD"),
    # The example of §2.2: "xab" then a copy of offset 2 and length 4 gives "xababab".
    ("07087861620e0200", b"xababab"),
    # An overlapping copy of offset 1 and length 10: a run of one byte.
    ("0b00411901", A * 11),
    # An empty block: a preamble of zero and no elements.
    ("00", b""),
    # A preamble of one that is not minimally encoded, which §1 allows.
    ("81000041", A),
]


@pytest.mark.parametrize(("block", "data"), BLOCKS)
def test_decompress(block: str, data: bytes) -> None:
    assert snappy.decompress(bytes.fromhex(block)) == data


def _varint(n: int) -> bytes:
    # The preamble: the length in groups of seven bits, low group first (§1).
    out = bytearray()
    while n >= 0x80:
        out.append(n & 0x7F | 0x80)
        n >>= 7
    out.append(n)
    return bytes(out)


def _noise(n: int) -> bytes:
    # Bytes from a fixed seed, which hold no repeat that a copy could use.
    return random.Random(2026).randbytes(n)


# Each input of the compressor, chosen around the bounds of §2.1 and §2.2.
COMPRESS_INPUTS = [
    pytest.param(b"", id="empty"),
    pytest.param(A, id="1 byte"),
    pytest.param(A * 4, id="4 equal bytes"),
    # One byte, then a copy of 64 bytes: the longest that one copy element holds (§2.2.2).
    pytest.param(A * 65, id="65 equal bytes"),
    pytest.param(A * 66, id="66 equal bytes"),
    pytest.param(A * 68, id="68 equal bytes"),
    pytest.param(A * 100_000, id="100000 equal bytes"),
    # The largest offset of a copy with a one-byte offset is 2047 (§2.2.1).
    pytest.param(_noise(2047) * 2, id="repeat at distance 2047"),
    pytest.param(_noise(2048) * 2, id="repeat at distance 2048"),
    pytest.param(_noise(10_000), id="incompressible"),
]


@pytest.mark.parametrize("data", COMPRESS_INPUTS)
def test_compress_round_trip(data: bytes) -> None:
    block = snappy.compress(data)
    # The block starts with the length of the data (§1), and decompresses back to it.
    assert block.startswith(_varint(len(data)))
    assert snappy.decompress(block) == data


def test_compress_long_run() -> None:
    # A run of one byte is one literal and copies of offset 1, far shorter than the run.
    data = A * 100_000
    assert len(snappy.compress(data)) < len(data) // 10


# Each rejected block and the fault that rejects it, one per fault.
BAD_BLOCKS = [
    # No bytes at all.
    ("", "preambleTruncated"),
    # A preamble whose last byte still carries the continuation bit.
    ("80", "preambleTruncated"),
    # A preamble that does not end within five bytes.
    ("808080808000", "preambleTooLong"),
    # A preamble declaring 2^32 bytes, one more than allowed.
    ("8080808010", "preambleTooLarge 4294967296"),
    # A literal of three bytes with one byte left in the input.
    ("050841", "literalPastEnd 3 1"),
    # A literal whose two length bytes are cut off after one.
    ("05f400", "literalPastEnd 2 1"),
    # A copy with a two-byte offset and no offset bytes.
    ("0500410e", "copyPastEnd 2 0"),
    # A copy with offset zero.
    ("0500410100", "copyOffsetZero 1"),
    # A copy of offset 5 after one byte of output.
    ("0500410105", "copyOffsetTooLarge 5 1"),
    # A block that starts with a copy.
    ("040101", "copyOffsetTooLarge 1 0"),
    # An output of one byte where the preamble declared two.
    ("020041", "lengthMismatch 2 1"),
    # An output of two bytes where the preamble declared one.
    ("01044142", "lengthMismatch 1 2"),
    # The same literal, then a copy with offset zero: the literal already passes the length.
    ("010441420100", "lengthMismatch 1 2"),
    # A copy of four bytes that would take one byte of output past the four declared.
    ("0400410101", "lengthMismatch 4 5"),
]


@pytest.mark.parametrize(("block", "fault"), BAD_BLOCKS)
def test_decompress_rejected(block: str, fault: str) -> None:
    with raises(ValueError, "block rejected: EthLib.Networking.Snappy.SnappyError." + fault):
        snappy.decompress(bytes.fromhex(block))


# ---- Frames ---------------------------------------------------------------------------------

STREAM_IDENTIFIER = bytes.fromhex("ff060000734e61507059")

# The nine bytes 123456789 in one uncompressed chunk, as python-snappy frames them.
FRAMED_DIGITS = STREAM_IDENTIFIER + bytes.fromhex("010d0000e5b08ac7") + b"123456789"


def test_masked_crc() -> None:
    # The CRC-32C of 123456789 is the check value 0xe3069283 of the CRC catalogue.
    # Rotated right by 15 bits and added to 0xa282ead8, it gives 0xc78ab0e5.
    assert snappy.masked_crc(b"123456789") == 0xC78AB0E5


def test_framed_digits() -> None:
    assert snappy.decode_frames(FRAMED_DIGITS) == b"123456789"
    # The encoder writes the same stream, byte for byte.
    assert snappy.encode_frames_literal(b"123456789") == FRAMED_DIGITS


# 32 zero bytes in one compressed chunk, as python-snappy frames them.
# The block is the length 32, a literal of one zero byte, and a copy of 31 bytes from 1 back.
FRAMED_ZEROS = STREAM_IDENTIFIER + bytes.fromhex("000a0000faffd70f2000007a0100")


def test_framed_zeros() -> None:
    assert snappy.decode_frames(FRAMED_ZEROS) == bytes(32)


def test_framed_empty() -> None:
    # The encoder writes the stream identifier alone, which decodes to nothing.
    assert snappy.encode_frames_literal(b"") == STREAM_IDENTIFIER
    assert snappy.decode_frames(STREAM_IDENTIFIER) == b""


def test_skipped_chunks() -> None:
    # A second stream identifier, then a padding chunk and a reserved skippable chunk, add nothing.
    stream = STREAM_IDENTIFIER * 2 + bytes.fromhex("fe02000000008001000041")
    assert snappy.decode_frames(stream) == b""


def test_million_padding_chunks() -> None:
    # Each padding chunk adds nothing, and the decoder reads them all without running out of stack.
    stream = STREAM_IDENTIFIER + bytes.fromhex("fe000000") * 1_000_000
    assert snappy.decode_frames(stream + FRAMED_DIGITS[len(STREAM_IDENTIFIER) :]) == b"123456789"


def test_encode_frames_python_snappy() -> None:
    # The encoder that compresses writes both python-snappy streams, byte for byte.
    # The digits do not compress, so their chunk stays uncompressed.
    assert snappy.encode_frames(b"123456789") == FRAMED_DIGITS
    assert snappy.encode_frames(bytes(32)) == FRAMED_ZEROS


def _chunks(stream: bytes) -> list[tuple[int, bytes]]:
    # The type and body of each chunk after the stream identifier (framing_format.txt §1).
    assert stream.startswith(STREAM_IDENTIFIER)
    chunks: list[tuple[int, bytes]] = []
    at = len(STREAM_IDENTIFIER)
    while at < len(stream):
        length = int.from_bytes(stream[at + 1 : at + 4], "little")
        chunks.append((stream[at], stream[at + 4 : at + 4 + length]))
        at += 4 + length
    assert at == len(stream)
    return chunks


# Each input of the encoder that compresses, and the type of each of its chunks.
# Type 0 is a compressed chunk (§4.2), and type 1 an uncompressed chunk (§4.3).
ENCODE_FRAMES_INPUTS = [
    pytest.param(b"", [], id="empty"),
    pytest.param(b"\x5a", [1], id="1 byte"),
    pytest.param(bytes(100), [0], id="100 zero bytes"),
    pytest.param(_noise(1000), [1], id="incompressible"),
    pytest.param(bytes(65536), [0], id="one full chunk"),
    # The data is cut after 65536 bytes, and the last byte alone does not compress.
    pytest.param(bytes(65537), [0, 1], id="cut after 65536 bytes"),
    pytest.param(_noise(65536) + bytes(70_000), [1, 0, 0], id="three chunks"),
]


@pytest.mark.parametrize(("data", "types"), ENCODE_FRAMES_INPUTS)
def test_encode_frames(data: bytes, types: list[int]) -> None:
    stream = snappy.encode_frames(data)
    assert snappy.decode_frames(stream) == data
    assert len(stream) <= len(snappy.encode_frames_literal(data))
    chunks = _chunks(stream)
    assert [kind for kind, _ in chunks] == types
    for i, (kind, body) in enumerate(chunks):
        piece = data[65536 * i : 65536 * (i + 1)]
        # Each chunk stores the masked CRC-32C of its uncompressed bytes, little-endian (§3).
        assert body[:4] == snappy.masked_crc(piece).to_bytes(4, "little")
        block = snappy.compress(piece)
        if kind == 0:
            # A compressed chunk is chosen only when its block is shorter than the bytes.
            assert body[4:] == block
            assert len(block) < len(piece)
        else:
            assert body[4:] == piece
            assert len(block) >= len(piece)


# Each rejected stream and the fault that rejects it.
BAD_STREAMS = [
    # No bytes at all.
    (b"", "missingStreamIdentifier none"),
    # An uncompressed chunk first, without the stream identifier.
    (FRAMED_DIGITS[10:], "missingStreamIdentifier (some 1)"),
    # A stream identifier chunk that holds sNaPpX.
    (bytes.fromhex("ff060000734e61507058"), "badStreamIdentifier 6"),
    # A stream that ends after two bytes of a chunk header.
    (STREAM_IDENTIFIER + bytes.fromhex("010d"), "headerTruncated 2"),
    # A chunk that declares 13 bytes, with 12 left.
    (FRAMED_DIGITS[:-1], "chunkPastEnd 13 12"),
    # An uncompressed chunk of three bytes, too short for its checksum.
    (STREAM_IDENTIFIER + bytes.fromhex("01030000000000"), "checksumTruncated 3"),
    # The digits chunk with its last checksum byte changed from c7 to c6.
    (
        FRAMED_DIGITS[:17] + b"\xc6" + FRAMED_DIGITS[18:],
        f"checksumMismatch {0xC68AB0E5} {0xC78AB0E5}",
    ),
    # A compressed chunk whose block declares 65537 bytes.
    (STREAM_IDENTIFIER + bytes.fromhex("0007000000000000818004"), "chunkTooLarge 65537"),
    # A compressed chunk whose block starts with a copy.
    (
        STREAM_IDENTIFIER + bytes.fromhex("0007000000000000040101"),
        "block (EthLib.Networking.Snappy.SnappyError.copyOffsetTooLarge 1 0)",
    ),
    # A chunk of type 0x02, the first reserved unskippable type.
    (STREAM_IDENTIFIER + bytes.fromhex("02000000"), "reservedUnskippable 2"),
]


@pytest.mark.parametrize(("stream", "fault"), BAD_STREAMS)
def test_decode_frames_rejected(stream: bytes, fault: str) -> None:
    with raises(ValueError, "stream rejected: EthLib.Networking.Snappy.FrameError." + fault):
        snappy.decode_frames(stream)
