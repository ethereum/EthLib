"""The gossip message ID against IDs computed with hashlib."""

import hashlib

import pytest

from ethlib.errors import GossipError
from ethlib.networking import gossip
from raising import raises

# The payload is 32 zero bytes.
# python-snappy 0.7.3 (on cramjam 2.14.0) compresses it to 20 00 00 7a 01 00.
# They are the length 32, a literal of one zero byte, and a copy of 31 bytes from 1 byte back.
# The raw payload is not a Snappy block.
# Its first byte declares an empty block, and 31 more bytes follow.
PAYLOAD = bytes(32)
COMPRESSED = bytes.fromhex("2000007a0100")
RAW = PAYLOAD

# The beacon block topic; the ID reads it only as bytes, so any fork digest would do.
TOPIC = b"/eth2/afcaaba0/beacon_block/ssz_snappy"

# The payload cap of the consensus layer, MAX_PAYLOAD_SIZE: 10 MiB.
MAX = 10 * 2**20

VALID = bytes.fromhex("01000000")
INVALID = bytes.fromhex("00000000")


def _id(*parts: bytes) -> bytes:
    return hashlib.sha256(b"".join(parts)).digest()[:20]


def _length(topic: bytes) -> bytes:
    return len(topic).to_bytes(8, "little")


def test_phase0_valid() -> None:
    expected = bytes.fromhex("11bc115c0226329c9a35a7fee1d29c1f5248e0f7")
    assert expected == _id(VALID, PAYLOAD)
    assert gossip.message_id("phase0", TOPIC, COMPRESSED, max_payload_size=MAX) == expected


def test_phase0_invalid() -> None:
    expected = bytes.fromhex("6db65fd59fd356f6729140571b5bcd6bb3b83492")
    assert expected == _id(INVALID, RAW)
    assert gossip.message_id("phase0", TOPIC, RAW, max_payload_size=MAX) == expected


def test_altair_valid() -> None:
    expected = bytes.fromhex("df1bb54c62c1776b5028f44cb879b2b4f3926c09")
    assert expected == _id(VALID, _length(TOPIC), TOPIC, PAYLOAD)
    assert gossip.message_id("altair", TOPIC, COMPRESSED, max_payload_size=MAX) == expected


def test_altair_invalid() -> None:
    expected = bytes.fromhex("723e3f2785c7227da1fe5cb06a5ed46a3a647ad4")
    assert expected == _id(INVALID, _length(TOPIC), TOPIC, RAW)
    assert gossip.message_id("altair", TOPIC, RAW, max_payload_size=MAX) == expected


def test_altair_empty() -> None:
    # Empty data is not a Snappy block, since a block starts with its length.
    expected = bytes.fromhex("15ec7bf0b50732b49f8228e07d24365338f9e3ab")
    assert expected == _id(INVALID, bytes(8))
    assert gossip.message_id("altair", b"", b"", max_payload_size=MAX) == expected


def test_phase0_long_preamble() -> None:
    # The length 0 written in six preamble bytes, one more than a 32-bit length ever needs.
    # No byte among the first five terminates the length, so the message ID hashes the raw data.
    # python-snappy decompresses it to the empty payload, which would give _id(VALID) instead.
    data = bytes.fromhex("808080808000")
    expected = bytes.fromhex("f50bf126b68e05a9aa7f6c4f039ab9ad253fd405")
    assert expected == _id(INVALID, data)
    assert expected != _id(VALID)
    assert gossip.message_id("phase0", TOPIC, data, max_payload_size=MAX) == expected


@pytest.mark.parametrize(
    "fork", ["bellatrix", "shapella", "dencun", "pectra", "fusaka", "glamsterdam", "heze"]
)
def test_later_forks_keep_altair(fork: str) -> None:
    assert gossip.message_id(fork, TOPIC, COMPRESSED, max_payload_size=MAX) == _id(
        VALID, _length(TOPIC), TOPIC, PAYLOAD
    )


def test_phase0_ignores_topic() -> None:
    assert gossip.message_id("phase0", b"", RAW, max_payload_size=MAX) == gossip.message_id(
        "phase0", TOPIC, RAW, max_payload_size=MAX
    )


def test_unknown_fork() -> None:
    with raises(GossipError, "no fork named nofork"):
        gossip.message_id("nofork", TOPIC, RAW, max_payload_size=MAX)


def test_fork_name_as_bytes() -> None:
    """A fork name crosses as a `str`, so bytes fail with code 0."""
    with raises(GossipError, "expected a str") as error:
        # A wrong type on purpose: the test asserts the runtime rejection.
        gossip.message_id(b"phase0", TOPIC, RAW, max_payload_size=MAX)  # ty: ignore[invalid-argument-type]
    assert error.value.code == 0


def test_payload_above_the_cap_is_hashed_as_raw_data() -> None:
    # The compressed payload declares 32 bytes, so a cap of 31 hashes it as raw data.
    expected = _id(INVALID, _length(TOPIC), TOPIC, COMPRESSED)
    assert gossip.message_id("altair", TOPIC, COMPRESSED, max_payload_size=31) == expected
    assert gossip.message_id("altair", TOPIC, COMPRESSED, max_payload_size=32) == _id(
        VALID, _length(TOPIC), TOPIC, PAYLOAD
    )


def _varint(n: int) -> bytes:
    out = bytearray()
    while n >= 0x80:
        out.append(n & 0x7F | 0x80)
        n >>= 7
    return bytes(out + bytes([n]))


def test_valid_block_above_the_cap_is_not_decompressed() -> None:
    # One literal zero byte, then 200 000 copies of 64 bytes from 1 byte back.
    # The block is valid Snappy of 12 800 001 zero bytes, above the cap of 10 MiB.
    # A copy of 64 bytes from 1 byte back is the tag 0xfe and the offset 01 00.
    length = 1 + 64 * 200_000
    data = _varint(length) + bytes(2) + bytes.fromhex("fe0100") * 200_000
    expected = _id(INVALID, _length(TOPIC), TOPIC, data)
    assert gossip.message_id("altair", TOPIC, data, max_payload_size=MAX) == expected


def test_cap_on_the_declared_length_of_a_valid_block() -> None:
    # The same form, small: one literal zero byte, then 10 copies of 64 bytes, 641 zero bytes.
    length = 1 + 64 * 10
    data = _varint(length) + bytes(2) + bytes.fromhex("fe0100") * 10
    valid = _id(VALID, _length(TOPIC), TOPIC, bytes(length))
    assert gossip.message_id("altair", TOPIC, data, max_payload_size=length) == valid
    invalid = _id(INVALID, _length(TOPIC), TOPIC, data)
    assert gossip.message_id("altair", TOPIC, data, max_payload_size=length - 1) == invalid
