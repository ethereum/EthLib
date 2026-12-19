"""Multiaddrs in binary and text form, against the libp2p and multiaddr examples."""

import ipaddress

import pytest

from ethlib.networking.libp2p import multiaddr
from raising import raises

from .test_peer_id_text import (
    BASE58,
    PEER_ID,
    PEER_ID_TEXT,
    SHA256_ID,
    SHA256_TEXT,
    base32_text,
    big_base,
)

# The codes are the rows of protocols.csv in multiformats/multiaddr.
# The pinned commit is 7a0710a4a2a425f9280a148561a3ff5af80aa2f5.
# Each value is 4 or 16 address bytes, a 2-byte big-endian port, a multihash, or nothing.
CODES = {"ip4": 4, "tcp": 6, "udp": 273, "ip6": 41, "p2p": 421, "quic-v1": 461}


def uvarint(n: int) -> bytes:
    """The unsigned varint of multiformats: 7 bits per byte, low group first."""
    out = bytearray()
    while n >= 0x80:
        out.append(n & 0x7F | 0x80)
        n >>= 7
    out.append(n)
    return bytes(out)


def base58_bytes(text: str) -> bytes:
    """The bytes of a base58btc text, with a zero byte per leading `1`."""
    number = 0
    for char in text:
        number = number * 58 + BASE58.index(char)
    zeros = len(text) - len(text.lstrip("1"))
    return bytes(zeros) + number.to_bytes((number.bit_length() + 7) // 8, "big")


def pack(text: str) -> bytes:
    """The binary form of a canonical multiaddr text, from the table and the standard library."""
    fields = text.split("/")[1:]
    out = bytearray()
    while fields:
        name = fields.pop(0)
        out += uvarint(CODES[name])
        if name in ("ip4", "ip6"):
            out += ipaddress.ip_address(fields.pop(0)).packed
        elif name in ("tcp", "udp"):
            out += int(fields.pop(0)).to_bytes(2, "big")
        elif name == "p2p":
            id_ = base58_bytes(fields.pop(0))
            out += uvarint(len(id_)) + id_
    return bytes(out)


def test_the_table_codes_are_one_or_two_varint_bytes() -> None:
    assert uvarint(273) == bytes.fromhex("9102")
    assert uvarint(421) == bytes.fromhex("a503")
    assert uvarint(461) == bytes.fromhex("cd03")
    # EthLib writes the code of quic-v1 as these two bytes too.
    assert multiaddr.from_text("/ip4/1.2.3.4/udp/1/quic-v1").endswith(bytes.fromhex("cd03"))


def test_the_packing_oracle_reads_the_feature_example() -> None:
    # test/multiaddr.feature of multiformats/multiaddr at the pinned commit.
    assert pack("/ip4/192.0.2.42/tcp/443") == bytes.fromhex("04c000022a0601bb")


def test_the_feature_example() -> None:
    # "Simple string form" and "Simple packed form" in test/multiaddr.feature.
    packed = bytes.fromhex("04c000022a0601bb")
    assert multiaddr.from_text("/ip4/192.0.2.42/tcp/443") == packed
    assert multiaddr.to_text(packed) == "/ip4/192.0.2.42/tcp/443"


# The examples of addressing/README.md and quic/README.md in libp2p/specs.
# The pinned commit is 5f432e114507f910297e3c1093c0b9e0eed9a1f6.
# The addressing examples that name a 3-byte ip4 address, such as /ip4/198.51.100, are invalid.
# The two QUIC examples come from quic/README.md.
#
# The last two are the examples of a peer multiaddr in types/p2p.yaml of ethereum/beacon-APIs.
# The pinned commit is f181312900129a17a790babd144999cdb1b20f71.
#
# The peer of the first four addressing examples.
ADDRESSING_PEER = "/p2p/QmbLHAnMoJPWSCR5Zhtx6BHJX9KiKNN6tpvbUcqanj75Nb"
EXAMPLES = [
    "/ip4/147.75.87.27/tcp/4001" + ADDRESSING_PEER,
    "/ip6/2604:1380:4602:5c00::3/tcp/4001" + ADDRESSING_PEER,
    "/ip6/2604:1380:4602:5c00::3/udp/4001/quic-v1" + ADDRESSING_PEER,
    "/ip4/147.75.87.27/udp/4001/quic-v1" + ADDRESSING_PEER,
    "/ip4/192.0.2.0/tcp/5002/p2p/QmdPU7PfRyKehdrP5A3WqmjyD6bhVpU1mLGKppa2FjGDjZ",
    "/ip6/fe80::883:a581:fff1:833",
    "/ip4/198.51.100.0/tcp/1234/p2p/" + SHA256_TEXT,
    "/ip4/127.0.0.1/udp/1234/quic-v1",
    "/ip6/2001:db8:3333:4444:5555:6666:7777:8888/udp/443/quic-v1",
    "/ip4/7.7.7.7/tcp/4242/p2p/QmYyQSo1c1Ym7orWxLYvCrM2EmxFTANf8wXmmE7DWjhx5N",
    "/ip4/7.7.7.7/udp/30303/p2p/QmYyQSo1c1Ym7orWxLYvCrM2EmxFTANf8wXmmE7DWjhx5N",
]


@pytest.mark.parametrize("text", EXAMPLES)
def test_the_examples_read_and_write_back(text: str) -> None:
    packed = multiaddr.from_text(text)
    assert packed == pack(text)
    assert multiaddr.to_text(packed) == text


# The specification does not say whether a trailing slash is accepted, and EthLib refuses it.
@pytest.mark.parametrize("text", EXAMPLES)
def test_a_trailing_slash_is_refused(text: str) -> None:
    # The slash leaves an empty field where the name of the next protocol would be.
    with raises(multiaddr.MultiaddrError, MULTIADDR + 'unknownName ""') as info:
        multiaddr.from_text(text + "/")
    assert info.value.code == 7


def test_a_p2p_value_is_the_multihash_with_its_length() -> None:
    packed = multiaddr.from_text("/p2p/" + SHA256_TEXT)
    assert packed == uvarint(421) + bytes([34]) + SHA256_ID


def test_a_secp256k1_peer_id_is_an_identity_multihash() -> None:
    packed = multiaddr.from_text("/p2p/" + PEER_ID_TEXT)
    assert packed == uvarint(421) + bytes([39]) + PEER_ID
    assert multiaddr.to_text(packed) == "/p2p/" + PEER_ID_TEXT


def test_a_p2p_value_reads_as_a_cid() -> None:
    # Peer-ids, "String representation": a reader accepts a CID of multicodec libp2p-key.
    cid = "bafzbeie5745rpv2m6tjyuugywy4d5ewrqgqqhfnf445he3omzpjbx5xqxe"
    packed = multiaddr.from_text("/ip4/1.2.3.4/p2p/" + cid)
    assert multiaddr.to_text(packed) == "/ip4/1.2.3.4/p2p/" + SHA256_TEXT


# One example of each IPv6 form of RFC 4291 section 2.2, and the RFC 5952 form of the writer.
@pytest.mark.parametrize(
    ("text", "canonical"),
    [
        # Section 4.1: no leading zeros, and section 4.3: lowercase.
        ("2001:0DB8:0000:0000:0000:0000:0000:0001", "2001:db8::1"),
        # Section 4.2.2: one zero group stays.
        ("2001:db8:0:1:1:1:1:1", "2001:db8:0:1:1:1:1:1"),
        # Section 4.2.3: the first of two equal runs of zeros is shortened.
        ("2001:db8:0:0:1:0:0:1", "2001:db8::1:0:0:1"),
        # Section 4.2.3: the longest run of zeros is shortened.
        ("2001:0:0:1:0:0:0:1", "2001:0:0:1::1"),
        ("::", "::"),
        ("::1", "::1"),
        ("1::", "1::"),
        # Section 2.2 of RFC 4291 reads the last 32 bits in dotted decimal.
        # RFC 5952 section 5 covers the text of special addresses.
        # It recommends the mixed notation when a well-known prefix marks an embedded IPv4 address.
        # The writer uses it for the IPv4-mapped prefix ::ffff:0:0/96 of RFC 4291 only.
        ("::ffff:192.0.2.1", "::ffff:192.0.2.1"),
        ("::ffff:c000:201", "::ffff:192.0.2.1"),
        ("::ffff:0.0.0.0", "::ffff:0.0.0.0"),
        # The deprecated IPv4-compatible prefix and the IPv4-translated one stay in hexadecimal.
        ("::13.1.68.3", "::d01:4403"),
        ("::ffff:0:192.0.2.1", "::ffff:0:c000:201"),
        # A prefix that differs in one bit stays in hexadecimal.
        ("1::ffff:192.0.2.1", "1::ffff:c000:201"),
    ],
)
def test_ipv6_text(text: str, canonical: str) -> None:
    packed = multiaddr.from_text("/ip6/" + text)
    assert packed == uvarint(41) + ipaddress.IPv6Address(text).packed
    assert multiaddr.to_text(packed) == "/ip6/" + canonical


@pytest.mark.parametrize("port", [0, 1, 80, 443, 30303, 65535])
def test_ports(port: int) -> None:
    text = f"/ip4/10.0.0.1/tcp/{port}/udp/{port}"
    assert multiaddr.from_text(text) == pack(text)
    assert multiaddr.to_text(pack(text)) == text


MULTIADDR = "libp2p multiaddr rejected: EthLib.Networking.Libp2p.Multiaddr.MultiaddrError."
# A printed error breaks its line before a long argument.
VARINT = "varint\n  (EthLib.Networking.Encoding.Uvarint.UvarintError.varint "
VARINT += "(EthLib.Networking.Encoding.Varint.VarintError."
PEER_ID_TEXT_ERROR = "peerIdText\n  (EthLib.Networking.Libp2p.PeerIdTextError."
PEER_ID_ERROR = "peerId\n  (EthLib.Networking.Libp2p.PeerIdTextError."

# A SHA-256 multihash of 31 bytes, as a CID of multicodec libp2p-key in base32.
SHORT_SHA256_CID = base32_text(bytes([1, 0x72, 0x12, 31]) + bytes(31))


# The rejections of a text, with the code and the message of each.
@pytest.mark.parametrize(
    ("text", "code", "error"),
    [
        # The grammar is (/<name>/<value>)+, so a multiaddr has at least one component.
        ("", 1, "empty"),
        ("/", 1, "empty"),
        ("ip4/1.2.3.4", 6, "noLeadingSlash"),
        # dns, ws and the draft-29 quic are not read, nor the old name ipfs.
        ("/dns4/example.com", 7, 'unknownName "dns4"'),
        ("/ip4/1.2.3.4/udp/1/quic", 7, 'unknownName "quic"'),
        ("/ipfs/" + SHA256_TEXT, 7, 'unknownName "ipfs"'),
        # A trailing slash names an empty protocol.
        ("/ip4/1.2.3.4/", 7, 'unknownName ""'),
        ("/ip4", 8, 'missingValue "ip4"'),
        ("/tcp", 8, 'missingValue "tcp"'),
        # Dotted decimal of four numbers below 256, without leading zeros.
        ("/ip4/1.2.3", 9, 'ip4 "1.2.3"'),
        ("/ip4/1.2.3.256", 9, 'ip4 "1.2.3.256"'),
        ("/ip4/01.2.3.4", 9, 'ip4 "01.2.3.4"'),
        ("/ip4/1.2.3.4.5", 9, 'ip4 "1.2.3.4.5"'),
        ("/ip6/1:2:3:4:5:6:7", 10, 'ip6 "1:2:3:4:5:6:7"'),
        ("/ip6/1::2::3", 10, 'ip6 "1::2::3"'),
        ("/ip6/12345::", 10, 'ip6 "12345::"'),
        ("/ip6/1.2.3.4", 10, 'ip6 "1.2.3.4"'),
        # An IPv4 tail can only end the address.
        ("/ip6/::1.2.3.4:1", 10, 'ip6 "::1.2.3.4:1"'),
        # A decimal port below 2^16 without leading zeros or a sign.
        ("/tcp/65536", 11, 'port "65536"'),
        ("/tcp/080", 11, 'port "080"'),
        ("/udp/+1", 11, 'port "+1"'),
        ("/udp/", 11, 'port ""'),
        # Multibase gives 0 to base2, which no peer ID text uses.
        ("/p2p/0x00", 12, PEER_ID_TEXT_ERROR + "unsupportedMultibase '0')"),
        # An identity multihash of 43 bytes is a multihash but no peer ID.
        (
            "/p2p/" + big_base(bytes([0, 43]) + bytes(43), BASE58),
            12,
            PEER_ID_TEXT_ERROR + "notPeerIdMultihash 0 43)",
        ),
        # A SHA-256 multihash of a peer ID has 32 bytes.
        ("/p2p/" + SHORT_SHA256_CID, 12, PEER_ID_TEXT_ERROR + "notPeerIdMultihash 18 31)"),
    ],
)
def test_a_text_is_rejected(text: str, code: int, error: str) -> None:
    with raises(multiaddr.MultiaddrError, MULTIADDR + error) as info:
        multiaddr.from_text(text)
    assert info.value.code == code


# The rejections of a binary form, with the code and the message of each.
@pytest.mark.parametrize(
    ("packed", "code", "error"),
    [
        (b"", 1, "empty"),
        # A varint that does not end, or that has a superfluous zero group.
        (bytes([0x80]), 2, VARINT + "unterminated))"),
        (bytes([0x84, 0x00]), 2, VARINT + "nonMinimal 2))"),
        # quic (460) is not quic-v1 (461).
        (uvarint(460), 3, "unknownCode 460"),
        (uvarint(53), 3, "unknownCode 53"),
        # A value needs more bytes than remain, and the error counts those that remain.
        (bytes([4, 1, 2, 3]), 4, "truncated 3"),
        (bytes([6, 1]), 4, "truncated 1"),
        (uvarint(41) + bytes(15), 4, "truncated 15"),
        (uvarint(421) + bytes([34]) + SHA256_ID[:-1], 4, "truncated 33"),
        (bytes.fromhex("04c000022a0601bb06"), 4, "truncated 0"),
        # A multihash that is no peer ID, with the error of the peer ID reader.
        (uvarint(421) + bytes([3, 0x12, 1, 0]), 5, PEER_ID_ERROR + "notPeerIdMultihash 18 1)"),
        (
            uvarint(421) + bytes([45, 0, 43]) + bytes(43),
            5,
            PEER_ID_ERROR + "notPeerIdMultihash 0 43)",
        ),
    ],
)
def test_a_binary_form_is_rejected(packed: bytes, code: int, error: str) -> None:
    with raises(multiaddr.MultiaddrError, MULTIADDR + error) as info:
        multiaddr.to_text(packed)
    assert info.value.code == code
