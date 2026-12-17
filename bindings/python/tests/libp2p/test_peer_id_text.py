"""The text forms of a peer ID against the examples and the key vector of the peer ID spec."""

import base64

import pytest

from ethlib.networking.libp2p import identity
from raising import raises

# The examples are from "String representation" in peer-ids/peer-ids.md of libp2p/specs.
# The key is the secp256k1 row of "Test vectors" in the same file.
# The pinned commit is 5f432e114507f910297e3c1093c0b9e0eed9a1f6.
#
# The examples name a SHA-256 peer ID as a CID and as a legacy text, and an Ed25519 peer ID.
SHA256_CID = "bafzbeie5745rpv2m6tjyuugywy4d5ewrqgqqhfnf445he3omzpjbx5xqxe"
SHA256_TEXT = "QmYyQSo1c1Ym7orWxLYvCrM2EmxFTANf8wXmmE7DWjhx5N"
ED25519_TEXT = "12D3KooWD3eckifWpRn9wQpMG9R9hX3sD158z7EqHWmweQAJU5SA"
PUBLIC_KEY = bytes.fromhex(
    "08021221037777e994e452c21604f91de093ce415f5432f701dd8cd1a7a6fea0e630bfca99"
)

# The peer ID of the key is its identity multihash: the code 0, the length 37, then the key.
PEER_ID = bytes.fromhex("0025") + PUBLIC_KEY

# The CID is the version 1 and the multicodec libp2p-key 0x72, each one varint byte.
CID_HEADER = bytes.fromhex("0172")


def base32_text(data: bytes) -> str:
    """The multibase text `b` of bytes, from the base32 of the standard library."""
    return "b" + base64.b32encode(data).decode().rstrip("=").lower()


def base32_bytes(text: str) -> bytes:
    """The bytes of a multibase text `b`, from the base32 of the standard library."""
    data = text[1:].upper()
    return base64.b32decode(data + "=" * (-len(data) % 8))


# The multihash of the CID example, read by the standard library: SHA-256 code 0x12, length 32.
SHA256_ID = base32_bytes(SHA256_CID)[len(CID_HEADER) :]

# The legacy text of the key vector, from the algorithm of the base58 draft, run outside EthLib.
PEER_ID_TEXT = "16Uiu2HAmLhLvBoYaoZfaMUKuibM6ac163GwKY74c5kiSLg5KvLpY"


def test_the_cid_example_is_a_sha256_multihash_after_its_header() -> None:
    assert base32_bytes(SHA256_CID)[:4] == CID_HEADER + bytes.fromhex("1220")
    assert len(SHA256_ID) == 34


def test_the_legacy_text_of_the_example_multihash() -> None:
    assert identity.peer_id_text(SHA256_ID) == SHA256_TEXT


def test_the_cid_text_of_the_example_multihash() -> None:
    assert identity.peer_id_cid_text(SHA256_ID) == SHA256_CID


# The legacy text is the base58btc of the bytes, so the vectors of the base58 draft apply.
# They are in section 5 of draft-msporny-base58-03.
@pytest.mark.parametrize(
    ("data", "text"),
    [
        (b"Hello World!", "2NEpo7TZRRrLZSi2U"),
        (
            b"The quick brown fox jumps over the lazy dog.",
            "USm3fpXnKG5EUBx2ndxBDMPVciP5hGey2Jh4NDv6gmeo1LkMeiKrLJUUBk6Z",
        ),
        # Each leading zero byte is one `1`.
        (bytes.fromhex("0000287fb4cd"), "11233QC4"),
    ],
)
def test_the_legacy_text_is_base58btc(data: bytes, text: str) -> None:
    assert identity.peer_id_text(data) == text


def test_the_legacy_text_of_the_key_vector() -> None:
    assert identity.peer_id_text(PEER_ID) == PEER_ID_TEXT


def test_the_cid_text_of_the_key_vector() -> None:
    assert identity.peer_id_cid_text(PEER_ID) == base32_text(CID_HEADER + PEER_ID)


@pytest.mark.parametrize(
    "text",
    [
        PEER_ID_TEXT,
        base32_text(CID_HEADER + PEER_ID),
        # Multibase base32 is read in either case, after `b` or after `B`.
        base32_text(CID_HEADER + PEER_ID).upper(),
        "b" + base32_text(CID_HEADER + PEER_ID)[1:].upper(),
    ],
)
def test_each_text_form_names_the_key_vector(text: str) -> None:
    assert identity.decode_peer_id_text(text) == PUBLIC_KEY


TEXT = "libp2p peer ID text rejected: EthLib.Networking.Libp2p.PeerIdTextError."
IDENTITY = "EthLib.Networking.Libp2p.IdentityError."
UVARINT = "EthLib.Networking.Encoding.Uvarint.UvarintError."
VARINT = "EthLib.Networking.Encoding.Varint.VarintError."


# Each example is a peer ID that EthLib reads as a multihash, then rejects: it is no secp256k1 key.
# The error carries the first two bytes of the multihash, in decimal.
@pytest.mark.parametrize(
    ("text", "header"),
    [
        # A SHA-256 multihash, code 0x12 and length 32, as a CID and as a legacy text.
        (SHA256_CID, "[18, 32]"),
        (SHA256_TEXT, "[18, 32]"),
        # An identity multihash of 36 bytes, the length of an Ed25519 key protobuf.
        (ED25519_TEXT, "[0, 36]"),
    ],
)
def test_the_examples_of_other_keys_are_rejected(text: str, header: str) -> None:
    message = TEXT + "peerId (" + IDENTITY + "peerId " + header + ")"
    with raises(identity.Libp2pIdentityError, message) as info:
        identity.decode_peer_id_text(text)
    assert info.value.code == 107


@pytest.mark.parametrize(
    "text",
    [
        "",
        # The multibase prefixes of base58btc, base16 and base36, which EthLib does not read.
        "z" + PEER_ID_TEXT,
        "f" + (CID_HEADER + PEER_ID).hex(),
        "k51qzi5uqu5dl",
        # A base58 text that starts with neither `1` nor `Qm`.
        SHA256_TEXT[1:],
    ],
)
def test_a_text_of_another_form_is_rejected(text: str) -> None:
    with raises(identity.Libp2pIdentityError, TEXT + "unknownPrefix") as info:
        identity.decode_peer_id_text(text)
    assert info.value.code == 101


def test_a_legacy_text_outside_the_alphabet_is_rejected() -> None:
    # The base58 alphabet has no `0`, `O`, `I` or `l`.
    message = TEXT + "base58 (EthLib.Networking.Encoding.Base58.Base58Error.invalidChar 5 '0')"
    with raises(identity.Libp2pIdentityError, message) as info:
        identity.decode_peer_id_text(PEER_ID_TEXT[:5] + "0" + PEER_ID_TEXT[6:])
    assert info.value.code == 102


def test_a_cid_text_outside_the_alphabet_is_rejected() -> None:
    # The base32 alphabet has no `1`; the position counts the prefix.
    message = TEXT + "base32 (EthLib.Networking.Encoding.Base32.Base32Error.invalidChar 1 '1')"
    with raises(identity.Libp2pIdentityError, message) as info:
        identity.decode_peer_id_text("b1" + base32_text(CID_HEADER + PEER_ID)[2:])
    assert info.value.code == 103


@pytest.mark.parametrize(
    ("cid", "error", "code"),
    [
        # A CID of version 0 is never written in multibase, and its first byte 0x12 is no version.
        (SHA256_ID, "cidVersion 18", 105),
        (bytes.fromhex("0272") + PEER_ID, "cidVersion 2", 105),
        # The multicodec dag-pb, 0x70, instead of libp2p-key.
        (bytes.fromhex("0170") + PEER_ID, "codec 112", 106),
        # A multicodec varint whose continuation bit is set on its last byte.
        # The printed error is too wide for one line, so it wraps before its argument.
        (
            bytes.fromhex("01f2"),
            "cidVarint\n  (" + UVARINT + "varint (" + VARINT + "unterminated))",
            104,
        ),
    ],
)
def test_a_cid_other_than_a_libp2p_key_cidv1_is_rejected(cid: bytes, error: str, code: int) -> None:
    with raises(identity.Libp2pIdentityError, TEXT + error) as info:
        identity.decode_peer_id_text(base32_text(cid))
    assert info.value.code == code


def test_a_cid_of_a_key_that_is_not_canonical_is_rejected() -> None:
    # The peer ID of x = 0, which no point of the curve has.
    message = TEXT + "peerId (" + IDENTITY + "publicKey)"
    with raises(identity.Libp2pIdentityError, message) as info:
        identity.decode_peer_id_text(base32_text(CID_HEADER + PEER_ID[:7] + bytes(32)))
    assert info.value.code == 107
