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
CID = CID_HEADER + PEER_ID

# The alphabet of section 2 of draft-msporny-base58-03, and the base36 alphabet of multibase.
BASE58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
BASE36 = "0123456789abcdefghijklmnopqrstuvwxyz"


def big_base(data: bytes, alphabet: str) -> str:
    """Bytes as one number in the radix of the alphabet, with a zero digit per leading zero byte."""
    zeros = len(data) - len(data.lstrip(b"\0"))
    number = int.from_bytes(data, "big")
    digits = []
    while number:
        number, digit = divmod(number, len(alphabet))
        digits.append(alphabet[digit])
    return alphabet[0] * zeros + "".join(reversed(digits))


def base32_text(data: bytes) -> str:
    """Bytes in multibase base32, prefix `b`, from the standard library."""
    return "b" + base64.b32encode(data).decode().rstrip("=").lower()


def base32_bytes(text: str) -> bytes:
    """The bytes of a text in multibase base32, prefix `b`, from the standard library."""
    data = text[1:].upper()
    return base64.b32decode(data + "=" * (-len(data) % 8))


# The multihash of the CID example, read by the standard library: SHA-256 code 0x12, length 32.
SHA256_ID = base32_bytes(SHA256_CID)[len(CID_HEADER) :]

# The legacy text of the key vector, from the reference encoder above.
PEER_ID_TEXT = big_base(PEER_ID, BASE58)


# The reference encoder writes the published examples.
# The base58 texts are from section 5 of draft-msporny-base58-03.
# The base36 texts are from rfcs/Base36.md and tests/basic.csv of multiformats/multibase.
# Its pinned commit is d7406cdea189b82a0b3937f5737b440f5fa92f92.
@pytest.mark.parametrize(
    ("data", "alphabet", "text"),
    [
        (b"Hello World!", BASE58, "2NEpo7TZRRrLZSi2U"),
        (bytes.fromhex("0000287fb4cd"), BASE58, "11233QC4"),
        (b"yes mani !", BASE58, "7paNL19xttacUY"),
        (bytes.fromhex("0001"), BASE36, "01"),
        (bytes.fromhex("0000ff"), BASE36, "0073"),
        (bytes.fromhex("0100"), BASE36, "74"),
        (b"yes mani !", BASE36, "2lcpzo5yikidynfl"),
    ],
)
def test_the_reference_encoder_writes_the_published_examples(
    data: bytes, alphabet: str, text: str
) -> None:
    assert big_base(data, alphabet) == text


def test_the_cid_example_is_a_sha256_multihash_after_its_header() -> None:
    assert base32_bytes(SHA256_CID)[:4] == CID_HEADER + bytes.fromhex("1220")
    assert len(SHA256_ID) == 34


def test_the_legacy_text_of_the_example_multihash() -> None:
    assert identity.peer_id_text(SHA256_ID) == SHA256_TEXT


def test_the_cid_text_of_the_example_multihash() -> None:
    assert identity.peer_id_cid_text(SHA256_ID) == SHA256_CID


# Both texts of the SHA-256 example name its multihash.
@pytest.mark.parametrize("text", [SHA256_CID, SHA256_TEXT])
def test_the_sha256_examples_name_their_multihash(text: str) -> None:
    assert identity.multihash_of_peer_id_text(text) == SHA256_ID


def test_the_ed25519_example_names_an_identity_multihash() -> None:
    multihash = identity.multihash_of_peer_id_text(ED25519_TEXT)
    # The identity code 0, then the length 36 of an Ed25519 key protobuf, then the key.
    assert multihash[:2] == bytes.fromhex("0024")
    assert len(multihash) == 38
    assert big_base(multihash, BASE58) == ED25519_TEXT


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
    assert identity.peer_id_cid_text(PEER_ID) == base32_text(CID)


# The CID of the key vector in each multibase that EthLib reads, written by independent encoders.
@pytest.mark.parametrize(
    "text",
    [
        PEER_ID_TEXT,
        base32_text(CID),
        # Multibase base32 is read in either case, after `b` or after `B`.
        base32_text(CID).upper(),
        "b" + base32_text(CID)[1:].upper(),
        "z" + big_base(CID, BASE58),
        "f" + CID.hex(),
        "F" + CID.hex().upper(),
        "k" + big_base(CID, BASE36),
        "K" + big_base(CID, BASE36).upper(),
        # The test vectors of multibase read base16 and base36 in either case after either prefix.
        "f" + CID.hex().upper(),
        "K" + big_base(CID, BASE36),
    ],
)
def test_each_text_form_names_the_key_vector(text: str) -> None:
    assert identity.multihash_of_peer_id_text(text) == PEER_ID
    assert identity.decode_peer_id_text(text) == PUBLIC_KEY


TEXT = "libp2p peer ID text rejected: EthLib.Networking.Libp2p.PeerIdTextError."
IDENTITY = "EthLib.Networking.Libp2p.IdentityError."
BASEX = "EthLib.Networking.Encoding.BaseX.BaseXError."
MULTIHASH = "EthLib.Networking.Encoding.Multihash.MultihashError."
UVARINT = "EthLib.Networking.Encoding.Uvarint.UvarintError."
VARINT = "EthLib.Networking.Encoding.Varint.VarintError."


# Each example is a peer ID that EthLib reads as a multihash, then rejects: it is no secp256k1 key.
# The error carries the first two bytes of the multihash, in decimal, and the code of the key error.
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
    assert info.value.code == 2


@pytest.mark.parametrize(
    "text",
    [
        "",
        # `Q` is reserved in the multibase table.
        # So a text that starts with `Q` but not `Qm` has no prefix.
        "Qx" + SHA256_TEXT[2:],
        # `x` is no prefix of the multibase table.
        "x" + CID.hex(),
    ],
)
def test_a_text_of_no_form_is_rejected(text: str) -> None:
    with raises(identity.Libp2pIdentityError, TEXT + "unknownPrefix") as info:
        identity.decode_peer_id_text(text)
    assert info.value.code == 101


@pytest.mark.parametrize(
    ("text", "prefix"),
    [
        # A legacy text without its first `Q` starts with `m`, the prefix of base64.
        (SHA256_TEXT[1:], "m"),
        # The CID of the key vector in base64url.
        ("u" + base64.urlsafe_b64encode(CID).decode().rstrip("="), "u"),
    ],
)
def test_a_cid_in_another_multibase_is_unsupported(text: str, prefix: str) -> None:
    with raises(identity.Libp2pIdentityError, TEXT + f"unsupportedMultibase '{prefix}'") as info:
        identity.decode_peer_id_text(text)
    assert info.value.code == 107


def test_a_legacy_text_outside_the_alphabet_is_rejected() -> None:
    # The base58 alphabet has no `0`, `O`, `I` or `l`.
    message = TEXT + "base58 (" + BASEX + "invalidChar 5 '0')"
    with raises(identity.Libp2pIdentityError, message) as info:
        identity.decode_peer_id_text(PEER_ID_TEXT[:5] + "0" + PEER_ID_TEXT[6:])
    assert info.value.code == 102


def test_a_base58_cid_outside_the_alphabet_is_rejected() -> None:
    # The position counts the prefix `z`.
    message = TEXT + "base58 (" + BASEX + "invalidChar 1 'l')"
    with raises(identity.Libp2pIdentityError, message) as info:
        identity.decode_peer_id_text("zl" + big_base(CID, BASE58)[1:])
    assert info.value.code == 102


def test_a_cid_text_outside_the_alphabet_is_rejected() -> None:
    # The base32 alphabet has no `1`; the position counts the prefix.
    message = TEXT + "base32 (EthLib.Networking.Encoding.Base32.Base32Error.invalidChar 1 '1')"
    with raises(identity.Libp2pIdentityError, message) as info:
        identity.decode_peer_id_text("b1" + base32_text(CID)[2:])
    assert info.value.code == 103


@pytest.mark.parametrize(
    "text",
    [
        # An odd number of hex digits holds no whole byte.
        "f" + CID.hex()[:-1],
        # `g` is no hex digit.
        "F" + CID.hex().upper()[:-1] + "G",
    ],
)
def test_a_base16_cid_that_is_not_hex_is_rejected(text: str) -> None:
    with raises(identity.Libp2pIdentityError, TEXT + "base16") as info:
        identity.decode_peer_id_text(text)
    assert info.value.code == 108


def test_a_base36_cid_outside_the_alphabet_is_rejected() -> None:
    # The position counts the prefix `k`.
    message = TEXT + "base36 (" + BASEX + "invalidChar 2 '!')"
    with raises(identity.Libp2pIdentityError, message) as info:
        identity.decode_peer_id_text("k0!" + big_base(CID, BASE36))
    assert info.value.code == 109


@pytest.mark.parametrize(
    ("text", "size", "actual"),
    [
        # A legacy text of an identity multihash whose size says 5 bytes, but one follows.
        (big_base(bytes.fromhex("0005aa"), BASE58), 5, 1),
        # A CID of a SHA-256 multihash whose size says 32 bytes, but 31 follow.
        (base32_text(CID_HEADER + bytes.fromhex("1220") + bytes(31)), 32, 31),
    ],
)
def test_a_multihash_of_the_wrong_size_is_rejected(text: str, size: int, actual: int) -> None:
    message = TEXT + "multihash (" + MULTIHASH + f"length {size} {actual})"
    with raises(identity.Libp2pIdentityError, message) as info:
        identity.multihash_of_peer_id_text(text)
    assert info.value.code == 110


@pytest.mark.parametrize(
    ("cid", "error", "code"),
    [
        # A CIDv0 is never written in multibase, so its first byte 0x12 reads as the version 18.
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
    assert info.value.code == 1


# The longest peer ID is the identity multihash of a 42-byte key, so its CID has 46 bytes.
LONGEST_CID = CID_HEADER + bytes.fromhex("002a") + bytes(42)


def test_the_longest_peer_id_text_is_read() -> None:
    # In base16 the text has 93 characters, the most of any base that EthLib reads.
    text = "f" + LONGEST_CID.hex()
    assert len(text) == 93
    assert identity.multihash_of_peer_id_text(text) == LONGEST_CID[len(CID_HEADER) :]


def test_a_text_at_the_bound_is_read_past_its_length() -> None:
    # 128 times `1` is 128 zero bytes: the code 0 and the size 0, then 126 bytes.
    message = TEXT + "multihash (" + MULTIHASH + "length 0 126)"
    with raises(identity.Libp2pIdentityError, message) as info:
        identity.multihash_of_peer_id_text("1" * 128)
    assert info.value.code == 110


@pytest.mark.parametrize("text", ["1" * 129, "f" + bytes(64).hex()])
def test_a_text_over_the_bound_is_rejected(text: str) -> None:
    with raises(identity.Libp2pIdentityError, TEXT + f"tooLong {len(text)}") as info:
        identity.decode_peer_id_text(text)
    assert info.value.code == 111


# A key of 60 bytes is over 42, so the spec hashes it with SHA-256.
# So its identity multihash is no peer ID, in any text.
# Its CID has 64 bytes, so its base16 text has 129 characters, over the bound, and is refused first.
LONG_KEY_ID = bytes.fromhex("003c") + bytes(range(60))
LONG_KEY_CID = CID_HEADER + LONG_KEY_ID
NOT_PEER_ID = TEXT + "notPeerIdMultihash 0 60"


@pytest.mark.parametrize(
    ("text", "message", "code"),
    [
        (big_base(LONG_KEY_ID, BASE58), NOT_PEER_ID, 112),
        (base32_text(LONG_KEY_CID), NOT_PEER_ID, 112),
        (base32_text(LONG_KEY_CID).upper(), NOT_PEER_ID, 112),
        ("z" + big_base(LONG_KEY_CID, BASE58), NOT_PEER_ID, 112),
        ("k" + big_base(LONG_KEY_CID, BASE36), NOT_PEER_ID, 112),
        ("K" + big_base(LONG_KEY_CID, BASE36).upper(), NOT_PEER_ID, 112),
        ("f" + LONG_KEY_CID.hex(), TEXT + "tooLong 129", 111),
        ("F" + LONG_KEY_CID.hex().upper(), TEXT + "tooLong 129", 111),
    ],
)
def test_the_identity_multihash_of_a_long_key_is_refused_in_every_base(
    text: str, message: str, code: int
) -> None:
    with raises(identity.Libp2pIdentityError, message) as info:
        identity.multihash_of_peer_id_text(text)
    assert info.value.code == code


@pytest.mark.parametrize(
    ("multihash", "error"),
    [
        # The identity multihash of a 43-byte key, one byte over the 42 that it may hold.
        (bytes.fromhex("002b") + bytes(43), "0 43"),
        # The SHA-256 code 0x12 with a digest of 31 bytes, not 32.
        (bytes.fromhex("121f") + bytes(31), "18 31"),
        # The SHA-512 code 0x13, which no peer ID uses.
        (bytes.fromhex("1340") + bytes(64), "19 64"),
    ],
)
def test_a_multihash_that_is_no_peer_id_is_refused(multihash: bytes, error: str) -> None:
    message = TEXT + "notPeerIdMultihash " + error
    with raises(identity.Libp2pIdentityError, message) as info:
        identity.multihash_of_peer_id_text(base32_text(CID_HEADER + multihash))
    assert info.value.code == 112


# An identity multihash of 42 bytes, the most that a peer ID holds whole, and a SHA-256 multihash.
@pytest.mark.parametrize("multihash", [bytes.fromhex("002a") + bytes(range(42)), SHA256_ID])
def test_each_kind_of_peer_id_multihash_is_read_from_its_legacy_text(multihash: bytes) -> None:
    text = identity.peer_id_text(multihash)
    assert text == big_base(multihash, BASE58)
    assert identity.multihash_of_peer_id_text(text) == multihash
