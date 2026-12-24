"""Write the negative and boundary vectors of EIP-778 node records, without EthLib."""

import json
import sys
from pathlib import Path

from py_ecc.secp256k1 import N, P, ecdsa_raw_sign, privtopub

# Keccak-256 as the Keccak team specifies it, with the padding byte 0x01 of Ethereum.
# The script checks it below on the record of "Test Vectors" in EIP-778.
_ROUND_CONSTANTS = [
    0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000,
    0x000000000000808B, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
    0x000000000000008A, 0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
    0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
    0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
    0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008,
]  # fmt: skip
_ROTATIONS = [
    [0, 36, 3, 41, 18],
    [1, 44, 10, 45, 2],
    [62, 6, 43, 15, 61],
    [28, 55, 25, 21, 56],
    [27, 20, 39, 8, 14],
]
_MASK = (1 << 64) - 1
_RATE = 136


def _rotate(lane: int, shift: int) -> int:
    return ((lane << shift) | (lane >> (64 - shift))) & _MASK if shift else lane


def _permute(state: list[list[int]]) -> None:
    """Keccak-f[1600] on the lanes state[x][y], in place."""
    for constant in _ROUND_CONSTANTS:
        parity = [
            state[x][0] ^ state[x][1] ^ state[x][2] ^ state[x][3] ^ state[x][4] for x in range(5)
        ]
        for x in range(5):
            mix = parity[(x - 1) % 5] ^ _rotate(parity[(x + 1) % 5], 1)
            for y in range(5):
                state[x][y] ^= mix
        moved = [[0] * 5 for _ in range(5)]
        for x in range(5):
            for y in range(5):
                moved[y][(2 * x + 3 * y) % 5] = _rotate(state[x][y], _ROTATIONS[x][y])
        for x in range(5):
            for y in range(5):
                state[x][y] = moved[x][y] ^ (~moved[(x + 1) % 5][y] & moved[(x + 2) % 5][y])
        state[0][0] ^= constant


def keccak256(data: bytes) -> bytes:
    """The Keccak-256 digest of the data."""
    padded = bytearray(data) + b"\x01" + bytes(-(len(data) + 1) % _RATE)
    padded[-1] |= 0x80
    state = [[0] * 5 for _ in range(5)]
    for start in range(0, len(padded), _RATE):
        block = padded[start : start + _RATE]
        for i in range(_RATE // 8):
            state[i % 5][i // 5] ^= int.from_bytes(block[8 * i : 8 * i + 8], "little")
        _permute(state)
    return b"".join(state[i % 5][i // 5].to_bytes(8, "little") for i in range(4))


def rlp_bytes(data: bytes) -> bytes:
    """The canonical RLP encoding of a byte string."""
    if len(data) == 1 and data[0] < 0x80:
        return data
    return _prefix(0x80, len(data)) + data


def rlp_list(encoded: list[bytes]) -> bytes:
    """The RLP list of items that are already encoded, written as they are."""
    payload = b"".join(encoded)
    return _prefix(0xC0, len(payload)) + payload


def _prefix(offset: int, length: int) -> bytes:
    if length < 56:
        return bytes([offset + length])
    size = length.to_bytes((length.bit_length() + 7) // 8, "big")
    return bytes([offset + 55 + len(size)]) + size


# The private key of "Test Vectors" in EIP-778, and its public key in both SEC 1 forms.
SECRET_KEY = bytes.fromhex("b71c71a67e1177ad4e901695e1b4b9ee17ae16c6668d313eac2f96dbcda3f291")
_X, _Y = privtopub(SECRET_KEY)
COMPRESSED = bytes([2 + _Y % 2]) + _X.to_bytes(32, "big")
UNCOMPRESSED = b"\x04" + _X.to_bytes(32, "big") + _Y.to_bytes(32, "big")

# The pairs of the record of "Test Vectors": id, ip 127.0.0.1, secp256k1 and udp 30303.
ID = (b"id", rlp_bytes(b"v4"))
IP = (b"ip", rlp_bytes(bytes([127, 0, 0, 1])))
KEY = (b"secp256k1", rlp_bytes(COMPRESSED))
UDP = (b"udp", rlp_bytes((30303).to_bytes(2, "big")))
SEQ_ONE = rlp_bytes(b"\x01")


def flat(pairs: list[tuple[bytes, bytes]]) -> list[bytes]:
    """Each key as an RLP string, then its value as given, already encoded."""
    return [x for key, value in pairs for x in (rlp_bytes(key), value)]


def signature(seq: bytes, pairs: list[tuple[bytes, bytes]]) -> tuple[int, int]:
    """The deterministic signature of keccak256([seq, k, v, ...]), with the items as given."""
    _, r, s = ecdsa_raw_sign(keccak256(rlp_list([seq, *flat(pairs)])), SECRET_KEY)
    return r, s


def record(sig: bytes, seq: bytes, pairs: list[tuple[bytes, bytes]]) -> bytes:
    """The record [signature, seq, k, v, ...], with seq and the values as given."""
    return rlp_list([rlp_bytes(sig), seq, *flat(pairs)])


def signed(pairs: list[tuple[bytes, bytes]], seq: bytes = SEQ_ONE) -> bytes:
    """The record of the pairs, signed by the key of the EIP over its own items."""
    r, s = signature(seq, pairs)
    return record(r.to_bytes(32, "big") + s.to_bytes(32, "big"), seq, pairs)


def _check_eip_vector() -> None:
    """Fail unless the helpers rebuild the record and node ID of "Test Vectors" in EIP-778."""
    expected = bytes.fromhex(
        "f884b8407098ad865b00a582051940cb9cf36836572411a47278783077011599ed5cd16b"
        "76f2635f4e234738f30813a89eb9137e3e3df5266e3a1f11df72ecf1145ccb9c01826964"
        "827634826970847f00000189736563703235366b31a103ca634cae0d49acb401d8a4c6b6"
        "fe8c55b70d115bf400769cc1400f3258cd31388375647082765f"
    )
    node_id = "a448f24c6d18e575453db13171562b71999873db5b286df957af199ec94617f7"
    if signed([ID, IP, KEY, UDP]) != expected or keccak256(UNCOMPRESSED[1:]).hex() != node_id:
        raise SystemExit("the helpers do not rebuild the test vector of EIP-778")


def _not_on_curve() -> bytes:
    """The compressed form 02 || x of the smallest x with no point on the curve."""
    x = 1
    # x is the abscissa of a point when x^3 + 7 is a square modulo p (Euler's criterion).
    while pow(x**3 + 7, (P - 1) // 2, P) == 1:
        x += 1
    return b"\x02" + x.to_bytes(32, "big")


def _padded(size: int) -> bytes:
    """A signed record of exactly `size` bytes: the EIP's pairs and a pair z of zero bytes."""
    for length in range(56, 256):
        data = signed([ID, IP, KEY, UDP, (b"z", rlp_bytes(bytes(length)))])
        if len(data) == size:
            return data
    raise SystemExit(f"no record of {size} bytes")


def case(
    name: str, description: str, data: bytes, verifies: bool | None, reason: str | None
) -> dict[str, object]:
    """One case: a record that decodes when `verifies` is a verdict, and its reason or None."""
    return {
        "name": name,
        "description": description,
        "record": "0x" + data.hex(),
        "decodes": verifies is not None,
        "verifies": verifies,
        "reason": reason,
    }


def cases() -> list[dict[str, object]]:
    """Every case, in the order of the README."""
    eip = [ID, IP, KEY, UDP]
    r, s = signature(SEQ_ONE, eip)
    good = r.to_bytes(32, "big") + s.to_bytes(32, "big")
    high = r.to_bytes(32, "big") + (N - s).to_bytes(32, "big")
    ip6 = (b"ip6", rlp_bytes(bytes(15) + b"\x01"))
    tcp = (b"tcp", rlp_bytes((70000).to_bytes(3, "big")))
    seq_2_pow_64 = rlp_bytes((2**64).to_bytes(9, "big"))
    utf8 = [(b"\xfe", rlp_bytes(b"\x01")), (b"\xff", rlp_bytes(b"\x02"))]
    without_udp6 = case(
        "ip6_udp_without_udp6",
        "ip6 ::1 and udp 30303 without udp6, so udp applies to ip6",
        signed([ID, ip6, KEY, UDP]),
        True,
        None,
    )
    without_udp6["endpoints"] = {"ip6": (bytes(15) + b"\x01").hex(), "udp6": 30303}
    return [
        case(
            "signature_65_bytes",
            "the signature of the EIP with the recovery id 0x01 appended",
            record(good + b"\x01", SEQ_ONE, eip),
            False,
            "signature_length",
        ),
        case(
            "signature_63_bytes",
            "the signature of the EIP without its last byte",
            record(good[:63], SEQ_ONE, eip),
            False,
            "signature_length",
        ),
        case(
            "signature_high_s",
            "the signature of the EIP with s replaced by n - s, which EIP-778 accepts",
            record(high, SEQ_ONE, eip),
            True,
            None,
        ),
        case(
            "secp256k1_uncompressed",
            "the 65-byte uncompressed key, signed by that key",
            signed([ID, IP, (b"secp256k1", rlp_bytes(UNCOMPRESSED)), UDP]),
            False,
            "public_key",
        ),
        case(
            "secp256k1_not_on_curve",
            "a 33-byte key whose x has no point on the curve",
            signed([ID, IP, (b"secp256k1", rlp_bytes(_not_on_curve())), UDP]),
            False,
            "public_key",
        ),
        case(
            "keys_unsorted",
            "the pairs ip before id, signed in that order",
            signed([IP, ID, KEY, UDP]),
            None,
            "unsorted_keys",
        ),
        case(
            "key_repeated",
            "the pair ip twice, signed as written",
            signed([ID, IP, IP, KEY, UDP]),
            None,
            "repeated_key",
        ),
        case(
            "size_300_bytes",
            "a signed record of exactly 300 bytes, the largest size",
            _padded(300),
            True,
            None,
        ),
        case(
            "size_301_bytes",
            "a signed record of 301 bytes, one more than the largest size",
            _padded(301),
            None,
            "too_large",
        ),
        case(
            "seq_leading_zero",
            "seq 1 written as the two bytes 00 01, signed as written",
            signed(eip, rlp_bytes(b"\x00\x01")),
            None,
            "invalid_seq",
        ),
        case(
            "seq_2_pow_64",
            "seq 2^64, which does not fit in 64 bits",
            signed(eip, seq_2_pow_64),
            None,
            "invalid_seq",
        ),
        case(
            "value_not_canonical_rlp",
            "a pair zz whose value 81 05 is not canonical RLP, signed as written",
            signed([*eip, (b"zz", bytes.fromhex("8105"))]),
            None,
            "not_canonical_rlp",
        ),
        case(
            "keys_not_utf8",
            "two keys fe and ff that are not UTF-8, both kept as bytes",
            signed([*eip, *utf8]),
            True,
            None,
        ),
        without_udp6,
        case(
            "port_3_bytes",
            "tcp 70000 in three bytes, above the 16 bits of a port",
            signed([ID, IP, KEY, tcp, UDP]),
            True,
            "port",
        ),
    ]


def main() -> None:
    _check_eip_vector()
    out = Path(sys.argv[1]) / "cases.json"
    out.write_text(json.dumps(cases(), indent=1) + "\n")


if __name__ == "__main__":
    main()
