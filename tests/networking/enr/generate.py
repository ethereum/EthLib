"""Write the negative and boundary vectors of EIP-778 node records, without EthLib."""

import json
import sys
from pathlib import Path
from typing import Literal, TypedDict

from py_ecc.secp256k1 import N, P, ecdsa_raw_sign, privtopub

# Keccak-256 as the Keccak team specifies it, with the padding byte 0x01 of Ethereum.
# Checked below on ShortMsgKAT_256 of the Keccak team and on the record of EIP-778.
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

# The node ID of the EIP's key, keccak256(x || y), and the one that EIP-778 gives.
NODE_ID = keccak256(UNCOMPRESSED[1:])
EIP_NODE_ID = "a448f24c6d18e575453db13171562b71999873db5b286df957af199ec94617f7"

# The pairs of the record of "Test Vectors": id, ip 127.0.0.1, secp256k1 and udp 30303.
ID = (b"id", rlp_bytes(b"v4"))
IP = (b"ip", rlp_bytes(bytes([127, 0, 0, 1])))
KEY = (b"secp256k1", rlp_bytes(COMPRESSED))
UDP = (b"udp", rlp_bytes((30303).to_bytes(2, "big")))
SEQ_ONE = rlp_bytes(b"\x01")


def flat(pairs: list[tuple[bytes, bytes]]) -> list[bytes]:
    """Each key as an RLP string, then its value as given, already encoded."""
    return [x for key, value in pairs for x in (rlp_bytes(key), value)]


def scalars(seq: bytes, pairs: list[tuple[bytes, bytes]]) -> tuple[int, int]:
    """The deterministic (r, s) of keccak256([seq, k, v, ...]), with the items as given."""
    _, r, s = ecdsa_raw_sign(keccak256(rlp_list([seq, *flat(pairs)])), SECRET_KEY)
    return r, s


def to_signature(r: int, s: int) -> bytes:
    """The 64-byte "v4" signature r || s."""
    return r.to_bytes(32, "big") + s.to_bytes(32, "big")


def record(signature: bytes, seq: bytes, pairs: list[tuple[bytes, bytes]]) -> bytes:
    """The record [signature, seq, k, v, ...], with seq and the values as given."""
    return rlp_list([rlp_bytes(signature), seq, *flat(pairs)])


def signed(pairs: list[tuple[bytes, bytes]], *, seq: bytes = SEQ_ONE) -> bytes:
    """The record of the pairs, signed by the key of the EIP over its own items."""
    return record(to_signature(*scalars(seq, pairs)), seq, pairs)


def check_keccak(kat: Path) -> None:
    """Fail unless Keccak-256 matches each byte-aligned digest of ShortMsgKAT_256."""
    lines = kat.read_text().splitlines()
    checked = 0
    for length, message, digest in zip(lines, lines[1:], lines[2:], strict=False):
        if not (length.startswith("Len = ") and message.startswith("Msg = ")):
            continue
        bits = int(length.removeprefix("Len = "))
        if bits % 8 == 0:
            data = bytes.fromhex(message.removeprefix("Msg = "))[: bits // 8]
            if keccak256(data).hex().upper() != digest.removeprefix("MD = "):
                raise SystemExit(f"Keccak-256 differs from ShortMsgKAT_256 at Len = {bits}")
            checked += 1
    if checked == 0:
        raise SystemExit("no digest of ShortMsgKAT_256 was read")


def check_eip_vector() -> None:
    """Fail unless the helpers rebuild the record and node ID of "Test Vectors" in EIP-778."""
    expected = bytes.fromhex(
        "f884b8407098ad865b00a582051940cb9cf36836572411a47278783077011599ed5cd16b"
        "76f2635f4e234738f30813a89eb9137e3e3df5266e3a1f11df72ecf1145ccb9c01826964"
        "827634826970847f00000189736563703235366b31a103ca634cae0d49acb401d8a4c6b6"
        "fe8c55b70d115bf400769cc1400f3258cd31388375647082765f"
    )
    if signed([ID, IP, KEY, UDP]) != expected or NODE_ID.hex() != EIP_NODE_ID:
        raise SystemExit("the helpers do not rebuild the test vector of EIP-778")


def not_on_curve() -> bytes:
    """The compressed form 02 || x of the smallest x with no point on the curve."""
    x = 1
    # x is the abscissa of a point when x^3 + 7 is a square modulo p (Euler's criterion).
    while pow(x**3 + 7, (P - 1) // 2, P) == 1:
        x += 1
    return b"\x02" + x.to_bytes(32, "big")


def padded(size: int) -> bytes:
    """A signed record of exactly `size` bytes: the EIP's pairs and a pair z of zero bytes."""
    for length in range(56, 256):
        data = signed([ID, IP, KEY, UDP, (b"z", rlp_bytes(bytes(length)))])
        if len(data) == size:
            return data
    raise SystemExit(f"no record of {size} bytes")


Basis = Literal["eip", "reading"]
Reason = Literal[
    "signature_length",
    "signature",
    "unknown_scheme",
    "missing_id",
    "trailing_bytes",
    "public_key",
    "unsorted_keys",
    "repeated_key",
    "missing_value",
    "invalid_seq",
    "too_large",
    "not_canonical_rlp",
    "port",
]


class Endpoint(TypedDict):
    """An address with its TCP and UDP ports, each port null when the record has none."""

    ip: str
    tcp: int | None
    udp: int | None


class Endpoints(TypedDict):
    """The IPv4 and the IPv6 endpoint of a record, each null when the record has no address."""

    ip4: Endpoint | None
    ip6: Endpoint | None


class Case(TypedDict):
    """One record and what EIP-778, or EthLib's reading of it, makes of it; null if not reached."""

    name: str
    description: str
    record: str
    basis: Basis
    decodes: bool
    seq: int | None
    verifies: bool | None
    node_id: str | None
    endpoints: Endpoints | None
    reason: Reason | None


# The endpoints of the EIP's record: 127.0.0.1 with the UDP port 30303.
EIP_ENDPOINTS: Endpoints = {"ip4": {"ip": "0x7f000001", "tcp": None, "udp": 30303}, "ip6": None}


def refused(
    name: str, description: str, data: bytes, *, reason: Reason, basis: Basis = "eip"
) -> Case:
    """A case whose bytes are no node record."""
    return {
        "name": name,
        "description": description,
        "record": "0x" + data.hex(),
        "basis": basis,
        "decodes": False,
        "seq": None,
        "verifies": None,
        "node_id": None,
        "endpoints": None,
        "reason": reason,
    }


def decoded(
    name: str,
    description: str,
    data: bytes,
    *,
    seq: int = 1,
    verifies: bool,
    node_id: bytes | None = NODE_ID,
    endpoints: Endpoints | None = EIP_ENDPOINTS,
    reason: Reason | None = None,
    basis: Basis = "eip",
) -> Case:
    """A case whose bytes are a node record, with the result of each later check."""
    return {
        "name": name,
        "description": description,
        "record": "0x" + data.hex(),
        "basis": basis,
        "decodes": True,
        "seq": seq,
        "verifies": verifies,
        "node_id": None if node_id is None else "0x" + node_id.hex(),
        "endpoints": endpoints,
        "reason": reason,
    }


def cases() -> list[Case]:
    """Every case, one change away from the record of EIP-778."""
    eip_pairs = [ID, IP, KEY, UDP]
    r, s = scalars(SEQ_ONE, eip_pairs)
    eip_signature = to_signature(r, s)
    ipv6 = bytes(15) + b"\x01"
    ip6 = (b"ip6", rlp_bytes(ipv6))
    tcp_70000 = (b"tcp", rlp_bytes((70000).to_bytes(3, "big")))
    seq_max = 2**64 - 1
    # The signature of [seq, k, v, ..., zz], the content with a last key and no value.
    _, dangling_r, dangling_s = ecdsa_raw_sign(
        keccak256(rlp_list([SEQ_ONE, *flat(eip_pairs), rlp_bytes(b"zz")])), SECRET_KEY
    )
    non_utf8_pairs = [(b"\xfe", rlp_bytes(b"\x01")), (b"\xff", rlp_bytes(b"\x02"))]
    return [
        decoded(
            "signature_65_bytes",
            "the signature of the EIP with the recovery id 0x01 appended",
            record(eip_signature + b"\x01", SEQ_ONE, eip_pairs),
            verifies=False,
            reason="signature_length",
        ),
        decoded(
            "signature_63_bytes",
            "the signature of the EIP without its last byte",
            record(eip_signature[:63], SEQ_ONE, eip_pairs),
            verifies=False,
            reason="signature_length",
        ),
        decoded(
            "signature_high_s",
            "the signature of the EIP with s replaced by n - s; EIP-778 sets no low-s rule",
            record(to_signature(r, N - s), SEQ_ONE, eip_pairs),
            verifies=True,
            basis="reading",
        ),
        decoded(
            "signature_s_zero",
            "the signature of the EIP with s = 0",
            record(to_signature(r, 0), SEQ_ONE, eip_pairs),
            verifies=False,
            reason="signature",
        ),
        decoded(
            "signature_r_order",
            "the signature of the EIP with r = n, the group order",
            record(to_signature(N, s), SEQ_ONE, eip_pairs),
            verifies=False,
            reason="signature",
        ),
        decoded(
            "seq_not_signed",
            "seq 2 under the signature of seq 1, so the signature does not cover it",
            record(eip_signature, rlp_bytes(b"\x02"), eip_pairs),
            seq=2,
            verifies=False,
            reason="signature",
        ),
        decoded(
            "secp256k1_uncompressed",
            "the 65-byte uncompressed key, signed by that key",
            signed([ID, IP, (b"secp256k1", rlp_bytes(UNCOMPRESSED)), UDP]),
            verifies=False,
            node_id=None,
            reason="public_key",
        ),
        decoded(
            "secp256k1_not_on_curve",
            "a 33-byte key whose x has no point on the curve",
            signed([ID, IP, (b"secp256k1", rlp_bytes(not_on_curve())), UDP]),
            verifies=False,
            node_id=None,
            reason="public_key",
        ),
        decoded(
            "secp256k1_missing",
            "the pairs of the EIP without secp256k1",
            signed([ID, IP, UDP]),
            verifies=False,
            node_id=None,
            reason="public_key",
        ),
        decoded(
            "id_v5",
            "the scheme v5 in place of v4, signed as written",
            signed([(b"id", rlp_bytes(b"v5")), IP, KEY, UDP]),
            verifies=False,
            node_id=None,
            reason="unknown_scheme",
        ),
        refused(
            "id_missing",
            "the pairs of the EIP without id",
            signed([IP, KEY, UDP]),
            reason="missing_id",
        ),
        refused(
            "trailing_byte",
            "the record of the EIP with the byte 00 after it",
            signed(eip_pairs) + b"\x00",
            reason="trailing_bytes",
        ),
        refused(
            "keys_unsorted",
            "the pairs ip before id, signed in that order",
            signed([IP, ID, KEY, UDP]),
            reason="unsorted_keys",
        ),
        refused(
            "key_repeated",
            "the pair ip twice, signed as written",
            signed([ID, IP, IP, KEY, UDP]),
            reason="repeated_key",
        ),
        refused(
            "value_missing",
            "a last key zz with no value, signed as written",
            rlp_list(
                [
                    rlp_bytes(to_signature(dangling_r, dangling_s)),
                    SEQ_ONE,
                    *flat(eip_pairs),
                    rlp_bytes(b"zz"),
                ]
            ),
            reason="missing_value",
        ),
        decoded(
            "value_list",
            "a pair zz whose value is the RLP list [01, 02], which a value may be",
            signed([*eip_pairs, (b"zz", rlp_list([b"\x01", b"\x02"]))]),
            verifies=True,
        ),
        decoded(
            "size_300_bytes",
            "a signed record of exactly 300 bytes, the largest size",
            padded(300),
            verifies=True,
        ),
        refused(
            "size_301_bytes",
            "a signed record of 301 bytes, one more than the largest size",
            padded(301),
            reason="too_large",
            basis="reading",
        ),
        decoded(
            "seq_zero",
            "seq 0, the empty string in RLP",
            signed(eip_pairs, seq=rlp_bytes(b"")),
            seq=0,
            verifies=True,
        ),
        decoded(
            "seq_2_pow_64_minus_1",
            "seq 2^64 - 1, the largest 64-bit unsigned integer",
            signed(eip_pairs, seq=rlp_bytes(seq_max.to_bytes(8, "big"))),
            seq=seq_max,
            verifies=True,
        ),
        refused(
            "seq_2_pow_64",
            "seq 2^64, which does not fit in 64 bits",
            signed(eip_pairs, seq=rlp_bytes((seq_max + 1).to_bytes(9, "big"))),
            reason="invalid_seq",
        ),
        refused(
            "seq_leading_zero",
            "seq 1 written as the two bytes 00 01, signed as written",
            signed(eip_pairs, seq=rlp_bytes(b"\x00\x01")),
            reason="invalid_seq",
            basis="reading",
        ),
        refused(
            "value_not_canonical_rlp",
            "a pair zz whose value 81 05 is not canonical RLP, signed as written",
            signed([*eip_pairs, (b"zz", bytes.fromhex("8105"))]),
            reason="not_canonical_rlp",
            basis="reading",
        ),
        decoded(
            "keys_not_utf8",
            "two more keys fe and ff that are not UTF-8",
            signed([*eip_pairs, *non_utf8_pairs]),
            verifies=True,
        ),
        decoded(
            "ip6_udp_without_udp6",
            "ip6 ::1 in place of ip, and udp 30303 without udp6, so udp applies to ip6",
            signed([ID, ip6, KEY, UDP]),
            verifies=True,
            endpoints={"ip4": None, "ip6": {"ip": "0x" + ipv6.hex(), "tcp": None, "udp": 30303}},
        ),
        decoded(
            "port_3_bytes",
            "tcp 70000 in three bytes, above the 16 bits of a port",
            signed([ID, IP, KEY, tcp_70000, UDP]),
            verifies=True,
            endpoints=None,
            reason="port",
            basis="reading",
        ),
    ]


def main() -> None:
    root = Path(__file__).resolve().parents[3]
    check_keccak(root / "bindings/python/tests/keccak/kat/ShortMsgKAT_256.txt")
    check_eip_vector()
    out = Path(sys.argv[1]) / "cases.json"
    out.write_text(json.dumps(cases(), indent=1) + "\n")


if __name__ == "__main__":
    main()
