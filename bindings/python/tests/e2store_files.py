"""Write the records, headers and accumulators of e2store history files, without EthLib."""

# The record layout follows the e2store type list of eth-clients/e2store-format-specs.
# The headers follow Appendix B and section 4.3 of the Yellow Paper.

import hashlib
from collections.abc import Sequence
from typing import TypeAlias

from ethlib.cryptography import keccak

# What rlp encodes: a byte string, or a sequence of such items.
RlpInput: TypeAlias = "bytes | Sequence[RlpInput]"


def rlp(item: RlpInput) -> bytes:
    """The RLP of a byte string or a list, from Appendix B of the Yellow Paper."""
    if isinstance(item, bytes):
        if len(item) == 1 and item[0] < 0x80:
            return item
        payload, short, long = item, 0x80, 0xB7
    else:
        payload, short, long = b"".join(rlp(x) for x in item), 0xC0, 0xF7
    if len(payload) < 56:
        return bytes([short + len(payload)]) + payload
    size = len(payload).to_bytes((len(payload).bit_length() + 7) // 8, "big")
    return bytes([long + len(size)]) + size + payload


def scalar(n: int) -> bytes:
    """The big-endian bytes of a number, without leading zeros, as RLP writes a scalar."""
    return n.to_bytes((n.bit_length() + 7) // 8, "big")


def header_rlp(parent: bytes, difficulty: int, number: int) -> bytes:
    """The RLP of a header of the fifteen fields before London."""
    return rlp(
        [
            parent,
            keccak.keccak256(rlp([])),
            bytes(20),
            bytes(32),
            bytes(32),
            bytes(32),
            bytes(256),
            scalar(difficulty),
            scalar(number),
            scalar(5000),
            b"",
            scalar(number),
            b"",
            bytes(32),
            bytes(8),
        ]
    )


def record(type_: int, data: bytes) -> bytes:
    """An e2store record: a 2-byte type, a 4-byte little-endian length, 2 zero bytes, the data."""
    return type_.to_bytes(2, "big") + len(data).to_bytes(4, "little") + bytes(2) + data


def int64(n: int) -> bytes:
    """The 8 little-endian bytes of a signed number, as an index entry."""
    return n.to_bytes(8, "little", signed=True)


def accumulator_root(blocks: list[tuple[bytes, int]]) -> bytes:
    """The SSZ root of a list of at most 8192 pairs of a block hash and a total difficulty."""
    nodes = [hashlib.sha256(h + td.to_bytes(32, "little")).digest() for h, td in blocks]
    zero = bytes(32)
    for _ in range(13):
        if len(nodes) % 2:
            nodes.append(zero)
        nodes = [
            hashlib.sha256(a + b).digest() for a, b in zip(nodes[::2], nodes[1::2], strict=True)
        ]
        zero = hashlib.sha256(zero + zero).digest()
    root = nodes[0] if nodes else zero
    return hashlib.sha256(root + len(blocks).to_bytes(32, "little")).digest()
