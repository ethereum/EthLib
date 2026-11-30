"""Recursive Length Prefix, the strict encoding of byte strings and nested lists."""

from typing import Any, Literal, overload

# Every domain links into one extension module.
# That module lives in the `cryptography` package.
from ethlib.cryptography import _native
from ethlib.errors import RlpError as RlpError
from ethlib.serialization.rlp._types import Item as Item


def encode(item: bytes | list[Any]) -> bytes:
    """The RLP encoding of an item."""
    # The elements are Any, not Item: a list is invariant, so a list[bytes] is not a list[Item].
    return _native.rlp_encode(item)


def decode(data: bytes) -> Item:
    """The item that the bytes encode, if they encode exactly one item."""
    return _native.rlp_decode(data)


@overload
def decode_as(kind: Literal["nat", "u256", "uint64"], data: bytes) -> int: ...
@overload
def decode_as(kind: Literal["bool"], data: bytes) -> bool: ...
@overload
def decode_as(kind: Literal["address"], data: bytes) -> bytes: ...
@overload
def decode_as(kind: Literal["recipient"], data: bytes) -> bytes | None: ...
@overload
def decode_as(kind: Literal["list_nat"], data: bytes) -> list[int]: ...
def decode_as(kind: str, data: bytes) -> int | bool | bytes | list[int] | None:
    """
    The value of one type that the bytes encode.

    The kinds, and the Python value of each:

    - "nat": an int, without bound;
    - "u256" and "uint64": an int below 2^256 or 2^64;
    - "bool": a bool;
    - "address": 20 bytes;
    - "recipient": 20 bytes, or None for a contract creation;
    - "list_nat": a list of int.
    """
    return _native.rlp_decode_as(kind, data)


__all__ = ["Item", "RlpError", "decode", "decode_as", "encode"]
