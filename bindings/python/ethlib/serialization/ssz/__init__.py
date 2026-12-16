"""Simple Serialize, on types and values in their tagged form."""

from collections.abc import Sequence
from typing import Any

# Every domain links into one extension module.
# That module lives in the `cryptography` package.
from ethlib._types import JsonValue
from ethlib.cryptography import _native
from ethlib.errors import SszError


def serialize(ssz_type: str | dict[str, Any], value: dict[str, Any]) -> bytes:
    """The SSZ bytes of a value of a type, for example {"uint": 258} of type {"uint": 2}."""
    return _native.ssz_serialize(ssz_type, value)


def deserialize(ssz_type: str | dict[str, Any], data: bytes) -> dict[str, Any]:
    """The value that SSZ bytes hold for a type, in the form that serialize takes."""
    return _native.ssz_deserialize(ssz_type, data)


def hash_tree_root(ssz_type: str | dict[str, Any], value: dict[str, Any]) -> bytes:
    """The 32-byte hash tree root of a value of a type, in the form that serialize takes."""
    return _native.ssz_hash_tree_root(ssz_type, value)


def get_generalized_index(ssz_type: str | dict[str, Any], *path: int | str) -> int:
    """The generalized index a path selects: positions, field names and words such as "__len__"."""
    return _native.ssz_generalized_index(ssz_type, list(path))


def compute_merkle_proof(
    ssz_type: str | dict[str, Any], value: dict[str, Any], index: int
) -> list[bytes]:
    """The siblings on the path from a generalized index of a value up to its root, bottom first."""
    return _native.ssz_merkle_proof(ssz_type, value, index)


def merkleize_chunks(chunks: Sequence[bytes], limit: int | None = None) -> bytes:
    """The root of 32-byte chunks, padded to a power of two at least the limit or else the count."""
    return _native.ssz_merkleize_chunks(list(chunks), limit)


def verify_merkle_proof(leaf: bytes, branch: Sequence[bytes], index: int, root: bytes) -> bool:
    """Whether a leaf and its branch, bottom first, rebuild the root at a generalized index."""
    return _native.ssz_verify_merkle_proof(leaf, list(branch), index, root)


def compute_merkle_multiproof(
    ssz_type: str | dict[str, Any], value: dict[str, Any], indices: Sequence[int]
) -> list[bytes]:
    """The nodes that prove several generalized indices of a value, by descending helper index."""
    return _native.ssz_merkle_multiproof(ssz_type, value, list(indices))


def verify_merkle_multiproof(
    leaves: Sequence[bytes], proof: Sequence[bytes], indices: Sequence[int], root: bytes
) -> bool:
    """Whether leaves at generalized indices and the nodes they need rebuild the root."""
    return _native.ssz_verify_merkle_multiproof(list(leaves), list(proof), list(indices), root)


def value_of_json(ssz_type: str | dict[str, Any], document: JsonValue) -> dict[str, Any]:
    """The value that a parsed JSON document writes under the JSON mapping of SSZ."""
    return _native.ssz_value_of_json(ssz_type, document)


def json_of_value(ssz_type: str | dict[str, Any], value: dict[str, Any]) -> JsonValue:
    """The parsed JSON document of a value under the JSON mapping of SSZ."""
    return _native.ssz_json_of_value(ssz_type, value)


__all__ = [
    "SszError",
    "compute_merkle_multiproof",
    "compute_merkle_proof",
    "deserialize",
    "eip8526",
    "get_generalized_index",
    "hash_tree_root",
    "json_of_value",
    "merkleize_chunks",
    "serialize",
    "value_of_json",
    "verify_merkle_multiproof",
    "verify_merkle_proof",
]
