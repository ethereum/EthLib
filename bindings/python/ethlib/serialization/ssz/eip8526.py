"""EIP-8526 SHAKE256/320 Simple Serialize (SSZ) roots, indices, and 40-byte Merkle proofs."""

from collections.abc import Sequence
from typing import Any

from ethlib.cryptography import _native
from ethlib.errors import SszError


def hash_tree_root(ssz_type: str | dict[str, Any], value: dict[str, Any]) -> bytes:
    """The 40-byte EIP-8526 SHAKE256/320 hash tree root of a value of a type."""
    return _native.ssz_eip8526_hash_tree_root(ssz_type, value)


def hash_tree_root_tagged(
    ssz_type: str | dict[str, Any],
    value: dict[str, Any],
    hash_kind: str | None = None,
) -> bytes:
    """Checked hash tree root over a hash-tagged SSZ type (including ordinary Union)."""
    return _native.ssz_eip8526_hash_tree_root_tagged(ssz_type, value, hash_kind)


def merkleize_chunks(chunks: Sequence[bytes], limit: int | None = None) -> bytes:
    """The 40-byte SHAKE256/320 root of 40-byte chunks, padded to a power of two."""
    return _native.ssz_eip8526_merkleize_chunks(list(chunks), limit)


def get_generalized_index(ssz_type: str | dict[str, Any], *path: int | str) -> int:
    """The generalized index a path selects under EIP-8526 40-byte chunking."""
    return _native.ssz_eip8526_generalized_index(ssz_type, list(path))


def compute_merkle_proof(
    ssz_type: str | dict[str, Any], value: dict[str, Any], index: int
) -> list[bytes]:
    """The 40-byte siblings on the path from a generalized index of a value up to its root."""
    return _native.ssz_eip8526_merkle_proof(ssz_type, value, index)


def verify_merkle_proof(leaf: bytes, branch: Sequence[bytes], index: int, root: bytes) -> bool:
    """Whether a 40-byte leaf and its 40-byte branch rebuild the root at a generalized index."""
    return _native.ssz_eip8526_verify_merkle_proof(leaf, list(branch), index, root)


def verify_path(
    ssz_type: str | dict[str, Any],
    path: Sequence[int | str],
    leaf: bytes,
    branch: Sequence[bytes],
    root: bytes,
) -> bool:
    """Verify a typed 40-byte path proof, authenticating all traversed union selectors."""
    return _native.ssz_eip8526_verify_path(ssz_type, list(path), leaf, list(branch), root)


def compute_merkle_multiproof(
    ssz_type: str | dict[str, Any], value: dict[str, Any], indices: Sequence[int]
) -> list[bytes]:
    """The 40-byte nodes that prove several generalized indices of a value."""
    return _native.ssz_eip8526_merkle_multiproof(ssz_type, value, list(indices))


def verify_merkle_multiproof(
    leaves: Sequence[bytes], proof: Sequence[bytes], indices: Sequence[int], root: bytes
) -> bool:
    """Whether 40-byte leaves and 40-byte helpers rebuild the root at the given indices."""
    return _native.ssz_eip8526_verify_merkle_multiproof(
        list(leaves), list(proof), list(indices), root
    )


__all__ = [
    "SszError",
    "compute_merkle_multiproof",
    "compute_merkle_proof",
    "get_generalized_index",
    "hash_tree_root",
    "hash_tree_root_tagged",
    "merkleize_chunks",
    "verify_merkle_multiproof",
    "verify_merkle_proof",
    "verify_path",
]
