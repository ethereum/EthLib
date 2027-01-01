"""The fork identifier of EIP-2124 and EIP-6122."""

from collections.abc import Sequence
from typing import Final

# Every domain links into one extension module.
# That module lives in the `cryptography` package.
from ethlib.cryptography import _native
from ethlib.errors import ForkIdError

# A fork activates at a block number or at a timestamp.
BLOCK: Final = 0
TIME: Final = 1


def fork_schedule(
    genesis_hash: bytes,
    genesis_time: int,
    forks: Sequence[tuple[str, int, int]],
    merge_fork_block: int | None = None,
) -> bytes:
    """The RLP fork schedule of a chain, from its forks as (name, BLOCK or TIME, value)."""
    return _native.fork_id_schedule(genesis_hash, genesis_time, merge_fork_block, list(forks))


def fork_id(fork_schedule: bytes, number: int, timestamp: int) -> tuple[bytes, int]:
    """The fork hash and the next fork of a node at a head."""
    return _native.fork_id(fork_schedule, number, timestamp)


def mainnet_fork_id(number: int, timestamp: int) -> tuple[bytes, int]:
    """The fork hash and the next fork of a mainnet node at a head."""
    return _native.mainnet_fork_id(number, timestamp)


def sepolia_fork_id(number: int, timestamp: int) -> tuple[bytes, int]:
    """The fork hash and the next fork of a Sepolia node at a head."""
    return _native.sepolia_fork_id(number, timestamp)


def hoodi_fork_id(number: int, timestamp: int) -> tuple[bytes, int]:
    """The fork hash and the next fork of a Hoodi node at a head."""
    return _native.hoodi_fork_id(number, timestamp)


def encode(fork_hash: bytes, fork_next: int) -> bytes:
    """The RLP fork identifier [FORK_HASH, FORK_NEXT]."""
    return _native.fork_id_encode(fork_hash, fork_next)


def validate(fork_schedule: bytes, number: int, timestamp: int, remote: bytes) -> None:
    """Accept the RLP fork identifier `remote` at a head, or raise ForkIdError."""
    _native.fork_id_validate(fork_schedule, number, timestamp, remote)


__all__ = [
    "BLOCK",
    "TIME",
    "ForkIdError",
    "encode",
    "fork_id",
    "fork_schedule",
    "hoodi_fork_id",
    "mainnet_fork_id",
    "sepolia_fork_id",
    "validate",
]
