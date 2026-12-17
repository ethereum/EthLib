"""Ethereum Node Records, from EIP-778, with the "v4" identity scheme."""

from typing import Final, NamedTuple

from ethlib import consensus

# Every domain links into one extension module.
# That module lives in the `cryptography` package.
from ethlib.cryptography import _native
from ethlib.errors import EnrError

# A record is its RLP bytes, at most this many bytes long.
# Its text form is "enr:", then the unpadded URL-safe base64 of those bytes.
#
# Each function decodes the record first.
# A rejected record or a malformed text raises `EnrError`.
# It is a `ValueError` with the code of the Lean error.
MAX_RECORD_SIZE: Final = _native.ENR_MAX_RECORD_SIZE


def from_text(text: str) -> bytes:
    """The RLP bytes of a record in text form."""
    return _native.enr_from_text(text)


def seq(record: bytes) -> int:
    """The sequence number of a record."""
    return _native.enr_seq(record)


def verify_v4(record: bytes) -> bool:
    """
    Whether the record names the "v4" scheme and its signature verifies under its public key.

    A high s is accepted, since EIP-778 adds no low-s rule.
    """
    return _native.enr_verify_v4(record)


def node_id(record: bytes) -> bytes:
    """
    The 32-byte node ID of a "v4" record: the Keccak-256 hash of the x and y of its key.

    It does not check the signature.
    """
    return _native.enr_node_id(record)


def sign_v4(secret_key: bytes, record: bytes) -> bytes:
    """The record, signed again by the "v4" scheme with a 32-byte private key."""
    return _native.enr_sign_v4(secret_key, record)


def make_record_v4(secret_key: bytes, seq: int, pairs: bytes) -> bytes:
    """A new "v4" record of a private key, a sequence number and the RLP list of other pairs."""
    return _native.enr_make_record_v4(secret_key, seq, pairs)


class EnrForkId(NamedTuple):
    """The eth2 entry: the fork digest now, and the version and epoch of the next fork."""

    fork_digest: bytes
    next_fork_version: bytes
    next_fork_epoch: int


class ConsensusEntries(NamedTuple):
    """
    The consensus entries of a record, as a node at one fork reads them.

    attnets and syncnets are the SSZ bytes of their bitvectors, or None when absent.

    A node before Altair does not read syncnets, and a node before Fulu does not read cgc or nfd.
    """

    eth2: EnrForkId
    attnets: bytes | None
    syncnets: bytes | None
    cgc: int | None
    nfd: bytes | None


def consensus_entries(fork: str, record: bytes, config: str = "mainnet") -> ConsensusEntries:
    """The consensus entries of a record at a fork, with the subnet count of a configuration."""
    count = consensus.config(config)["ATTESTATION_SUBNET_COUNT"]
    eth2, attnets, syncnets, cgc, nfd = _native.enr_consensus_entries(fork, count, record)
    return ConsensusEntries(EnrForkId(*eth2), attnets, syncnets, cgc, nfd)


def eth_fork_id(record: bytes) -> tuple[bytes, int] | None:
    """The fork hash and next fork of the "eth" entry of a record, or None without the entry."""
    return _native.enr_eth_fork_id(record)


class Endpoint(NamedTuple):
    """An address and the ports that a node listens on there, each port None when absent."""

    ip: bytes
    tcp: int | None
    udp: int | None
    quic: int | None


def endpoints(record: bytes) -> tuple[Endpoint | None, Endpoint | None]:
    """
    The IPv4 and IPv6 endpoints of a record, each None when its address is absent.

    The IPv6 endpoint takes the tcp and udp ports when tcp6 and udp6 are absent.

    It does not check the signature.
    """
    ipv4, ipv6 = _native.enr_endpoints(record)
    return (
        None if ipv4 is None else Endpoint(*ipv4),
        None if ipv6 is None else Endpoint(*ipv6),
    )


class RecordMultiaddrs(NamedTuple):
    """The binary multiaddrs of a record, each ended with the peer ID of its secp256k1 key."""

    # The addresses that libp2p serves: each QUIC address, then each TCP address.
    # The consensus p2p interface says to prefer QUIC, so it comes first.
    libp2p: list[bytes]
    # The addresses where discv5 listens: the UDP port of each address.
    discovery: list[bytes]


def multiaddrs(record: bytes) -> RecordMultiaddrs:
    """The libp2p and discovery multiaddrs of a record, without checking its signature."""
    # A caller verifies the record first, since only an authenticated record vouches for them.
    return RecordMultiaddrs(*_native.enr_multiaddrs(record))


__all__ = [
    "MAX_RECORD_SIZE",
    "from_text",
    "seq",
    "verify_v4",
    "node_id",
    "sign_v4",
    "make_record_v4",
    "EnrForkId",
    "ConsensusEntries",
    "consensus_entries",
    "eth_fork_id",
    "Endpoint",
    "endpoints",
    "RecordMultiaddrs",
    "multiaddrs",
    "EnrError",
]
