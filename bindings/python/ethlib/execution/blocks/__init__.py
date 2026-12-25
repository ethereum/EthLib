"""Block headers, blocks and receipts of the execution layer, at each fork."""

from collections.abc import Mapping, Sequence
from typing import Any, Final, TypeAlias

# Every domain links into one extension module.
# That module lives in the `cryptography` package.
from ethlib.cryptography import _native
from ethlib.errors import BlockError


def header_hash(fork: str, header: bytes) -> bytes:
    """The Keccak-256 hash of a header, which must hold exactly the fields of the fork."""
    return _native.block_header_hash(fork, header)


def reencode(fork: str, block: bytes) -> bytes:
    """The RLP bytes of a block, decoded at the fork and encoded again."""
    return _native.block_reencode(fork, block)


def transactions_root(fork: str, block: bytes) -> bytes:
    """The transactions root of the transactions of a block, decoded at the fork."""
    return _native.block_transactions_root(fork, block)


def withdrawals_root(fork: str, block: bytes) -> bytes:
    """The withdrawals root of the withdrawals of a block, decoded at a fork from Shapella."""
    return _native.block_withdrawals_root(fork, block)


def deposit_requests(deposit_contract: bytes, logs: bytes) -> bytes:
    """The data of the deposit requests of logs, from the deposit contract at this address."""
    return _native.block_deposit_requests(deposit_contract, logs)


def requests_hash(requests: bytes) -> bytes:
    """The requests hash of request lists, given as an RLP list of byte strings."""
    return _native.block_requests_hash(requests)


def block_access_list_hash(block_access_list: bytes) -> bytes:
    """The hash of a block access list in RLP form, from Glamsterdam on."""
    return _native.block_access_list_hash(block_access_list)


def check_block_access_list(fork: str, block_access_list: bytes, gas_limit: int) -> None:
    """Check the order, uniqueness and item limit of the list at the fork, or raise BlockError."""
    _native.block_access_list_check(fork, block_access_list, gas_limit)


def receipt_reencode(fork: str, receipt: bytes) -> bytes:
    """The bytes of a receipt, decoded at the fork and encoded again."""
    return _native.receipt_reencode(fork, receipt)


def make_receipts(fork: str, results: bytes) -> tuple[bytes, list[bytes]]:
    """The receipts root and the receipts of a block, from the RLP list of its results."""
    return _native.block_make_receipts(fork, results)


def receipt_logs_bloom(fork: str, receipt: bytes) -> bytes:
    """The 256-byte logs Bloom filter of the logs of a receipt, decoded at the fork."""
    return _native.receipt_logs_bloom(fork, receipt)


def validate_size(fork: str, block: bytes) -> None:
    """Check the RLP size of a block, from Fusaka, and raise BlockError if it is too large."""
    _native.block_validate_size(fork, block)


# A blob schedule that a chain sets itself: activation time, target, maximum, update fraction.
BlobSchedule: TypeAlias = tuple[int, int, int, int]


def validate_header(
    parent_fork: str,
    fork: str,
    parent: bytes,
    header: bytes,
    blob_schedules: Sequence[BlobSchedule] = (),
) -> None:
    """Check a header against its parent at any fork, and raise BlockError if it fails."""
    _native.block_validate_header(parent_fork, fork, parent, header, list(blob_schedules))


def check_header(
    parent_fork: str,
    fork: str,
    parent: bytes,
    header: bytes,
    blob_schedules: Sequence[BlobSchedule] = (),
) -> None:
    """Check a header against its parent, every check but the proof of work."""
    _native.block_check_header(parent_fork, fork, parent, header, list(blob_schedules))


def dao_extra_data_valid(dao_block: int, fork: str, header: bytes) -> bool:
    """Whether a header has the DAO Fork extra data, on a chain that starts it at `dao_block`."""
    return _native.block_dao_extra_data_valid(dao_block, fork, header)


# A recent block of a chain: its fork, its header and the headers of its ommers.
RecentBlock: TypeAlias = tuple[str, bytes, Sequence[bytes]]


def state_transition(
    config: dict[str, Any],
    state: bytes,
    recent: Sequence[RecentBlock],
    fork: str,
    block: bytes,
    check_seal: bool = True,
) -> tuple[bytes, bytes]:
    """Run a block on a chain, and return the state root and the state after it."""
    # The state after the block is the RLP list of its accounts, the form that `state` takes.
    items = [(name, header, list(ommers)) for name, header, ommers in recent]
    return _native.state_transition(config, state, items, fork, block, check_seal)


def apply_block_access_list(state: bytes, block_access_list: bytes) -> tuple[bytes, bytes]:
    """Apply a block access list to a state, and return the state root and the state after it."""
    # The list is not checked: `block_access_list_hash` gives the hash to compare with the header.
    # An empty account in the state, or the list of another block, gives a wrong root and no error.
    return _native.apply_block_access_list(state, block_access_list)


# The base fee of the first block of London, by EIP-1559.
INITIAL_BASE_FEE: Final = 1_000_000_000


def genesis_block(
    fork: str,
    state: bytes,
    *,
    coinbase: bytes,
    difficulty: int,
    gas_limit: int,
    timestamp: int,
    extra_data: bytes,
    mix_hash: bytes,
    nonce: bytes,
    base_fee: int = INITIAL_BASE_FEE,
    excess_blob_gas: int = 0,
    slot_number: int = 0,
) -> bytes:
    """The genesis block at a fork of a chain with the header fields it chooses and its state."""
    params = (
        coinbase,
        difficulty,
        gas_limit,
        timestamp,
        extra_data,
        mix_hash,
        nonce,
        base_fee,
        excess_blob_gas,
        slot_number,
    )
    return _native.genesis_block(fork, params, state)


def genesis_block_of_file(fork: str, file: Mapping[str, Any]) -> bytes:
    """The genesis block at a fork of a chain, read from its genesis file."""
    return _native.genesis_block_of_file(fork, dict(file))


def pq_registration_predeploys() -> bytes:
    """The accounts of the contracts of EIP-8483, as RLP state entries."""
    return _native.pq_registration_predeploys()


def xmss_registration_message(chain_id: int, bls_pubkey: bytes, xmss_pubkey: bytes) -> bytes:
    """The 40 bytes a leanXMSS key signs to register with a BLS key on a chain, by EIP-8483."""
    return _native.xmss_registration_message(chain_id, bls_pubkey, xmss_pubkey)


__all__ = [
    "header_hash",
    "reencode",
    "transactions_root",
    "withdrawals_root",
    "deposit_requests",
    "requests_hash",
    "block_access_list_hash",
    "check_block_access_list",
    "make_receipts",
    "receipt_reencode",
    "receipt_logs_bloom",
    "validate_size",
    "validate_header",
    "check_header",
    "dao_extra_data_valid",
    "state_transition",
    "apply_block_access_list",
    "genesis_block",
    "genesis_block_of_file",
    "pq_registration_predeploys",
    "xmss_registration_message",
    "INITIAL_BASE_FEE",
    "BlobSchedule",
    "RecentBlock",
    "BlockError",
]
