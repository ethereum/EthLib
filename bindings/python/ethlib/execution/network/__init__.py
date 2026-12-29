"""The messages of the eth capability of devp2p."""

from collections.abc import Sequence
from typing import Final

# Every domain links into one extension module.
# That module lives in the `cryptography` package.
from ethlib.cryptography import _native
from ethlib.errors import EthWireError

# The message IDs within the capability.
STATUS: Final = 0x00
NEW_BLOCK_HASHES: Final = 0x01
GET_BLOCK_HEADERS: Final = 0x03
BLOCK_HEADERS: Final = 0x04
GET_BLOCK_BODIES: Final = 0x05
BLOCK_BODIES: Final = 0x06
NEW_BLOCK: Final = 0x07
TRANSACTIONS: Final = 0x02
NEW_POOLED_TRANSACTION_HASHES: Final = 0x08
GET_POOLED_TRANSACTIONS: Final = 0x09
POOLED_TRANSACTIONS: Final = 0x0A
GET_RECEIPTS: Final = 0x0F
RECEIPTS: Final = 0x10
GET_BLOCK_ACCESS_LISTS: Final = 0x12
BLOCK_ACCESS_LISTS: Final = 0x13
GET_CELLS: Final = 0x14
CELLS: Final = 0x15
BLOCK_RANGE_UPDATE: Final = 0x11


def decode_message(version: int, message_id: int, data: bytes) -> bytes:
    """The canonical RLP data of the message `message_id` with the data `data`, on eth/`version`."""
    return _native.eth_message_decode(version, message_id, data)


def check_status(
    version: int, fork_schedule: bytes, number: int, timestamp: int, data: bytes
) -> None:
    """Accept the Status `data` of a peer on eth/`version` at a head, or raise EthWireError."""
    _native.eth_check_status(version, fork_schedule, number, timestamp, data)


def session(
    version: int,
    fork_schedule: bytes,
    number: int,
    timestamp: int,
    events: Sequence[tuple[bool, int, bytes]],
) -> list[tuple[str, int]]:
    """The verdict and the pending request count after each eth message sent or received."""
    return _native.eth_session(version, fork_schedule, number, timestamp, list(events))


def check_headers(version: int, request: bytes, response: bytes) -> None:
    """Accept the BlockHeaders data `response` as an answer to the GetBlockHeaders `request`."""
    _native.eth_check_headers(version, request, response)


def check_body(fork: str, header: bytes, body: bytes) -> None:
    """Accept the BlockBodies `body` for the header `header` at `fork`, or raise EthWireError."""
    _native.eth_check_body(fork, header, body)


def check_pooled(version: int, request: bytes, response: bytes) -> None:
    """Accept the PooledTransactions data `response` as an answer to the GetPooledTransactions."""
    _native.eth_check_pooled(version, request, response)


def check_cells(version: int, request: bytes, response: bytes, blob_counts: Sequence[int]) -> None:
    """Accept the Cells data `response` as an answer to the GetCells `request`, or raise."""
    # The counts follow the hashes in the response, which can omit requested transactions.
    # EthLib also asks the hashes in the order of the request, which eth.md does not fix.
    # This checks the shape of the answer. Use verify_cells to check the proofs.
    _native.eth_check_cells(version, request, response, list(blob_counts))


def verify_cells(
    mask: bytes,
    groups: Sequence[Sequence[bytes]],
    transactions: Sequence[tuple[Sequence[bytes], Sequence[bytes]]],
) -> bool:
    """Whether every group of cells of a Cells response opens the commitments of its transaction."""
    # The mask is the bitmap of the response, and the transactions follow the order of the response.
    # Each transaction gives its commitments and its cell proofs, 128 for each commitment.
    # A cell that does not open returns False; any other fault raises EthWireError.
    # Code 409 is a commitment or proof that is no point, or a cell value of p or more.
    # The peer sends the cells and the proofs, so code 409 may be its fault.
    return _native.eth_verify_cells(
        mask,
        [list(group) for group in groups],
        [(list(commitments), list(proofs)) for commitments, proofs in transactions],
    )


def verify_pooled_cells(version: int, pooled: bytes, request: bytes, response: bytes) -> bool:
    """Whether a Cells reply answers its GetCells request and opens with pooled transactions."""
    # `pooled` is the data of a PooledTransactions message, from any peer, at `version`.
    # A cell that does not open returns False; any other fault raises EthWireError.
    # Code 0 is a setup that does not load, and code 409 a rejected KZG input.
    # Code 410 means a pooled transaction is missing and 411 means its elided wrapper is invalid.
    return _native.eth_verify_pooled_cells(version, pooled, request, response)


def wire_hash(tx: bytes) -> bytes:
    """The hash of the RLP item `tx` of a transaction, as it crosses the wire."""
    return _native.eth_wire_hash(tx)


def receipts_match(version: int, fork: str, receipts_root: bytes, receipts: bytes) -> bool:
    """Whether the RLP list `receipts` of a block, as eth/`version` sends them, has this root."""
    return _native.eth_receipts_match(version, fork, receipts_root, receipts)


def access_lists_answer(
    version: int, request: bytes, response: bytes, expected: Sequence[bytes]
) -> bool:
    """Check the request ID and entries against the access list hashes that the caller supplies."""
    return _native.eth_access_lists_answer(version, request, response, expected)


def check_access_lists_response(
    version: int, request: bytes, response: bytes, headers: Sequence[bytes]
) -> bool:
    """Check a BlockAccessLists reply against its request and authenticated Glamsterdam headers."""
    # Give one RLP header per requested hash in request order, even for a reply cut short.
    return _native.eth_check_access_lists_response(version, request, response, list(headers))


def check_partial_receipts(gas_limits: bytes, block_gas_limit: int, receipts: bytes) -> None:
    """Accept the receipts delivered so far of a block, by the checks of EIP-7975."""
    _native.eth_check_partial_receipts(gas_limits, block_gas_limit, receipts)


__all__ = [
    "BLOCK_ACCESS_LISTS",
    "CELLS",
    "GET_BLOCK_ACCESS_LISTS",
    "GET_CELLS",
    "access_lists_answer",
    "BLOCK_BODIES",
    "BLOCK_HEADERS",
    "BLOCK_RANGE_UPDATE",
    "GET_BLOCK_BODIES",
    "GET_BLOCK_HEADERS",
    "GET_POOLED_TRANSACTIONS",
    "GET_RECEIPTS",
    "NEW_BLOCK",
    "NEW_BLOCK_HASHES",
    "NEW_POOLED_TRANSACTION_HASHES",
    "POOLED_TRANSACTIONS",
    "RECEIPTS",
    "STATUS",
    "TRANSACTIONS",
    "EthWireError",
    "check_access_lists_response",
    "check_body",
    "check_cells",
    "check_headers",
    "check_partial_receipts",
    "check_pooled",
    "check_status",
    "decode_message",
    "receipts_match",
    "session",
    "snap",
    "verify_cells",
    "verify_pooled_cells",
    "wire_hash",
]
