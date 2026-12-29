"""The messages of the snap capability of devp2p, snap/1 and snap/2."""

from collections.abc import Sequence
from typing import Final

# Every domain links into one extension module.
# That module lives in the `cryptography` package.
from ethlib.cryptography import _native
from ethlib.errors import SnapError

# The message IDs within the capability.
GET_ACCOUNT_RANGE: Final = 0x00
ACCOUNT_RANGE: Final = 0x01
GET_STORAGE_RANGES: Final = 0x02
STORAGE_RANGES: Final = 0x03
GET_BYTE_CODES: Final = 0x04
BYTE_CODES: Final = 0x05
GET_TRIE_NODES: Final = 0x06
TRIE_NODES: Final = 0x07
GET_BLOCK_ACCESS_LISTS: Final = 0x08
BLOCK_ACCESS_LISTS: Final = 0x09


def decode_message(version: int, message_id: int, data: bytes) -> bytes:
    """The canonical RLP data of message `message_id` with the data `data`, on snap/`version`."""
    return _native.snap_message_decode(version, message_id, data)


def codes_answer(version: int, request: bytes, response: bytes) -> bool:
    """Whether the ByteCodes data `response` answers the GetByteCodes data `request`."""
    return _native.snap_codes_answer(version, request, response)


def access_lists_answer(request: bytes, response: bytes, expected: Sequence[bytes]) -> bool:
    """Check the request ID and entries against the access list hashes that the caller supplies."""
    return _native.snap_access_lists_answer(request, response, expected)


def check_access_lists_response(request: bytes, response: bytes, headers: Sequence[bytes]) -> bool:
    """Check a BlockAccessLists reply against its request and authenticated Amsterdam headers."""
    # Give one RLP header per requested hash in request order, even for a reply cut short.
    return _native.snap_check_access_lists_response(request, response, list(headers))


def catch_up(state: bytes, response: bytes, expected: Sequence[bytes]) -> tuple[bytes, bytes, int]:
    """Apply the lists of a BlockAccessLists `response` to a state, up to the first absent one."""
    # The state is the one before the first requested block, with no empty account.
    # Any other state passes every check, and can give a wrong root with no error.
    # On a part of the state, the root is that of the part, so it can differ from the header's.
    # The result is the state root, the state after these lists, and their number.
    # Ask again from the block after the last list applied.
    # The caller checks the headers that hold the `expected` hashes, and the request ID.
    # A wrong list, or an entry before the gap that is no list, raises SnapError: nothing applies.
    return _native.snap_catch_up(state, response, list(expected))


def catch_up_response(
    state: bytes, request: bytes, response: bytes, headers: Sequence[bytes]
) -> tuple[bytes, bytes, int]:
    """Check a snap/2 reply and apply the lists before the first absent one."""
    # Give the state before the first block and one authenticated Amsterdam header per request hash.
    # The result is the root of the updated state, its accounts and the number of lists applied.
    # A partial state gives its own root, which can differ from the root in the block header.
    return _native.snap_catch_up_response(state, request, response, list(headers))


def entries_to_fetch(
    old: Sequence[bytes], new: Sequence[bytes]
) -> tuple[list[bytes], list[tuple[bytes, bytes]]]:
    """Give the accounts and the slots to fetch after a reorganization past the pivot block."""
    # The access lists of each fork start after the common ancestor, and end at that fork's pivot.
    # The caller checks each list against its header, and fetches before the lists of `new` apply.
    # An account is here for its nonce, balance and code, and a slot has its address and its key.
    # Both forks can write such an account, if only the old one writes one of these fields.
    # Delete each slot first, since one that is absent at the new pivot comes in no answer.
    # To check a slot, ask for its account at the new pivot too, for the storage root.
    # An account that does not exist there goes with its storage: drop its slots from the request.
    # An account holds the hash of its code, so a code that is not held needs its own request.
    return _native.snap_entries_to_fetch(list(old), list(new))


def trie_nodes_answer(request: bytes, response: bytes) -> bool:
    """Whether the snap/1 TrieNodes data `response` answers the GetTrieNodes data `request`."""
    return _native.snap_trie_nodes_answer(request, response)


def full_account(slim: bytes) -> bytes:
    """The full RLP form of an account in slim form."""
    return _native.snap_full_account(slim)


def verify_account_range(
    root: bytes, start: bytes, accounts: Sequence[tuple[bytes, bytes]], proof: Sequence[bytes]
) -> bool | None:
    """Check an AccountRange answer from `start` in the state trie of `root`."""
    # Each account is the hash of its address and the RLP encoding of its slim form.
    # The slim form is an RLP list, so a byte string that holds it is refused.
    # None is the empty reply of a peer without the state, so test the result with `is None`.
    # Otherwise the result says whether the trie holds an account after the last one.
    # An answer that does not verify raises SnapError with the code of its fault.
    return _native.snap_verify_account_range(root, start, list(accounts), list(proof))


def verify_storage_ranges(
    roots: Sequence[bytes],
    start: bytes,
    slots: Sequence[Sequence[tuple[bytes, bytes]]],
    proof: Sequence[bytes],
) -> bool | None:
    """Check a StorageRanges answer against the storage roots of the requested accounts."""
    # Each range holds the hash of each slot and its value in the storage trie.
    # The start has 32 bytes, or none for the zero hash.
    # Any other start applies only when one account is requested.
    # With several, each range starts at the zero hash.
    # None is the empty reply of a peer without the state of the root or of a requested account.
    # Otherwise the result says whether the last account holds a slot after its range.
    # An answer that does not verify raises SnapError with the code of its fault.
    return _native.snap_verify_storage_ranges(
        list(roots), start, [list(range_) for range_ in slots], list(proof)
    )


__all__ = [
    "ACCOUNT_RANGE",
    "BLOCK_ACCESS_LISTS",
    "BYTE_CODES",
    "GET_ACCOUNT_RANGE",
    "GET_BLOCK_ACCESS_LISTS",
    "GET_BYTE_CODES",
    "GET_STORAGE_RANGES",
    "GET_TRIE_NODES",
    "STORAGE_RANGES",
    "TRIE_NODES",
    "SnapError",
    "access_lists_answer",
    "catch_up",
    "catch_up_response",
    "check_access_lists_response",
    "codes_answer",
    "decode_message",
    "entries_to_fetch",
    "full_account",
    "trie_nodes_answer",
    "verify_account_range",
    "verify_storage_ranges",
]
