"""The frames, the verifiers and the signature hash of EIP-8141 frame transactions."""

import hashlib
from collections.abc import Sequence
from enum import IntEnum
from typing import Final

from ethlib.serialization import rlp
from ethlib.serialization.rlp import Item
from rlp_items import as_bytes, as_int, as_list

# EIP-8141, Constants: the transaction type, and two protocol verifiers.
FRAME_TX_TYPE: Final = 0x06
SECP256K1_VERIFIER: Final = (0x81A1).to_bytes(20, "big")
LEANSPHINCS_VERIFIER: Final = (0x81A3).to_bytes(20, "big")

# EIP-8141, Scope Operand: the approval scopes, which a frame's flags allow.
APPROVE_PAYMENT: Final = 1
APPROVE_EXECUTION: Final = 2
APPROVE_EXECUTION_AND_PAYMENT: Final = 3

# EIP-8141, Flags: the atomic batch flag and the signing-only elision flag.
ATOMIC_BATCH_FLAG: Final = 4
ELIDED_FLAG: Final = 0x40


class Mode(IntEnum):
    """EIP-8141, Mode: the mode of a frame."""

    DEFAULT = 0
    VERIFY = 1
    SENDER = 2
    PROOF = 3


def claim(key: bytes, message: bytes = bytes(32)) -> bytes:
    """EIP-8141, Proof Frames: `k || m || key || msg`; a zero message stands for the hash."""
    return bytes([len(key), len(message)]) + key + message


def claim_length(data: bytes) -> int:
    """EIP-8141, Proof Frames: `claim_length`, for data whose claim the static rules accept."""
    return 2 + data[0] + data[1]


def int_bytes(value: int) -> bytes:
    """The minimal big-endian bytes of an integer, as RLP takes it."""
    return value.to_bytes((value.bit_length() + 7) // 8, "big")


def frame(
    mode: Mode,
    *,
    execution: int,
    state: int = 0,
    target: bytes = b"",
    flags: int = 0,
    data: bytes = b"",
) -> list[Item]:
    """EIP-8141, Payload Encoding: a frame of no value, whose limits are its execution and state."""
    return [
        int_bytes(mode),
        int_bytes(flags),
        target,
        [int_bytes(execution), int_bytes(state)],
        b"",
        data,
    ]


def signing_preimage(fields: Sequence[Item]) -> bytes:
    """EIP-8141, Signature Hash: elide each complete proof once, keeping the claim intact."""
    frames: list[Item] = []
    for item in as_list(fields[4]):
        entry = list(as_list(item))
        flags = as_int(entry[1])
        if as_int(entry[0]) == Mode.PROOF and not flags & ELIDED_FLAG:
            data = as_bytes(entry[5])
            end = claim_length(data)
            entry[1] = int_bytes(flags | ELIDED_FLAG)
            entry[5] = data[:end] + (len(data) - end).to_bytes(4, "big")
        frames.append(entry)
    return bytes([FRAME_TX_TYPE]) + rlp.encode([*fields[:4], frames, *fields[5:]])


def signature_hash_40(fields: Sequence[Item]) -> bytes:
    """EIP-8141, Signature Hash: FIPS 202 SHAKE256 with 40 bytes of output."""
    return hashlib.shake_256(signing_preimage(fields)).digest(40)


def signature_hash(fields: Sequence[Item]) -> bytes:
    """EIP-8141, Signature Hash: the canonical hash, the first 32 bytes of the 40-byte one."""
    return signature_hash_40(fields)[:32]
