"""HASCLAIM reads a claim from memory, at Hegotá, against EIP-8141."""

# The expected values come from the text of EIP-8141, sections TXPARAM and HASCLAIM Instruction.
# Repository: ethereum/EIPs
# Commit: e20631d9bdb1971a07c4670519237f5477c8d6cf

from typing import Final

import pytest

from ethlib.serialization import rlp
from frame_transactions import (
    LEANSPHINCS_VERIFIER,
    SECP256K1_VERIFIER,
    Mode,
    claim,
    frame,
    signature_hash,
)
from rlp_items import as_list

from .hegota import SENDER, Account, frame_receipts, frame_tx, run, state, word

# The contract that the sender's last frame calls, at an address that no EIP reserves.
TESTER: Final = b"\x44" * 20

# The execution limit of that frame.
LIMIT: Final = 200_000

# The claim of the sender's own proof frame: its key, and a zero 32-byte message.
SENDER_CLAIM: Final = claim(word(SENDER))

# The verifier of that claim, as a whole stack word.
SECP256K1: Final = int.from_bytes(SECP256K1_VERIFIER, "big")

HASCLAIM: Final = 0xB4
TXPARAM: Final = 0xB0


def _push32(value: int) -> bytes:
    """PUSH32 of a word."""
    return bytes([0x7F]) + value.to_bytes(32, "big")


def _code(memory: bytes, offset: int, length: int, *, verifier: int, check: bool) -> bytes:
    """Store `memory` at 0, then run HASCLAIM(verifier, offset, length).

    With `check`, the frame reverts on a result of 0; without it, the result is popped.
    """
    code = b""
    # MSTORE each 32-byte word of the memory, padded with zeros.
    padded = memory + bytes(-len(memory) % 32)
    for start in range(0, len(padded), 32):
        code += (
            _push32(int.from_bytes(padded[start : start + 32], "big")) + _push32(start) + b"\x52"
        )
    # The operands go on the stack in reverse, so the verifier is on top.
    code += _push32(length) + _push32(offset) + _push32(verifier) + bytes([HASCLAIM])
    if not check:
        # POP, STOP.
        return code + bytes([0x50, 0x00])
    # JUMPI to the STOP after the REVERT(0, 0).
    target = len(code) + 7
    return code + bytes([0x61]) + target.to_bytes(2, "big") + bytes.fromhex("575f5ffd5b00")


def _run(code: bytes) -> tuple[int, int]:
    """The status and the execution gas of the sender's frame that calls the tester."""
    entry = frame(Mode.SENDER, execution=LIMIT, target=TESTER)
    result = run(frame_tx([entry]), state(Account(TESTER, code)))
    receipt = frame_receipts(result)[-1]
    return receipt.status, receipt.execution


def _found(memory: bytes, offset: int, length: int, verifier: int = SECP256K1) -> bool:
    """Whether HASCLAIM pushes 1 on that memory and those operands."""
    status, _ = _run(_code(memory, offset, length, verifier=verifier, check=True))
    return status == 1


@pytest.mark.parametrize(
    "memory, offset",
    [(SENDER_CLAIM, 0), (b"\x00" + SENDER_CLAIM, 1)],
    ids=["offset-0", "offset-1"],
)
def test_finds_the_claim_of_a_proof_frame(memory: bytes, offset: int) -> None:
    assert _found(memory, offset, 66)


def test_resolves_both_sides_against_the_signature_hash() -> None:
    # The frame's zero message and the slice's own 32-byte hash both resolve to that hash.
    entry = frame(Mode.SENDER, execution=LIMIT, target=TESTER)
    tx = frame_tx([entry])
    sig_hash = signature_hash(as_list(rlp.decode(tx[1:])))
    resolved = bytes([32, 32]) + word(SENDER) + sig_hash
    code = _code(resolved, 0, 66, verifier=SECP256K1, check=True)
    result = run(tx, state(Account(TESTER, code)))
    assert frame_receipts(result)[-1].status == 1


@pytest.mark.parametrize(
    "memory, offset, length, verifier",
    [
        # A zero message of 40 bytes is another claim, which no proof frame has.
        (claim(word(SENDER), bytes(40)), 0, 74, SECP256K1),
        # The length covers one byte past the claim.
        (SENDER_CLAIM, 0, 67, SECP256K1),
        # The slice starts one byte before the claim, so its key length byte is 0.
        (b"\x00" + SENDER_CLAIM, 0, 66, SECP256K1),
        # Another protocol verifier.
        (SENDER_CLAIM, 0, 66, int.from_bytes(LEANSPHINCS_VERIFIER, "big")),
        # The verifier is a whole word, so a bit above the address matches no claim.
        (SENDER_CLAIM, 0, 66, (1 << 255) | SECP256K1),
        # A length outside 66 to 130 pushes 0 whatever memory holds.
        (SENDER_CLAIM, 0, 65, SECP256K1),
    ],
    ids=["zero-40", "length-past-claim", "early-slice", "verifier", "upper-bits", "length-65"],
)
def test_pushes_zero(memory: bytes, offset: int, length: int, verifier: int) -> None:
    assert not _found(memory, offset, length, verifier)


def _gas(offset: int, length: int) -> int:
    """The execution gas of the frame, with three words of memory before HASCLAIM."""
    status, gas = _run(_code(SENDER_CLAIM, offset, length, verifier=SECP256K1, check=False))
    assert status == 1
    return gas


# EIP-8141, HASCLAIM: 3 gas outside 66 to 130 bytes, without a read of memory.
# Otherwise `3 + 3 * ceil(length / 32)` and the growth of memory, even on a miss.
# The cost of memory is `3 * words + words**2 // 512`, from three words before.
@pytest.mark.parametrize(
    "offset, length, cost",
    [
        (0, 131, 3),
        # Neither operand is read at a length outside the range, however large.
        (2**255, 65, 3),
        (2**256 - 1, 2**256 - 1, 3),
        (0, 66, 3 + 3 * 3),
        # 130 bytes take five words: two more than memory holds.
        (0, 130, 3 + 3 * 5 + (3 * 5 + 25 // 512) - (3 * 3 + 9 // 512)),
        # Memory grows to 1090 bytes, 35 words, for a slice of zeros that no frame proves.
        (1024, 66, 3 + 3 * 3 + (3 * 35 + 35**2 // 512) - (3 * 3 + 9 // 512)),
    ],
    ids=["length-131", "far-offset", "largest-operands", "length-66", "length-130", "memory-grows"],
)
def test_gas(offset: int, length: int, cost: int) -> None:
    # The code is the same size for every case, so only HASCLAIM's own cost differs.
    assert _gas(offset, length) - _gas(0, 65) == cost - 3


def test_slice_beyond_any_memory_halts() -> None:
    # The memory for a slice in range at the last offsets costs more gas than the frame has.
    code = _code(SENDER_CLAIM, 2**256 - 10, 66, verifier=SECP256K1, check=False)
    # An exceptional halt uses all the gas of the frame.
    assert _run(code) == (0, LIMIT)


@pytest.mark.parametrize("param, status", [(0x08, 0), (0x09, 1)], ids=["0x08", "0x09"])
def test_txparam_has_no_signature_hash(param: int, status: int) -> None:
    # TXPARAM(param), POP, STOP: index 0x08 is undefined and halts, 0x09 is the frame count.
    code = bytes([0x60, param, TXPARAM, 0x50, 0x00])
    assert _run(code)[0] == status
