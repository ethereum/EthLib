"""The resolved claim that a contract verifier receives, at Hegotá, against EIP-8141."""

# The expected values come from the text of EIP-8141, sections Proof Frames and Signature Hash.
# Repository: ethereum/EIPs
# Commit: e20631d9bdb1971a07c4670519237f5477c8d6cf

from collections.abc import Callable
from typing import Final

import pytest

from ethlib.cryptography.keccak import keccak256
from ethlib.execution import transactions
from ethlib.serialization import rlp
from frame_transactions import Mode, claim, frame, signature_hash_40
from raising import raises
from rlp_items import as_list

from .hegota import Account, FrameReceipt, frame_receipts, frame_tx, run, state

# The contract verifier, at an address that no EIP reserves.
VERIFIER: Final = b"\x33" * 20

# The execution limit of its proof frame, which covers the cold access and the code.
LIMIT: Final = 50_000

# The key of the claims, and the bytes of their proof.
KEY: Final = bytes(range(1, 33))
PROOF: Final = b"\x00\x02"


def _expecting(digest: bytes) -> bytes:
    """A verifier that succeeds exactly when the Keccak-256 hash of its calldata is `digest`."""
    # CALLDATACOPY(0, 0, CALLDATASIZE), then KECCAK256(0, CALLDATASIZE).
    hashing = bytes.fromhex("365f5f37365f20")
    # EQ with the digest, and JUMPI to the STOP at byte 47; otherwise REVERT(0, 0).
    compare = bytes([0x7F]) + digest + bytes.fromhex("14602f57") + bytes.fromhex("5f5ffd5b00")
    return hashing + compare


def _transaction(message: bytes) -> bytes:
    """The sender's frame transaction with one more proof frame, on the verifier."""
    data = claim(KEY, message) + PROOF
    proof = frame(Mode.PROOF, execution=LIMIT, target=VERIFIER, data=data)
    return frame_tx([], proofs=[proof])


def _hash_40(tx: bytes) -> bytes:
    """The 40-byte signature hash of a typed frame transaction."""
    return signature_hash_40(as_list(rlp.decode(tx[1:])))


# EIP-8141, Proof Frames: a zero message of exactly 32 or 40 bytes takes the hash of that length.
# Any other message stays as it is.
# The verifier receives the claim with both length bytes, then the proof.
@pytest.mark.parametrize(
    "message, resolved",
    [
        (bytes(32), lambda h: h[:32]),
        (bytes(40), lambda h: h),
        (bytes(41), lambda h: bytes(41)),
        (bytes(39) + b"\x01", lambda h: bytes(39) + b"\x01"),
    ],
    ids=["zero-32", "zero-40", "zero-41", "literal-40"],
)
def test_contract_verifier_receives_the_resolved_claim(
    message: bytes, resolved: Callable[[bytes], bytes]
) -> None:
    tx = _transaction(message)
    calldata = bytes([len(KEY), len(message)]) + KEY + resolved(_hash_40(tx)) + PROOF
    result = run(tx, state(Account(VERIFIER, _expecting(keccak256(calldata)))))
    # The extra proof frame is the second, and it is charged its whole limit.
    assert frame_receipts(result)[1] == FrameReceipt(1, LIMIT, 0)


def test_zero_40_byte_message_takes_all_40_bytes() -> None:
    # A verifier that expects only the first 32 bytes of the hash rejects the claim.
    tx = _transaction(bytes(40))
    short = bytes([32, 40]) + KEY + _hash_40(tx)[:32] + PROOF
    message = "frameExecution (EthLib.Execution.FrameTransactions.FrameInvalidity.claimFailed 1)"
    with raises(transactions.TransactionError, message):
        run(tx, state(Account(VERIFIER, _expecting(keccak256(short)))))
