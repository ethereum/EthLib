"""The address 0x81a2, which EIP-8141 does not reserve as a protocol verifier, at Hegotá."""

# The expected values come from the text of EIP-8141, and of EIP-8038 where a comment says so.
# Repository: ethereum/EIPs
# Commit: 2a8d5a46622e01fe04eb602965c33fdd1cc6d57f

from typing import Final

import pytest

from ethlib.execution import transactions
from ethlib.serialization.rlp import Item
from frame_transactions import SECP256K1_VERIFIER, Mode, claim, frame
from raising import raises

from .hegota import (
    PROOF_LIMIT,
    VERIFY_LIMIT,
    Account,
    FrameReceipt,
    account_of,
    call,
    frame_receipts,
    frame_tx,
    run,
    state,
    word,
)

# EIP-8141, Constants and Protocol Verifiers: the two reserved addresses are 0x81a1 and 0x81a3.
# 0x81a2 is none of them, so it holds an ordinary account.
UNRESERVED_0x81A2: Final = (0x81A2).to_bytes(20, "big")

# EIP-8038: a cold account access costs 3000, and a warm one 100.
COLD_ACCOUNT_ACCESS: Final = 3_000
WARM_ACCESS: Final = 100

# An address that no EIP reserves, to compare 0x81a2 with.
ORDINARY: Final = b"\x33" * 20

# The gas of a call, which covers the state gas of a new storage slot.
CALL_GAS: Final = 1_000_000

# A code that stores 1 in slot 0: PUSH1 1, PUSH1 0, SSTORE, STOP.
STORE_ONE: Final = bytes.fromhex("600160005500")

# A contract verifier that accepts every claim: STOP.
ACCEPT_ALL: Final = bytes.fromhex("00")

# The claim of the extra proof frame: a key of 1 and the canonical signature hash, with no proof.
CLAIM: Final = claim(word(b"\x01"))

# The receipts of the secp256k1 proof frame and of the VERIFY frame whose default code approves.
# EIP-8141, Transaction settlement: a proof frame is charged its full execution limit.
SECP256K1_PROOF: Final = FrameReceipt(1, PROOF_LIMIT, 0)
# EIP-8141, Cross-frame interactions and Default code: the sender is warm.
# The default code draws no execution gas beyond that access.
VERIFY: Final = FrameReceipt(1, WARM_ACCESS, 0)


def _proof(execution: int) -> list[Item]:
    """A proof frame on 0x81a2 with the claim and this execution limit."""
    return frame(Mode.PROOF, execution=execution, target=UNRESERVED_0x81A2, data=CLAIM)


def test_call_runs_the_code_at_0x81a2() -> None:
    # A message to 0x81a2 runs its code, and costs what the same code costs at an ordinary address.
    pre = state(Account(UNRESERVED_0x81A2, STORE_ONE))
    result = run(call(UNRESERVED_0x81A2, gas=CALL_GAS), pre)
    ordinary = run(call(ORDINARY, gas=CALL_GAS), state(Account(ORDINARY, STORE_ONE)))
    assert result.succeeded is True
    assert result.gas_used == ordinary.gas_used
    assert account_of(result, UNRESERVED_0x81A2).storage == {0: 1}


def test_call_to_a_protocol_verifier_runs_no_code() -> None:
    # EIP-8141, Protocol Verifiers: a transaction sent directly to a verifier fails execution.
    # Its top-level call consumes all its execution gas, whatever the code at the address.
    pre = state(Account(SECP256K1_VERIFIER, STORE_ONE))
    result = run(call(SECP256K1_VERIFIER, gas=CALL_GAS), pre)
    assert (result.succeeded, result.gas_used) == (False, CALL_GAS)
    assert account_of(result, SECP256K1_VERIFIER).storage == {}


# EIP-8141, Pure Context: a contract verifier is always charged as cold, 3000 gas by EIP-8038.
# Any limit that covers that charge proves the claim, and the frame is charged its whole limit.
@pytest.mark.parametrize("execution", [COLD_ACCOUNT_ACCESS, COLD_ACCOUNT_ACCESS + 1])
def test_proof_frame_on_0x81a2_is_a_contract_verifier(execution: int) -> None:
    # EIP-8141, Proof Frames: the claim holds when the call to the verifier succeeds.
    pre = state(Account(UNRESERVED_0x81A2, ACCEPT_ALL))
    result = run(frame_tx([], proofs=[_proof(execution)]), pre)
    assert frame_receipts(result) == [SECP256K1_PROOF, FrameReceipt(1, execution, 0), VERIFY]


def test_proof_frame_on_0x81a2_pays_a_cold_access() -> None:
    # EIP-8141, Pure Context: a proof frame starts with only the precompiles and verifiers warm.
    # 0x81a2 is cold there, so one gas short of the cold access fails the claim.
    # EIP-8141, Behavior: a frame that cannot cover the access charge halts exceptionally.
    # EIP-8141, Proof Frames: a claim that does not hold makes the transaction invalid.
    pre = state(Account(UNRESERVED_0x81A2, ACCEPT_ALL))
    message = "frameExecution (EthLib.Execution.FrameTransactions.FrameInvalidity.claimFailed 1)"
    with raises(transactions.TransactionError, message):
        run(frame_tx([], proofs=[_proof(COLD_ACCOUNT_ACCESS - 1)]), pre)


def test_proof_frame_on_0x81a2_without_code_fails() -> None:
    # EIP-8141, Default code: a PROOF frame on an account without code reverts.
    # An account without code is not a verifier, so its claim fails.
    message = "frameExecution (EthLib.Execution.FrameTransactions.FrameInvalidity.claimFailed 1)"
    with raises(transactions.TransactionError, message):
        run(frame_tx([], proofs=[_proof(VERIFY_LIMIT)]), state())


# EIP-8141, Protocol Verifiers: a non-proof frame on a verifier halts under the usual rules.
# At 0x81a2 the frame runs the code there, as at any account.
@pytest.mark.parametrize(
    "target, status, storage",
    [(UNRESERVED_0x81A2, 1, {0: 1}), (SECP256K1_VERIFIER, 0, {})],
    ids=["0x81a2", "0x81a1"],
)
def test_default_frame_runs_the_code_unless_a_verifier(
    target: bytes, status: int, storage: dict[int, int]
) -> None:
    entry = frame(Mode.DEFAULT, execution=100_000, state=1_000_000, target=target)
    result = run(frame_tx([entry]), state(Account(target, STORE_ONE)))
    assert frame_receipts(result)[-1].status == status
    assert account_of(result, target).storage == storage
