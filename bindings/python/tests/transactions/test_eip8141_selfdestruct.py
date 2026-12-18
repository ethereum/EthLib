"""SELFDESTRUCT in a frame transaction of EIP-8141 at Hegotá, against the EIP."""

# The expected values come from the text of EIP-8141, section SELFDESTRUCT.
# Repository: ethereum/EIPs
# Commit: e20631d9bdb1971a07c4670519237f5477c8d6cf

from typing import Final

import pytest

from ethlib.execution import transactions
from frame_transactions import Mode, frame

from .hegota import (
    Account,
    account_of,
    call,
    frame_receipts,
    frame_tx,
    has_account,
    run,
    state,
)

DESTRUCTOR: Final = b"\x33" * 20
CALLER: Final = b"\x44" * 20
BENEFICIARY: Final = b"\x55" * 20
BALANCE: Final = 5

# PUSH20 BENEFICIARY, SELFDESTRUCT.
SELFDESTRUCT_CODE: Final = b"\x73" + BENEFICIARY + b"\xff"

# The gas that the caller forwards to the destructor.
FORWARDED: Final = 60_000

# The opcodes of the two calls that the caller makes.
CALL: Final = 0xF1
DELEGATECALL: Final = 0xF4
STATICCALL: Final = 0xFA


def _caller_code(opcode: int) -> bytes:
    """Call the destructor with no data, then store the status plus 1 and the output size plus 1."""
    # CALL takes a value of 0 between the address and the arguments; the other calls take none.
    value = b"\x60\x00" if opcode == CALL else b""
    return b"".join(
        [
            # The output and the arguments: offset 0 and size 0 each.
            bytes.fromhex("6000600060006000"),
            value,
            # PUSH20 DESTRUCTOR, PUSH2 FORWARDED, then the call.
            b"\x73" + DESTRUCTOR,
            b"\x61" + FORWARDED.to_bytes(2, "big"),
            bytes([opcode]),
            # Slot 0 takes the status plus 1.
            # Slot 1 takes RETURNDATASIZE plus 1.
            bytes.fromhex("600101 600055 3d 600101 600155 00"),
        ]
    )


def _pre(caller: bytes) -> bytes:
    """The sender, the destructor with its balance, and the caller."""
    return state(Account(DESTRUCTOR, SELFDESTRUCT_CODE, BALANCE), Account(CALLER, caller))


def _destructor_kept(result: transactions.Run) -> None:
    """The destructor keeps its code and balance, and the beneficiary gets no account."""
    destructor = account_of(result, DESTRUCTOR)
    assert (destructor.code, destructor.balance) == (SELFDESTRUCT_CODE, BALANCE)
    assert not has_account(result, BENEFICIARY)


def test_top_level_frame_reverts() -> None:
    # SELFDESTRUCT reverts the current EVM call frame, here the frame's own call.
    # The balance is not transferred.
    entry = frame(Mode.SENDER, execution=100_000, target=DESTRUCTOR)
    result = run(frame_tx([entry]), _pre(b""))
    receipt = frame_receipts(result)[-1]
    assert receipt.status == 0
    # A revert keeps the gas left, where an exceptional halt would use all of it.
    assert receipt.execution < 100_000
    _destructor_kept(result)


@pytest.mark.parametrize("opcode", [CALL, DELEGATECALL, STATICCALL])
def test_nested_call_reverts_with_empty_output(opcode: int) -> None:
    # At any call depth, the inner call reverts with empty return data.
    # It reverts before the static check, so a STATICCALL reverts too and does not halt.
    # A revert returns the forwarded gas to the caller, so the frame uses less than it forwarded.
    entry = frame(Mode.SENDER, execution=100_000, state=1_000_000, target=CALLER)
    result = run(frame_tx([entry]), _pre(_caller_code(opcode)))
    receipt = frame_receipts(result)[-1]
    assert receipt.status == 1
    assert receipt.execution < FORWARDED
    # Status 0 and no output.
    assert account_of(result, CALLER).storage == {0: 1, 1: 1}
    _destructor_kept(result)


def test_other_transaction_types_are_unaffected() -> None:
    # Other transaction types are unaffected: the balance moves to the beneficiary.
    # The beneficiary exists, so paying it costs no new account, which the forwarded gas lacks.
    pre = state(
        Account(DESTRUCTOR, SELFDESTRUCT_CODE, BALANCE),
        Account(CALLER, _caller_code(CALL)),
        Account(BENEFICIARY, balance=1),
    )
    # The two new slots cost state gas.
    result = run(call(CALLER, gas=1_000_000), pre)
    # Status 1 and no output.
    assert account_of(result, CALLER).storage == {0: 2, 1: 1}
    assert account_of(result, BENEFICIARY).balance == 1 + BALANCE
    destructor = account_of(result, DESTRUCTOR)
    assert (destructor.code, destructor.balance) == (SELFDESTRUCT_CODE, 0)
