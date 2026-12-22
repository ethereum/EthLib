"""APPROVE in a static call at Hegotá, against EIP-8141."""

# EIP-8141, Behavior of APPROVE, Frame gas pools and Cross-frame interactions.
# EIP-8038, Parameters, gives the warm and cold account charges.
#
# Repository: ethereum/EIPs, for both EIPs
# Commit: 9d3f9505124460a9c2bfe1b5e3a78b052c1b16c1

from typing import Final

import pytest

from ethlib.serialization import rlp
from frame_transactions import APPROVE_EXECUTION_AND_PAYMENT, FRAME_TX_TYPE, Mode, frame, int_bytes

from .hegota import (
    CHAIN_ID,
    SENDER,
    Account,
    FrameReceipt,
    account_of,
    frame_receipts,
    frame_tx,
    run,
    state,
)

BALANCE: Final = 10**18
FORWARDED: Final = 20_000
WARM: Final = 100
COLD: Final = 3_000
STATICCALL: Final = b"\xfa"
CALL: Final = b"\xf1"

# Yellow Paper, Shanghai, Appendices G and H, and EIP-3855 for PUSH0.
# PUSH1 3, PUSH0, PUSH0, APPROVE with no output costs 3 + 2 + 2 + 0.
APPROVE: Final = bytes.fromhex("6003 5f 5f aa")
# RETURNDATASIZE, OR, PUSH0, JUMPI costs 2 + 3 + 2 + 10.
# A nonzero status or any output makes the caller jump to byte 0, which is not a JUMPDEST.
EXPECT_FAILURE: Final = bytes.fromhex("3d 17 5f 57")


@pytest.mark.parametrize(
    "mode, opcode, scope, succeeds",
    [
        (Mode.DEFAULT, STATICCALL, 3, False),
        (Mode.DEFAULT, STATICCALL, 4, False),
        (Mode.DEFAULT, CALL, 3, True),
        (Mode.VERIFY, STATICCALL, 3, True),
    ],
)
def test_approval_at_the_resolved_target(
    mode: Mode, opcode: bytes, scope: int, succeeds: bool
) -> None:
    # The sender calls itself with empty data, so the child runs APPROVE at the resolved target.
    # CALLDATASIZE, PUSH1 9, JUMPI costs 15 and takes the outer call to the JUMPDEST.
    child = bytes.fromhex("36 6009 57") + bytes([0x60, scope]) + bytes.fromhex("5f 5f aa")
    # JUMPDEST, four zero arguments, ADDRESS and PUSH2 cost 1 + 8 + 2 + 3.
    # CALL takes one more PUSH0 for the value.
    value = b"\x5f" if opcode == CALL else b""
    outer = (
        bytes.fromhex("5b 5f5f5f5f") + value + b"\x30\x61" + FORWARDED.to_bytes(2, "big") + opcode
    )
    # On success, ISZERO inverts the status before the check and the parent stops.
    # After a failed child, the parent must still be able to approve both scopes.
    tail = b"\x15" + EXPECT_FAILURE + b"\x00" if succeeds else EXPECT_FAILURE + APPROVE
    code = child + outer + tail
    entry = frame(mode, execution=50_000, flags=APPROVE_EXECUTION_AND_PAYMENT, data=b"\x01")
    fees = [int_bytes(10**16), b""]
    tx = bytes([FRAME_TX_TYPE]) + rlp.encode(
        [int_bytes(CHAIN_ID), [], b"", SENDER, [entry], fees, []]
    )
    result = run(tx, state(sender=Account(SENDER, code, BALANCE)))

    # The sender is warm at both frame entry and the nested call.
    caller = WARM + 15 + 14 + (2 if value else 0) + WARM + 17
    # A static call outside VERIFY consumes all forwarded gas even when scope 4 would revert.
    used = caller + (15 + 7 + 3 if succeeds else FORWARDED + 7)
    assert frame_receipts(result) == [FrameReceipt(1, used, 0)]
    # Exactly one payment increments the nonce and pays the base fee of 1 wei with no tip.
    sender = account_of(result, SENDER)
    assert (sender.nonce, sender.balance, sender.code, sender.storage) == (
        1,
        BALANCE - result.gas_used,
        code,
        {},
    )


@pytest.mark.parametrize("opcode", [STATICCALL, CALL])
def test_static_check_precedes_target_revert(opcode: bytes) -> None:
    # A SENDER frame calls a different account after the transaction already has a payer.
    caller, other = b"\x33" * 20, b"\x44" * 20
    value = b"\x5f" if opcode == CALL else b""
    # Four zero arguments, PUSH20, PUSH2 and the call, then check the failure and stop.
    code = (
        bytes.fromhex("5f5f5f5f")
        + value
        + b"\x73"
        + other
        + b"\x61"
        + FORWARDED.to_bytes(2, "big")
        + opcode
        + EXPECT_FAILURE
        + b"\x00"
    )
    entry = frame(Mode.SENDER, execution=50_000, target=caller)
    result = run(frame_tx([entry]), state(Account(caller, code), Account(other, APPROVE)))
    # The target mismatch reverts a regular call after 7 gas, returning all unused gas.
    child = FORWARDED if opcode == STATICCALL else 7
    used = COLD + 8 + (2 if value else 0) + 3 + 3 + COLD + child + 17
    assert frame_receipts(result)[-1] == FrameReceipt(1, used, 0)
