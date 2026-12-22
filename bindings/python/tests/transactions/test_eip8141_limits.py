"""Fee and gas limits in the static checks of EIP-8141 at Hegotá."""

# EIP-8141, Constants, Constraints and Gas Accounting.
# Repository: ethereum/EIPs
# Commit: 9d3f9505124460a9c2bfe1b5e3a78b052c1b16c1

import pytest

from ethlib.execution import transactions
from ethlib.serialization import rlp
from ethlib.serialization.rlp import Item
from frame_transactions import ATOMIC_BATCH_FLAG, FRAME_TX_TYPE, Mode, frame, int_bytes
from raising import raises

from .hegota import CHAIN_ID, FORK, SENDER

MAX_FEE_FIELD = 2**128 - 1
TX_MAX_GAS_LIMIT = 2**24
TX_MAX_TOTAL_GAS_LIMIT = 2**32 - 1

# Each frame has empty data and carries no value.
ONE_FRAME_INTRINSIC = 9_000 + 475
TWO_FRAME_INTRINSIC = 9_000 + 2 * 475


def _transaction(*frames: list[Item], fee: int = 1, priority: int = 0) -> bytes:
    """Encode an unsigned transaction for the static checks, which run before approval."""
    fees = [int_bytes(fee), int_bytes(priority)]
    fields: list[Item] = [int_bytes(CHAIN_ID), [], b"", SENDER, list(frames), fees, []]
    return bytes([FRAME_TX_TYPE]) + rlp.encode(fields)


def test_largest_fee_fields_pass() -> None:
    entry = frame(Mode.DEFAULT, execution=0)
    tx = _transaction(entry, fee=MAX_FEE_FIELD, priority=MAX_FEE_FIELD)
    assert transactions.check(FORK, CHAIN_ID, tx) == (SENDER, ONE_FRAME_INTRINSIC)


@pytest.mark.parametrize(
    "fee, priority, error",
    [
        (2**128, 0, "maxFeeOverflow"),
        (MAX_FEE_FIELD, 2**128, "priorityFeeOverflow"),
    ],
)
def test_each_fee_field_must_fit_in_128_bits(fee: int, priority: int, error: str) -> None:
    tx = _transaction(frame(Mode.DEFAULT, execution=0), fee=fee, priority=priority)
    message = f"frame (EthLib.Execution.FrameTransactions.FrameError.{error} {2**128})"
    with raises(transactions.TransactionError, message):
        transactions.check(FORK, CHAIN_ID, tx)


def test_execution_cap_excludes_state_gas() -> None:
    # Execution at the cap passes beside a state limit, and one more unit of execution fails.
    execution = TX_MAX_GAS_LIMIT - ONE_FRAME_INTRINSIC
    tx = _transaction(frame(Mode.DEFAULT, execution=execution, state=1))
    assert transactions.check(FORK, CHAIN_ID, tx) == (SENDER, ONE_FRAME_INTRINSIC)
    over = _transaction(frame(Mode.DEFAULT, execution=execution + 1, state=1))
    message = f"frame (EthLib.Execution.FrameTransactions.FrameError.gasLimitExceeded {2**24 + 1})"
    with raises(transactions.TransactionError, message):
        transactions.check(FORK, CHAIN_ID, over)


def test_total_cap_counts_both_limits_of_every_frame() -> None:
    # The two execution limits and the intrinsic gas together reach the execution cap.
    first = frame(Mode.DEFAULT, execution=1_000, state=1)
    execution = TX_MAX_GAS_LIMIT - TWO_FRAME_INTRINSIC - 1_000
    state = TX_MAX_TOTAL_GAS_LIMIT - TX_MAX_GAS_LIMIT - 1
    tx = _transaction(first, frame(Mode.DEFAULT, execution=execution, state=state))
    assert transactions.check(FORK, CHAIN_ID, tx) == (SENDER, TWO_FRAME_INTRINSIC)
    over = _transaction(first, frame(Mode.DEFAULT, execution=execution, state=state + 1))
    message = f"frame (EthLib.Execution.FrameTransactions.FrameError.gasLimitExceeded {2**32})"
    with raises(transactions.TransactionError, message):
        transactions.check(FORK, CHAIN_ID, over)


def test_total_cap_counts_state_gas_above_the_floor() -> None:
    # The limits list takes 7 bytes for its prefix, zero execution and a four-byte state limit.
    # Five other one-byte fields and the frame prefix give 13 bytes at 64 gas each.
    floor = 9_000 + 13 * 64
    assert floor > ONE_FRAME_INTRINSIC
    state = TX_MAX_TOTAL_GAS_LIMIT - floor
    tx = _transaction(frame(Mode.DEFAULT, execution=0, state=state))
    assert transactions.check(FORK, CHAIN_ID, tx) == (SENDER, ONE_FRAME_INTRINSIC)
    over = _transaction(frame(Mode.DEFAULT, execution=0, state=state + 1))
    message = f"frame (EthLib.Execution.FrameTransactions.FrameError.gasLimitExceeded {2**32})"
    with raises(transactions.TransactionError, message):
        transactions.check(FORK, CHAIN_ID, over)


@pytest.mark.parametrize(
    "first, second, derived",
    [
        # Execution limits that sum to exactly 2^64 break the execution cap.
        ((1, 0), (2**64 - 1, 0), TWO_FRAME_INTRINSIC + 2**64),
        # Execution and state limits that sum to exactly 2^64 break only the total cap.
        ((2**20, 0), (0, 2**64 - 2**20), TWO_FRAME_INTRINSIC + 2**64),
    ],
)
def test_gas_caps_bound_limits_that_sum_to_64_bits(
    first: tuple[int, int], second: tuple[int, int], derived: int
) -> None:
    frames = [frame(Mode.DEFAULT, execution=e, state=s) for e, s in (first, second)]
    message = f"frame (EthLib.Execution.FrameTransactions.FrameError.gasLimitExceeded {derived})"
    with raises(transactions.TransactionError, message):
        transactions.check(FORK, CHAIN_ID, _transaction(*frames))


def test_frame_rules_come_before_the_gas_caps() -> None:
    # The limits sum past 2^64 at the second frame, which also breaks a frame rule.
    first = frame(Mode.DEFAULT, execution=2**64 - 1)
    last = frame(Mode.DEFAULT, execution=2**64 - 1, flags=ATOMIC_BATCH_FLAG)
    message = (
        "frame (EthLib.Execution.FrameTransactions.FrameError.invalidFrame 1 "
        "(EthLib.Execution.FrameTransactions.FrameRule.batchAtLastFrame))"
    )
    with raises(transactions.TransactionError, message):
        transactions.check(FORK, CHAIN_ID, _transaction(first, last))
