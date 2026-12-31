"""Inclusion of EIP-8141 frame transactions in a partially filled Hegotá block."""

# EIP-8141, Behavior, Fee budget, Block-level gas accounting and Blob handling.
# Repository: ethereum/EIPs
# Commit: 4ac9c0fd0002975c199cfdecc49f9c025d036bd6

# EIP-8141, Constants, sets the base cost that EthLib uses.
# Repository: ethereum/EIPs
# Commit: cd68a8f704038dd75361225044e852582f1d4ed1

# EIP-8141, Constraints and Gas Accounting, including the price of proof bytes.
# Repository: ethereum/EIPs
# Commit: 9d3f9505124460a9c2bfe1b5e3a78b052c1b16c1

# EIP-4844, Gas accounting, and EIP-8135, BPO2 Parameters, set the blob gas and its price.
# Repository: ethereum/EIPs
# Commit: 255a0b123e449404e1fa8c732cd14a5afda3ca2b

import pytest

from ethlib.execution import transactions
from ethlib.serialization import rlp
from ethlib.serialization.rlp import Item
from frame_transactions import ELIDED_FLAG, FRAME_TX_TYPE, Mode, frame, int_bytes
from raising import raises

from .hegota import CHAIN_ID, DELEGATE, FORK, SENDER, call, frame_tx, run, state

LIMIT = 30_000_000
PRE = state()

# The proof claim contains 44 zero bytes and 22 nonzero bytes, including the two lengths.
# The 65 proof bytes count as nonzero, whatever the signature.
# The execution limits of PROOF, VERIFY and SENDER together exceed the calldata floor.
INTRINSIC = 9_000 + 3 * 475 + 4 * (44 + 4 * (22 + 65))
EXECUTION = INTRINSIC + 10_000 + 50_000 + 25_000
STATE = 110_000
SIGNED = frame_tx([frame(Mode.SENDER, target=DELEGATE, execution=25_000, state=STATE)])


def _check(
    tx: bytes,
    pre: bytes = PRE,
    *,
    fork: str = FORK,
    chain_id: int = CHAIN_ID,
    execution: int = 0,
    state_gas: int = 0,
    blob: int = 0,
    base_fee: int = 1,
    excess: int = 0,
    gas_limit: int = LIMIT,
) -> transactions.Included:
    return transactions.check_frame_in_block(
        fork,
        chain_id,
        tx,
        pre,
        gas_limit=gas_limit,
        execution_gas_used=execution,
        state_gas_used=state_gas,
        blob_gas_used=blob,
        base_fee=base_fee,
        excess_blob_gas=excess,
    )


def test_signed_transaction_fits_both_dimensions_exactly() -> None:
    assert transactions.check(FORK, CHAIN_ID, SIGNED) == (SENDER, INTRINSIC)
    # The same signed transaction also completes when run first in a block.
    assert run(SIGNED, PRE).succeeded is None
    included = _check(SIGNED, execution=LIMIT - EXECUTION, state_gas=LIMIT - STATE)
    assert included == transactions.Included(SENDER, 2, 0)


@pytest.mark.parametrize(
    "execution, state_gas, needed",
    [
        (LIMIT - EXECUTION + 1, 0, EXECUTION),
        (LIMIT - EXECUTION, LIMIT - STATE + 1, STATE),
        (LIMIT - EXECUTION + 1, LIMIT - STATE + 1, EXECUTION),
    ],
)
def test_one_gas_short(execution: int, state_gas: int, needed: int) -> None:
    message = f"gasAllowanceExceeded (gas := {needed}) (available := {needed - 1})"
    with raises(transactions.TransactionError, message) as info:
        _check(SIGNED, execution=execution, state_gas=state_gas)
    assert info.value.code == 201


# EIP-4844, Gas accounting, with the default BPO2 parameters of EIP-8135.
# At excess equal to the update fraction, fake_exponential gives 2 wei per blob gas.
BLOB_GAS = 2**17
BLOB_USED = 20 * BLOB_GAS
EXCESS = 11_684_671
# One nine-byte frame costs more at the floor than its intrinsic gas of 9475.
FLOOR = 9_000 + 9 * 64
MAX_GAS = FLOOR + 1
REQUIRED = 7 * MAX_GAS + 2 * BLOB_GAS


def _blob_tx(*, fee: int = REQUIRED, nonce: int = 0, flags: int = 0) -> bytes:
    """A frame with one state gas and no approval, to distinguish inclusion from execution."""
    entry = frame(Mode.DEFAULT, execution=0, state=1, flags=flags)
    fees = [int_bytes(fee), int_bytes(3)]
    hashes = [b"\x01" + bytes(31)]
    fields: list[Item] = [int_bytes(CHAIN_ID), [], int_bytes(nonce), SENDER, [entry], fees, hashes]
    return bytes([FRAME_TX_TYPE]) + rlp.encode(fields)


@pytest.mark.parametrize(
    "extra, price", [(0, 7), (MAX_GAS - 1, 7), (MAX_GAS, 8), (4 * MAX_GAS, 10)]
)
def test_fee_budget_and_price(extra: int, price: int) -> None:
    # The tip per gas rounds down and cannot exceed 3, even with room in the fee budget.
    included = _check(
        _blob_tx(fee=REQUIRED + extra),
        state(sender=None),
        execution=LIMIT - FLOOR,
        state_gas=LIMIT - 1,
        blob=BLOB_USED,
        base_fee=7,
        excess=EXCESS,
    )
    assert included == transactions.Included(SENDER, price, BLOB_GAS)


def test_floor_sets_the_execution_reservation() -> None:
    # The block must hold the floor, above the intrinsic gas, with any gas limit.
    assert _check(_blob_tx(), base_fee=7, excess=EXCESS, gas_limit=FLOOR).gas_price == 7
    message = f"gasAllowanceExceeded (gas := {FLOOR}) (available := {FLOOR - 1})"
    with raises(transactions.TransactionError, message) as info:
        _check(_blob_tx(), execution=1, base_fee=7, excess=EXCESS, gas_limit=FLOOR)
    assert info.value.code == 201


@pytest.mark.parametrize("nonce", [0, 1])
def test_fee_before_nonce(nonce: int) -> None:
    message = f"frameFee {{ maxFee := {REQUIRED - 1}, required := {REQUIRED} }}"
    with raises(transactions.TransactionError, message) as info:
        _check(_blob_tx(fee=REQUIRED - 1, nonce=nonce), base_fee=7, excess=EXCESS)
    assert info.value.code == 20


@pytest.mark.parametrize("fee", [0, REQUIRED])
def test_blob_capacity_before_fee(fee: int) -> None:
    message = "blobGasLimitExceeded (blobGas := 131072) (available := 131071)"
    with raises(transactions.TransactionError, message) as info:
        _check(_blob_tx(fee=fee), blob=BLOB_USED + 1, base_fee=7, excess=EXCESS)
    assert info.value.code == 202


def test_state_before_blob_capacity() -> None:
    message = "gasAllowanceExceeded (gas := 1) (available := 0)"
    with raises(transactions.TransactionError, message) as info:
        _check(_blob_tx(), state_gas=LIMIT, blob=BLOB_USED + 1)
    assert info.value.code == 201


def test_static_rules_before_capacity() -> None:
    message = f"frame (EthLib.Execution.FrameTransactions.FrameError.maxFeeOverflow {2**128})"
    with raises(transactions.TransactionError, message) as info:
        _check(_blob_tx(fee=2**128), execution=LIMIT)
    assert info.value.code == 18
    with raises(
        transactions.TransactionError, "wrongChainId (expected := 2) (actual := 1)"
    ) as info:
        _check(_blob_tx(fee=2**128), chain_id=2, execution=LIMIT)
    assert info.value.code == 11


def test_nonce_must_match_the_supplied_state() -> None:
    pre = rlp.encode([[SENDER, b"\x01", b"", b"", []]])
    assert _check(_blob_tx(nonce=1), pre).sender == SENDER
    for nonce, reason in [(0, "tooLow"), (2, "tooHigh")]:
        message = f"frameNonce (EthLib.Execution.FrameTransactions.NonceError.{reason} 1 {nonce})"
        with raises(transactions.TransactionError, message) as info:
            _check(_blob_tx(nonce=nonce), pre)
        assert info.value.code == 19


@pytest.mark.parametrize(
    "fork, tx, code, message",
    [
        ("glamsterdam", SIGNED, 2, "unsupportedType (type := 6)"),
        ("pq", SIGNED, 0, "fork pq not yet specified"),
        (FORK, call(DELEGATE, gas=50_000), 0, "expected a frame transaction"),
        (FORK, b"", 1, "emptyTransaction"),
        (
            FORK,
            _blob_tx(flags=ELIDED_FLAG),
            17,
            "frameDecoding (EthLib.Execution.FrameTransactions.FrameDecodeError.reservedFlags 64)",
        ),
    ],
)
def test_fork_and_envelope(fork: str, tx: bytes, code: int, message: str) -> None:
    with raises(transactions.TransactionError, message) as info:
        _check(tx, fork=fork)
    assert info.value.code == code


def test_argument_errors() -> None:
    with raises(transactions.TransactionError, "state is not an RLP list") as info:
        _check(SIGNED, b"\x80")
    assert info.value.code == 2
    with raises(transactions.TransactionError, "excess blob gas is 2^64 or more") as info:
        _check(SIGNED, excess=2**64)
    assert info.value.code == 0
    with raises(
        transactions.TransactionError, f"expected an int below {2**64}, got {2**64}"
    ) as info:
        _check(SIGNED, chain_id=2**64)
    assert info.value.code == 0
    with raises(transactions.TransactionError, "expected an int") as info:
        _check(SIGNED, state_gas=True)
    assert info.value.code == 0
    with raises(transactions.TransactionError, "expected bytes") as info:
        # Pass the wrong type to check that the export rejects it at runtime.
        _check(SIGNED, "state")  # ty: ignore[invalid-argument-type]
    assert info.value.code == 0
    with raises(ValueError, "cannot pass a negative int to Lean"):
        _check(SIGNED, state_gas=-1)


def test_provisional_fork_checks_as_hegota() -> None:
    included = _check(
        SIGNED, fork="provisional", execution=LIMIT - EXECUTION, state_gas=LIMIT - STATE
    )
    assert included == transactions.Included(SENDER, 2, 0)


def test_original_check_still_stops_at_bpo5() -> None:
    with raises(transactions.TransactionError, "fork hegota not yet specified") as info:
        transactions.check_in_block(
            FORK,
            CHAIN_ID,
            SIGNED,
            PRE,
            gas_limit=LIMIT,
            gas_used=0,
            blob_gas_used=0,
            base_fee=1,
            excess_blob_gas=0,
        )
    assert info.value.code == 0
