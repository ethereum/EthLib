"""The set-delegate operation and the call data floor of EIP-8141 at Hegotá, against the EIP."""

# EIP-8141 sets the base cost of a frame transaction.
# Repository: ethereum/EIPs
# Commit: cd68a8f704038dd75361225044e852582f1d4ed1

# The proof floor price follows EIP-8141, Constants and Gas Accounting.
# Repository: ethereum/EIPs
# Commit: 9d3f9505124460a9c2bfe1b5e3a78b052c1b16c1

# The other values come from EIP-8141 and, where indicated, EIP-7851.
# Repository: ethereum/EIPs
# Commit: 4ac9c0fd0002975c199cfdecc49f9c025d036bd6

from collections.abc import Sequence
from typing import Final

import pytest

from ethlib.execution import transactions
from ethlib.serialization import rlp
from ethlib.serialization.rlp import Item
from frame_transactions import (
    APPROVE_EXECUTION,
    APPROVE_PAYMENT,
    ATOMIC_BATCH_FLAG,
    LEANSPHINCS_VERIFIER,
    SECP256K1_VERIFIER,
    Mode,
    claim,
    claim_length,
    frame,
)
from raising import raises
from rlp_items import as_bytes, as_int

from .hegota import (
    CHAIN_ID,
    DELEGATE,
    DISABLED,
    FORK,
    PROOF_LIMIT,
    SENDER,
    Account,
    FrameReceipt,
    account_of,
    approving_frames,
    frame_receipts,
    frame_tx,
    has_account,
    run,
    state,
)

# EIP-8141, Constants, and the parameters it takes from other EIPs.
FRAME_TX_INTRINSIC_COST: Final = 9_000
FRAME_TX_PER_FRAME_COST: Final = 475
TX_MAX_GAS_LIMIT: Final = 16_777_216
CPSB: Final = 1_530
STATE_BYTES_PER_NEW_ACCOUNT: Final = 120
STATE_BYTES_PER_AUTH_BASE: Final = 23
SETSELFDELEGATE_WRITE_GAS: Final = 9_000
STANDARD_TOKEN_COST: Final = 4
FLOOR_GAS_PER_BYTE: Final = 64
PROOF_FLOOR_GAS_PER_BYTE: Final = 48

# EIP-8141, Constants: the set-delegate selector, data length and reserved address.
# Repository: ethereum/EIPs
# Commit: 9d3f9505124460a9c2bfe1b5e3a78b052c1b16c1
SET_DELEGATE_SELECTOR: Final = b"\x00"
SET_DELEGATE_DATA_LENGTH: Final = 21
DEFAULT_ACCOUNT: Final = (0x8141).to_bytes(20, "big")

# EIP-8141, Behavior: each frame is first charged the access of its resolved target.
# EIP-8141, Cross-frame interactions: the sender is warm.
# EIP-7851, Parameters: a warm access costs 100, WARM_ACCESS of EIP-8038.
SENDER_ACCESS: Final = 100

# EIP-8141, Behavior and Set-delegate operation: the entry access, then the two charges of step 4.
SET_DELEGATE_EXECUTION: Final = SENDER_ACCESS + SETSELFDELEGATE_WRITE_GAS
SET_DELEGATE_STATE: Final = STATE_BYTES_PER_AUTH_BASE * CPSB

# EIP-8141, Set-delegate operation, step 3: the charge for a sender that does not exist.
NEW_ACCOUNT_STATE: Final = STATE_BYTES_PER_NEW_ACCOUNT * CPSB

OTHER: Final = b"\x11" * 20
PAYMASTER: Final = b"\x22" * 20

# The paymaster's code approves payment: PUSH1 1, PUSH1 0, PUSH1 0, APPROVE.
APPROVE_PAYMENT_CODE: Final = bytes.fromhex("6001 6000 6000 aa")

# The receipts of the two approving frames.
# EIP-8141, Transaction settlement: a proof frame is charged its full execution limit.
# EIP-8141, Default code: the VERIFY frame's default code draws no execution gas of its own.
APPROVED: Final = (FrameReceipt(1, PROOF_LIMIT, 0), FrameReceipt(1, SENDER_ACCESS, 0))


def _tokens_in(data: bytes) -> int:
    """EIP-8141, Gas Accounting: `tokens_in`."""
    zero_bytes = data.count(0)
    return zero_bytes + (len(data) - zero_bytes) * 4


def _frame_data_tokens(entry: Item) -> int:
    """EIP-8141, Gas Accounting: `frame_data_tokens`, with the proof priced by its length alone."""
    data = as_bytes(entry, 5)
    if as_int(entry, 0) == Mode.PROOF:
        end = claim_length(data)
        return _tokens_in(data[:end]) + len(data[end:]) * 4
    return _tokens_in(data)


def _intrinsic_gas(frames: Sequence[Item]) -> int:
    """EIP-8141, Gas Accounting: `frame_tx_intrinsic_gas` of frames that carry no value."""
    data_cost = sum(STANDARD_TOKEN_COST * _frame_data_tokens(entry) for entry in frames)
    return FRAME_TX_INTRINSIC_COST + len(frames) * FRAME_TX_PER_FRAME_COST + data_cost


def _frame_floor_gas(entry: Item) -> int:
    """Price one encoded frame under EIP-8141, Gas Accounting."""
    proof_bytes = 0
    if as_int(entry, 0) == Mode.PROOF and as_bytes(entry, 2) in (
        SECP256K1_VERIFIER,
        LEANSPHINCS_VERIFIER,
    ):
        data = as_bytes(entry, 5)
        proof_bytes = len(data) - claim_length(data)
    ordinary_bytes = len(rlp.encode(entry)) - proof_bytes
    return FLOOR_GAS_PER_BYTE * ordinary_bytes + PROOF_FLOOR_GAS_PER_BYTE * proof_bytes


def _calldata_floor_gas(frames: Sequence[Item]) -> int:
    """The transaction base plus the floor charge of each frame."""
    return FRAME_TX_INTRINSIC_COST + sum(_frame_floor_gas(entry) for entry in frames)


def _gas_used(frames: Sequence[Item], receipts: Sequence[FrameReceipt]) -> int:
    """EIP-8141, Transaction settlement: `gas_used` with no storage refund."""
    execution = sum(receipt.execution for receipt in receipts)
    tx_state_gas = sum(receipt.state for receipt in receipts)
    gas_used_before_refund = _intrinsic_gas(frames) + execution + tx_state_gas
    tx_execution_gas = max(gas_used_before_refund - tx_state_gas, _calldata_floor_gas(frames))
    return tx_execution_gas + tx_state_gas


def _max_gas(frames: Sequence[Item]) -> int:
    """EIP-8141, Gas Accounting: `max_gas`, from the standard limit, the floor and the state."""
    executions = sum(as_int(entry, 3, 0) for entry in frames)
    states = sum(as_int(entry, 3, 1) for entry in frames)
    standard_gas_limit = _intrinsic_gas(frames) + executions + states
    return max(standard_gas_limit, _calldata_floor_gas(frames) + states)


def _all_frames(*frames: list[Item]) -> list[list[Item]]:
    """The frames of `frame_tx(frames)`, with the approving frames first."""
    return [*approving_frames(), *frames]


def _set_delegate(
    data: bytes,
    *,
    mode: Mode = Mode.SENDER,
    target: bytes = b"",
    execution: int = SET_DELEGATE_EXECUTION,
    state: int = SET_DELEGATE_STATE,
    flags: int = 0,
) -> list[Item]:
    """A frame with this data, by default a SENDER frame on the sender with the gas it needs."""
    return frame(mode, execution=execution, state=state, target=target, flags=flags, data=data)


def _payload(size: int, *, target: bytes = b"") -> list[Item]:
    """A DEFAULT frame of `size` zero bytes, so a leading zero cannot select set-delegate."""
    return frame(Mode.DEFAULT, execution=SENDER_ACCESS, target=target, data=bytes(size))


SET_TO_DELEGATE: Final = SET_DELEGATE_SELECTOR + DELEGATE


# An empty target and the sender both resolve to the sender; distinct bytes check the order.
@pytest.mark.parametrize(
    "target, delegate",
    [(b"", DELEGATE), (SENDER, bytes(range(1, 21)))],
    ids=["implicit", "explicit"],
)
def test_set_delegate_writes_the_disabled_indicator(target: bytes, delegate: bytes) -> None:
    entry = _set_delegate(SET_DELEGATE_SELECTOR + delegate, target=target)
    result = run(frame_tx([entry]), state())
    receipts = [*APPROVED, FrameReceipt(1, SET_DELEGATE_EXECUTION, SET_DELEGATE_STATE)]
    assert frame_receipts(result) == receipts
    assert result.gas_used == _gas_used(_all_frames(entry), receipts)
    sender = account_of(result, SENDER)
    # EIP-8141, APPROVE Behavior: the approval of payment increments the nonce.
    # EIP-8141, Set-delegate operation, step 5: the code of the sender.
    assert (sender.nonce, sender.code) == (1, DISABLED + delegate)


# EIP-8141, Set-delegate operation, step 1: each case reverts after the entry charge.
@pytest.mark.parametrize(
    "data",
    [
        SET_DELEGATE_SELECTOR,
        SET_TO_DELEGATE[: SET_DELEGATE_DATA_LENGTH - 1],
        SET_TO_DELEGATE + b"\x00",
        SET_DELEGATE_SELECTOR + bytes(20),
        SET_DELEGATE_SELECTOR + DEFAULT_ACCOUNT,
    ],
    ids=["selector-alone", "20-bytes", "22-bytes", "zero-delegate", "default-account"],
)
def test_set_delegate_reverts(data: bytes) -> None:
    entry = _set_delegate(data)
    result = run(frame_tx([entry]), state())
    receipts = [*APPROVED, FrameReceipt(0, SENDER_ACCESS, 0)]
    assert frame_receipts(result) == receipts
    assert result.gas_used == _gas_used(_all_frames(entry), receipts)
    assert account_of(result, SENDER).code == b""


# EIP-8141, Set-delegate operation, step 4: a charge that its pool cannot cover halts the frame.
# The halt consumes the frame's execution gas and charges no state gas.
@pytest.mark.parametrize(
    "execution, state_gas",
    [
        (SET_DELEGATE_EXECUTION - 1, SET_DELEGATE_STATE),
        (SET_DELEGATE_EXECUTION, SET_DELEGATE_STATE - 1),
    ],
    ids=["execution", "state"],
)
def test_set_delegate_halts_one_gas_short(execution: int, state_gas: int) -> None:
    entry = _set_delegate(SET_TO_DELEGATE, execution=execution, state=state_gas)
    result = run(frame_tx([entry]), state())
    receipts = [*APPROVED, FrameReceipt(0, execution, 0)]
    assert frame_receipts(result) == receipts
    assert result.gas_used == _gas_used(_all_frames(entry), receipts)
    assert account_of(result, SENDER).code == b""


# EIP-8141, Default code: the operation needs a SENDER frame on the sender and the selector.
# Otherwise the default code returns as empty code does, and draws no execution gas of its own.
@pytest.mark.parametrize(
    "entry",
    [
        _set_delegate(SET_TO_DELEGATE, mode=Mode.DEFAULT, target=SENDER),
        _set_delegate(b""),
        _set_delegate(b"\xff" + DELEGATE),
        _set_delegate(bytes.fromhex("ca5eb5e1") + DELEGATE),
    ],
    ids=["default-mode", "empty-data", "other-selector", "old-selector"],
)
def test_set_delegate_needs_a_sender_frame_and_the_selector(entry: list[Item]) -> None:
    result = run(frame_tx([entry]), state())
    assert frame_receipts(result) == [*APPROVED, FrameReceipt(1, SENDER_ACCESS, 0)]
    assert account_of(result, SENDER).code == b""


def test_set_delegate_needs_the_sender_as_target() -> None:
    # EIP-8141, Default code: the resolved target must be the sender.
    entry = _set_delegate(SET_TO_DELEGATE, target=OTHER, execution=10_000)
    result = run(frame_tx([entry]), state())
    assert [receipt.status for receipt in frame_receipts(result)] == [1, 1, 1]
    assert account_of(result, SENDER).code == b""
    assert not has_account(result, OTHER)


def test_set_delegate_charges_a_new_sender_account() -> None:
    # EIP-8141, Set-delegate operation, step 3: a sender that does not exist pays its creation.
    # Payment is then approved in a later frame.
    paymaster = Account(PAYMASTER, APPROVE_PAYMENT_CODE, 10**18)
    pre = state(paymaster, sender=None)
    charged = SET_DELEGATE_STATE + NEW_ACCOUNT_STATE
    frames = [
        _set_delegate(SET_TO_DELEGATE, state=charged),
        frame(Mode.VERIFY, execution=50_000, target=PAYMASTER, flags=APPROVE_PAYMENT),
    ]
    result = run(frame_tx(frames, scope=APPROVE_EXECUTION), pre)
    receipts = frame_receipts(result)
    assert receipts[2] == FrameReceipt(1, SET_DELEGATE_EXECUTION, charged)
    assert [receipt.status for receipt in receipts] == [1, 1, 1, 1]
    assert account_of(result, SENDER).code == DISABLED + DELEGATE


def test_set_delegate_halts_without_the_new_account_charge() -> None:
    # EIP-8141, Set-delegate operation, step 3: one state gas short of both charges halts.
    # EIP-8141, APPROVE Behavior: the sender still does not exist when the paymaster approves.
    # The paymaster's frame has no state gas for its creation, so that VERIFY frame halts.
    # EIP-8141, Behavior: a VERIFY frame that halts makes the transaction invalid.
    paymaster = Account(PAYMASTER, APPROVE_PAYMENT_CODE, 10**18)
    pre = state(paymaster, sender=None)
    frames = [
        _set_delegate(SET_TO_DELEGATE, state=SET_DELEGATE_STATE + NEW_ACCOUNT_STATE - 1),
        frame(Mode.VERIFY, execution=50_000, target=PAYMASTER, flags=APPROVE_PAYMENT),
    ]
    message = "frameExecution (EthLib.Execution.FrameTransactions.FrameInvalidity.verifyFailed 3)"
    with raises(transactions.TransactionError, message):
        run(frame_tx(frames, scope=APPROVE_EXECUTION), pre)


def test_next_frame_runs_the_delegate() -> None:
    # EIP-8141, Set-delegate operation: the next frame already runs the code of the delegate.
    # The delegate's code: PUSH1 1, PUSH1 0, SSTORE, STOP.
    pre = state(Account(DELEGATE, bytes.fromhex("600160005500")))
    frames = [
        _set_delegate(SET_TO_DELEGATE),
        frame(Mode.SENDER, execution=100_000, state=1_000_000),
    ]
    result = run(frame_tx(frames), pre)
    assert [receipt.status for receipt in frame_receipts(result)] == [1, 1, 1, 1]
    sender = account_of(result, SENDER)
    assert (sender.code, sender.storage) == (DISABLED + DELEGATE, {0: 1})


def test_atomic_batch_undoes_the_write() -> None:
    # EIP-7851, SETSELFDELEGATE: the write is undone if its frame's state changes are reverted.
    # EIP-8141, Behavior: the next frame of the batch cannot pay its entry charge and halts.
    # The batch is then unrolled.
    # Its executed frames keep their status and execution gas, with zero state gas.
    frames = [
        _set_delegate(SET_TO_DELEGATE, flags=ATOMIC_BATCH_FLAG),
        frame(Mode.SENDER, execution=SENDER_ACCESS - 1),
    ]
    result = run(frame_tx(frames), state())
    receipts = [
        *APPROVED,
        FrameReceipt(1, SET_DELEGATE_EXECUTION, 0),
        FrameReceipt(0, SENDER_ACCESS - 1, 0),
    ]
    assert frame_receipts(result) == receipts
    assert result.gas_used == _gas_used(_all_frames(*frames), receipts)
    assert account_of(result, SENDER).code == b""


# EIP-8141, Transaction settlement: the execution component is the larger of usage and floor.
# The floor binds only for the long data, whose zero bytes cost 4 gas each on the standard side.
@pytest.mark.parametrize("size", [0, 2_000])
def test_gas_used_takes_the_larger_of_standard_and_floor(size: int) -> None:
    entry = _payload(size)
    frames = _all_frames(entry)
    result = run(frame_tx([entry]), state())
    receipts = [*APPROVED, FrameReceipt(1, SENDER_ACCESS, 0)]
    assert frame_receipts(result) == receipts
    assert result.gas_used == _gas_used(frames, receipts)
    standard = _intrinsic_gas(frames) + sum(receipt.execution for receipt in receipts)
    floor = _calldata_floor_gas(frames)
    assert (floor > standard) == (size > 0)
    assert transactions.intrinsic_gas(FORK, frame_tx([entry])) == _intrinsic_gas(frames)


def test_state_gas_is_paid_beside_the_floor() -> None:
    # EIP-8141, Transaction settlement: `gas_used` is the floor plus the state gas.
    # EIP-8141, Calldata floor and payment: state gas never absorbs into the floor.
    # The payload comes first, since after the write a frame on the sender runs the delegate.
    body = [_payload(2_000), _set_delegate(SET_TO_DELEGATE)]
    frames = _all_frames(*body)
    result = run(frame_tx(body), state())
    receipts = [
        *APPROVED,
        FrameReceipt(1, SENDER_ACCESS, 0),
        FrameReceipt(1, SET_DELEGATE_EXECUTION, SET_DELEGATE_STATE),
    ]
    assert frame_receipts(result) == receipts
    assert result.gas_used == _calldata_floor_gas(frames) + SET_DELEGATE_STATE
    assert result.gas_used == _gas_used(frames, receipts)


def test_floor_prices_the_target_of_a_frame() -> None:
    # EIP-8141, Floor over frames: the floor covers every byte of a frame, not only its data.
    # An explicit target adds 20 bytes to the frame, and resolves to the same account.
    implicit = run(frame_tx([_payload(2_000)]), state())
    explicit = run(frame_tx([_payload(2_000, target=SENDER)]), state())
    assert explicit.gas_used - implicit.gas_used == 20 * FLOOR_GAS_PER_BYTE


# A contract proof and a non-proof call to a protocol verifier both pay 64 gas per byte.
# Their data looks like a long proof, so the floor binds and a wrong discount changes the bill.
@pytest.mark.parametrize("contract_proof", [True, False])
def test_floor_requires_both_proof_mode_and_protocol_target(contract_proof: bool) -> None:
    data = claim(OTHER.rjust(32, b"\0")) + bytes(2_000)
    if contract_proof:
        # The address 0x81a2, assigned to no verifier, holds STOP and so accepts any claim.
        verifier = (0x81A2).to_bytes(20, "big")
        entry = frame(Mode.PROOF, execution=3_000, target=verifier, data=data)
        raw = frame_tx([], proofs=[entry])
        pre = state(Account(verifier, b"\0"))
    else:
        entry = frame(Mode.DEFAULT, execution=3_000, target=SECP256K1_VERIFIER, data=data)
        raw = frame_tx([entry])
        pre = state()
    result = run(raw, pre)
    # Only the 65-byte signature in the sender's proof frame gets the lower rate.
    encoded = sum(len(rlp.encode(f)) for f in _all_frames(entry))
    expected = 9_000 + 64 * (encoded - 65) + 48 * 65
    assert result.gas_used == expected
    assert account_of(result, SENDER).balance == 10**18 - 2 * expected


def _payload_with_content(content: int) -> list[Item]:
    """A payload frame sized so that all frames of the transaction encode to `content` bytes."""
    left = content - sum(len(rlp.encode(entry)) for entry in approving_frames())
    # The data takes the bytes left, less the few that the frame's fields and headers take.
    size = left
    while len(rlp.encode(_payload(size))) > left:
        size -= 1
    entry = _payload(size)
    assert len(rlp.encode(entry)) == left
    return entry


# The sender's secp256k1 proof takes 65 bytes at 48 gas each.
# The remaining budget buys frame bytes at 64 gas each.
MOST_CONTENT: Final = (
    65
    + (TX_MAX_GAS_LIMIT - FRAME_TX_INTRINSIC_COST - 65 * PROOF_FLOOR_GAS_PER_BYTE)
    // FLOOR_GAS_PER_BYTE
)


def test_floor_below_the_transaction_cap_is_valid() -> None:
    # EIP-8141, Constraints: the floor must not exceed TX_MAX_GAS_LIMIT.
    assert MOST_CONTENT == 262_019
    entry = _payload_with_content(MOST_CONTENT)
    assert _calldata_floor_gas(_all_frames(entry)) == 16_777_176
    checked = transactions.check(FORK, CHAIN_ID, frame_tx([entry]))
    assert checked == (SENDER, _intrinsic_gas(_all_frames(entry)))


def test_floor_above_the_transaction_cap_is_invalid() -> None:
    # EIP-8141, Constraints: one more byte puts the floor above the cap.
    entry = _payload_with_content(MOST_CONTENT + 1)
    floor = _calldata_floor_gas(_all_frames(entry))
    assert floor == TX_MAX_GAS_LIMIT + 24
    message = f"frame (EthLib.Execution.FrameTransactions.FrameError.gasLimitExceeded {floor})"
    with raises(transactions.TransactionError, message):
        transactions.check(FORK, CHAIN_ID, frame_tx([entry]))


# EIP-8141, Fee budget: the fee must cover `max_gas` at the base fee of 1 wei.
# With no state limits, `max_gas` is the floor, above the standard gas limit.
# With a state limit, it is the floor plus that limit.
@pytest.mark.parametrize("with_state", [False, True])
def test_max_fee_covers_the_floor_and_the_state(with_state: bool) -> None:
    # The payload comes first, since after the write a frame on the sender runs the delegate.
    body = [_payload(2_000)]
    if with_state:
        body.append(_set_delegate(SET_TO_DELEGATE))
    frames = _all_frames(*body)
    required = _max_gas(frames)
    states = SET_DELEGATE_STATE if with_state else 0
    assert required == _calldata_floor_gas(frames) + states
    assert run(frame_tx(body, max_fee=required), state()).gas_used == required
    message = f"frameFee {{ maxFee := {required - 1}, required := {required} }}"
    with raises(transactions.TransactionError, message):
        run(frame_tx(body, max_fee=required - 1), state())
