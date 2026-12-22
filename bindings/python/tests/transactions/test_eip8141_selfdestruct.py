"""SENDALL in frame transactions and at the Hegotá fork boundary."""

# EIP-4758, Specification and Backwards Compatibility. EIP-8141, Behavior and Receipt Encoding.
# EIP-7708, ETH transfer logs. EIP-8037, Gas accounting for new accounts. EIP-8038, SELFDESTRUCT.
# EIP-2780, Specification. EIP-150, Specification.
# EIP-6780, Specification. EIP-1014, Specification. EIP-214, Specification.
# Repository: ethereum/EIPs
# Commit: 255a0b123e449404e1fa8c732cd14a5afda3ca2b

from typing import Final

import pytest

from ethlib.cryptography.keccak import keccak256
from ethlib.execution import transactions
from ethlib.serialization import rlp
from ethlib.serialization.rlp import Item
from frame_transactions import (
    APPROVE_EXECUTION,
    APPROVE_PAYMENT,
    ATOMIC_BATCH_FLAG,
    SECP256K1_VERIFIER,
    Mode,
    frame,
    int_bytes,
)
from json_values import as_object, parse
from raising import raises
from rlp_items import as_list

from .hegota import (
    _ENV,
    FORK,
    Account,
    AccountAfter,
    FrameReceipt,
    account_of,
    call,
    frame_receipts,
    frame_tx,
    has_account,
    run,
    state,
    word,
)
from .test_amsterdam import CHAIN_ID, SENDER, _fee_market

DESTRUCTOR: Final = b"\x33" * 20
CALLER: Final = b"\x44" * 20
BENEFICIARY: Final = b"\x55" * 20
BALANCE: Final = 5

# PUSH20 BENEFICIARY, then SELFDESTRUCT before Hegotá and SENDALL from Hegotá.
SELFDESTRUCT_CODE: Final = b"\x73" + BENEFICIARY + b"\xff"

# The gas that the caller forwards to the destructor.
FORWARDED: Final = 60_000

# The opcodes of the three calls that the caller makes.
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


def _transfer(source: bytes, target: bytes, amount: int) -> list[Item]:
    """The complete transfer log of EIP-7708."""
    topic = bytes.fromhex("ddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef")
    return [
        bytes.fromhex("ff" * 19 + "fe"),
        [topic, word(source), word(target)],
        amount.to_bytes(32, "big"),
    ]


def _check_logs(result: transactions.Run, logs: list[Item]) -> None:
    """Check the last frame's logs and the hash of all logs in the transaction."""
    assert as_list(rlp.decode(result.receipt[1:]), 2, -1, 2) == logs
    assert result.logs_hash == keccak256(rlp.encode(logs))


# A cold target costs 3,000 at frame entry, PUSH32 costs 3 and SENDALL costs 5,000.
# A cold beneficiary adds 3,000 even for a transfer of zero.
# Creating its account adds 9,000 execution gas and 183,600 state gas.
@pytest.mark.parametrize(
    ("target", "balance", "previous", "execution", "pool", "expected"),
    [
        (BENEFICIARY, 5, 1, 11_003, 0, FrameReceipt(1, 11_003, 0)),
        (BENEFICIARY, 5, 1, 11_002, 0, FrameReceipt(0, 11_002, 0)),
        (BENEFICIARY, 5, 0, 20_003, 183_600, FrameReceipt(1, 20_003, 183_600)),
        (BENEFICIARY, 5, 0, 80_000, 183_599, FrameReceipt(0, 80_000, 0)),
        (BENEFICIARY, 5, 0, 20_002, 183_600, FrameReceipt(0, 20_002, 0)),
        (BENEFICIARY, 0, 0, 50_000, 0, FrameReceipt(1, 11_003, 0)),
        (DESTRUCTOR, 5, 0, 50_000, 0, FrameReceipt(1, 8_003, 0)),
        # The identity precompile is warm and the verifier is cold. Neither runs.
        ((4).to_bytes(20, "big"), 5, 0, 50_000, 183_600, FrameReceipt(1, 17_003, 183_600)),
        (SECP256K1_VERIFIER, 5, 0, 50_000, 183_600, FrameReceipt(1, 20_003, 183_600)),
    ],
)
def test_sendall_frame(
    target: bytes, balance: int, previous: int, execution: int, pool: int, expected: FrameReceipt
) -> None:
    # The beneficiary occupies the low 160 bits. The INVALID after SENDALL must never run.
    code = b"\x7f" + b"\xff" * 12 + target + b"\xff\xfe"
    extra = [Account(target, balance=previous)] if previous else []
    pre = state(Account(DESTRUCTOR, code, balance), *extra)
    entry = frame(Mode.SENDER, execution=execution, state=pool, target=DESTRUCTOR)
    result = run(frame_tx([entry]), pre)
    assert frame_receipts(result)[-1] == expected
    sent = balance if expected.status and target != DESTRUCTOR else 0
    assert account_of(result, DESTRUCTOR) == AccountAfter(0, balance - sent, code, {})
    if target != DESTRUCTOR:
        if previous + sent:
            assert account_of(result, target) == AccountAfter(0, previous + sent, b"", {})
        else:
            assert not has_account(result, target)
    _check_logs(result, [_transfer(DESTRUCTOR, target, sent)] if sent else [])


@pytest.mark.parametrize("opcode", [CALL, DELEGATECALL, STATICCALL])
def test_nested_sendall(opcode: int) -> None:
    pre = state(
        Account(DESTRUCTOR, SELFDESTRUCT_CODE, BALANCE),
        Account(CALLER, _caller_code(opcode), 7),
        Account(BENEFICIARY, balance=1),
    )
    entry = frame(Mode.SENDER, execution=200_000, state=1_000_000, target=CALLER)
    result = run(frame_tx([entry]), pre)
    receipt = frame_receipts(result)[-1]
    assert receipt.status == 1
    # A static write fails exceptionally and consumes all the forwarded gas.
    failed = opcode == STATICCALL
    if failed:
        # Entry, six pushes, cold call, the forwarded gas, other steps and two cold writes.
        assert receipt == FrameReceipt(1, 3000 + 18 + 3000 + FORWARDED + 20 + 2 * 12100, 195_840)
    else:
        assert receipt.execution < FORWARDED
    assert account_of(result, CALLER).storage == {0: 1 if failed else 2, 1: 1}
    # DELEGATECALL executes in the caller's account and transfers its balance.
    source = CALLER if opcode == DELEGATECALL else DESTRUCTOR
    assert account_of(result, CALLER).balance == (0 if opcode == DELEGATECALL else 7)
    assert account_of(result, DESTRUCTOR).balance == (0 if opcode == CALL else BALANCE)
    sent = 0 if failed else (7 if source == CALLER else BALANCE)
    assert account_of(result, BENEFICIARY).balance == 1 + sent
    _check_logs(result, [_transfer(source, BENEFICIARY, sent)] if sent else [])


def test_sendall_in_verify_invalidates_transaction() -> None:
    pre = state(Account(DESTRUCTOR, SELFDESTRUCT_CODE, BALANCE), Account(BENEFICIARY, balance=1))
    entry = frame(Mode.VERIFY, execution=50_000, target=DESTRUCTOR, flags=APPROVE_PAYMENT)
    message = "frameExecution (EthLib.Execution.FrameTransactions.FrameInvalidity.verifyFailed 2)"
    with raises(transactions.TransactionError, message):
        run(frame_tx([entry], scope=APPROVE_EXECUTION), pre)


def test_atomic_batch_undoes_sendall() -> None:
    # The second frame cannot pay for entry, so both frames lose their writes and logs.
    frames = [
        frame(
            Mode.SENDER, execution=20_003, state=183_600, target=DESTRUCTOR, flags=ATOMIC_BATCH_FLAG
        ),
        frame(Mode.SENDER, execution=1),
    ]
    result = run(frame_tx(frames), state(Account(DESTRUCTOR, SELFDESTRUCT_CODE, BALANCE)))
    assert frame_receipts(result)[-2:] == [FrameReceipt(1, 20_003, 0), FrameReceipt(0, 1, 0)]
    assert account_of(result, DESTRUCTOR).balance == BALANCE
    assert not has_account(result, BENEFICIARY)
    assert as_list(rlp.decode(result.receipt[1:]), 2, -2, 2) == []
    _check_logs(result, [])


def test_sendall_in_an_ordinary_transaction() -> None:
    # An ordinary type 2 transaction also sends the entire balance.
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


@pytest.mark.parametrize(
    ("fork", "name"),
    [("glamsterdam", "SELFDESTRUCT"), (FORK, "SENDALL"), ("provisional", "SENDALL")],
)
def test_trace_at_fork(fork: str, name: str) -> None:
    pre = state(Account(DESTRUCTOR, SELFDESTRUCT_CODE, BALANCE), Account(BENEFICIARY, balance=1))
    tx = call(DESTRUCTOR, gas=100_000)
    lines = transactions.trace_eip3155(fork, CHAIN_ID, tx, pre, _ENV)
    step = as_object(parse(lines[1]))
    assert (step["op"], step["opName"], step["gasCost"], step["refund"]) == (
        0xFF,
        name,
        "0x1f40",
        0,
    )
    # No refund at settlement. Charge entry, PUSH20 and the cold beneficiary transfer.
    summary = as_object(parse(lines[-1]))
    assert summary["pass"] is True
    assert summary["gasUsed"] == hex(15_000 + 3 + 5_000 + 3_000)


@pytest.mark.parametrize("fork", ["glamsterdam", FORK])
def test_sendall_in_initcode(fork: str) -> None:
    # Write 42 to slot 0, then send the endowment before returning any code.
    initcode = bytes.fromhex("602a5f55") + SELFDESTRUCT_CODE
    tx = _fee_market(b"", value=BALANCE, data=initcode)
    pre = state(Account(BENEFICIARY, balance=1))
    result = transactions.run(fork, CHAIN_ID, tx, pre, _ENV)
    assert result.succeeded is True
    assert account_of(result, BENEFICIARY).balance == 1 + BALANCE
    created = keccak256(rlp.encode([SENDER, b""]))[-20:]
    if fork == "glamsterdam":
        assert not has_account(result, created)
    else:
        assert account_of(result, created) == AccountAfter(1, 0, b"", {0: 42})


def _post_state(result: transactions.Run) -> bytes:
    """Encode every account after the first transaction for the next one."""
    entries: list[Item] = [
        [address, int_bytes(nonce), int_bytes(balance), code, [[k, int_bytes(v)] for k, v in slots]]
        for address, nonce, balance, code, slots in result.accounts
    ]
    return rlp.encode(entries)


@pytest.mark.parametrize("fork", ["glamsterdam", FORK])
def test_create2_after_sendall(fork: str) -> None:
    # The initcode stores 42 in slot 0, copies the 22-byte runtime code from byte 13 and returns it.
    initcode = bytes.fromhex("602a5f55 601680600d5f39 5ff3") + SELFDESTRUCT_CODE
    created = keccak256(b"\xff" + CALLER + bytes(32) + keccak256(initcode))[-20:]
    factory = (
        bytes.fromhex(
            # Copy the 35 bytes of initcode from byte 24 and push the five zero arguments for CALL.
            "6023 6018 5f39 5f5f5f5f5f"
            # CREATE2 with salt 0 and value 5. Save its result in slot 0, then call that address.
            "5f60235f6005f5 805f55 5af100"
        )
        + initcode
    )
    pre = state(Account(CALLER, factory, 10), Account(BENEFICIARY, balance=1))
    first = transactions.run(fork, CHAIN_ID, call(CALLER, gas=2_000_000), pre, _ENV)
    assert first.succeeded is True
    assert account_of(first, CALLER).storage == {0: int.from_bytes(created, "big")}
    assert account_of(first, BENEFICIARY).balance == 6
    # Repeating CREATE2 at the same address in a later transaction distinguishes the two rules.
    tx = _fee_market(CALLER, gas=2_000_000, nonce=1)
    second = transactions.run(fork, CHAIN_ID, tx, _post_state(first), _ENV)
    assert second.succeeded is True
    if fork == "glamsterdam":
        assert not has_account(first, created)
        assert account_of(second, CALLER).storage == {0: int.from_bytes(created, "big")}
        assert account_of(second, BENEFICIARY).balance == 11
    else:
        kept = AccountAfter(1, 0, SELFDESTRUCT_CODE, {0: 42})
        assert account_of(first, created) == kept
        assert account_of(second, created) == kept
        # The collision returns zero and spends no endowment.
        assert account_of(second, CALLER).storage == {}
        assert account_of(second, CALLER).balance == 5
        assert account_of(second, BENEFICIARY).balance == 6
