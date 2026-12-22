"""The native vouch operation of EIP-8141 at Hegotá."""

# EIP-8141, Default code, Account key and Vouch operation.
# EIP-8565, Vouch storage.
# EIP-8151, Modified ecRecover behavior.
# Repository: ethereum/EIPs
# Commit: 255a0b123e449404e1fa8c732cd14a5afda3ca2b

import pytest

from ethlib.serialization import rlp
from ethlib.serialization.rlp import Item
from frame_transactions import (
    ATOMIC_BATCH_FLAG,
    FRAME_TX_TYPE,
    SECP256K1_VERIFIER,
    Mode,
    frame,
    int_bytes,
)
from rlp_items import as_list

from . import test_eip8141_keyed as keyed, test_eip8151 as recovery
from .hegota import (
    DELEGATE,
    DISABLED,
    SENDER,
    FrameReceipt,
    account_of,
    frame_receipts,
    frame_tx,
    run,
    state,
    word,
)


def _vouch(
    limit: int, key: bytes = bytes(32), value: int = 1, *, flags: int = 0, target: bytes = b""
) -> list[Item]:
    """A SENDER frame with the selector and two 32-byte words."""
    return frame(
        Mode.SENDER,
        execution=limit,
        flags=flags,
        target=target,
        data=b"\x02" + key + value.to_bytes(32, "big"),
    )


@pytest.mark.parametrize("payload", [b"\x02", b"\x02" + bytes(63), b"\x02" + bytes(65)])
def test_vouch_length_before_reads(payload: bytes) -> None:
    """A malformed vouch pays only the entry access."""
    tx = keyed._transaction(frame(Mode.SENDER, execution=1200, data=payload))
    assert frame_receipts(run(tx, keyed._state()))[-1] == FrameReceipt(0, 100, 0)


@pytest.mark.parametrize(
    "key_size, limit, status",
    [
        (0, 199, 0),
        (0, 200, 1),
        (43, 199, 0),
        (43, 299, 0),
        (43, 399, 0),
        (43, 400, 1),
        (44, 399, 0),
        (44, 499, 0),
        (44, 500, 1),
    ],
)
def test_vouch_budget(key_size: int, limit: int, status: int) -> None:
    """Entry, each warm key read and the write cost 100 gas each."""
    call = _vouch(limit, target=SENDER)
    if key_size:
        key = b"v" * key_size
        tx, pre = keyed._transaction(call, key=key), keyed._state(key)
    else:
        tx, pre = frame_tx([call]), state()
    result = run(tx, pre)
    assert frame_receipts(result)[-1] == FrameReceipt(status, limit, 0)
    assert as_list(rlp.decode(result.receipt[1:]), 2, -1, 2) == []
    assert account_of(result, SENDER).nonce == 1


@pytest.mark.parametrize(
    "value, receipt", [(1, FrameReceipt(1, 400, 0)), (10**19, FrameReceipt(0, 100, 0))]
)
def test_vouch_checks_self_transfer_before_reading_the_key(
    value: int, receipt: FrameReceipt
) -> None:
    """The sender must cover the transfer after paying for the transaction."""
    entry = _vouch(1000)
    entry[4] = int_bytes(value)
    result = run(keyed._transaction(entry), keyed._state())
    assert frame_receipts(result)[2] == receipt
    assert account_of(result, SENDER).balance == 10**19 - 2 * result.gas_used


def _probe_tx(*entries: list[Item], nonce: int = 0) -> bytes:
    """A transaction whose sender is the recovered signer, with a STOP verifier."""
    fields = as_list(rlp.decode(keyed._transaction(*entries)[1:]))
    fields[2] = int_bytes(nonce)
    fields[3] = recovery.SIGNER
    return bytes([FRAME_TX_TYPE]) + rlp.encode(fields)


@pytest.mark.parametrize(
    "action", ["keep", "clear", "rollback", "wrong-key", "failed-clear", "expire"]
)
def test_vouch_later_recovery(action: str) -> None:
    """A later call to ECRECOVER sees the sender's vouch under the exact signature hash."""
    data = recovery._input(b"pq native vouch")
    slot = recovery._vouch_slot(data)
    signer = recovery.SIGNER
    probe = recovery.PROGRAM
    pre = rlp.encode(
        [
            keyed._account(keyed.KEY, address=signer),
            [keyed.VERIFIER, b"", b"", b"\x00", []],
            [probe, b"", b"", recovery._program([(data, recovery.AMPLE)], None), []],
        ]
    )
    flags = ATOMIC_BATCH_FLAG if action == "rollback" else 0
    entries = [_vouch(400, bytes(32) if action == "wrong-key" else slot, 2**255, flags=flags)]
    if action == "clear":
        entries.append(_vouch(400, slot, 0))
    if action == "failed-clear":
        entries.append(_vouch(399, slot, 0))
    if action == "rollback":
        entries.append(frame(Mode.SENDER, execution=99))
    observe = frame(Mode.SENDER, target=probe, execution=300_000, state=500_000)
    if action == "expire":
        first = run(_probe_tx(*entries), pre)
        assert frame_receipts(first)[2] == FrameReceipt(1, 400, 0)
        # Carry all accounts and persistent storage into a new transaction.
        accounts: list[Item] = [
            [at, int_bytes(nonce), int_bytes(balance), code, [[k, int_bytes(v)] for k, v in slots]]
            for at, nonce, balance, code, slots in first.accounts
        ]
        result = run(_probe_tx(observe, nonce=1), rlp.encode(accounts))
        assert frame_receipts(result)[2].status == 1
        assert recovery._results(result, probe, 1) == [recovery.EMPTY]
        return
    result = run(_probe_tx(*entries, observe), pre)
    receipts = frame_receipts(result)
    assert receipts[-1].status == 1
    kept = action in ("keep", "failed-clear")
    expected = recovery.SIGNER_RECOVERED if kept else recovery.EMPTY
    assert recovery._results(result, probe, 1) == [expected]
    assert receipts[2] == FrameReceipt(1, 400, 0)
    if action == "clear":
        assert receipts[3] == FrameReceipt(1, 400, 0)
    if action == "failed-clear":
        assert receipts[3] == FrameReceipt(0, 399, 0)
    if action == "rollback":
        assert receipts[3] == FrameReceipt(0, 99, 0)


def test_vouch_selector_controls() -> None:
    """DEFAULT, another target and an unknown selector keep their existing call behavior."""
    tx = frame_tx(
        [
            frame(Mode.DEFAULT, execution=900, target=SENDER, data=b"\x02"),
            frame(Mode.SENDER, execution=4000, target=b"\x77" * 20, data=b"\x02"),
            frame(Mode.SENDER, execution=900, data=b"\x03"),
        ]
    )
    assert frame_receipts(run(tx, state()))[-3:] == [
        FrameReceipt(1, 100, 0),
        FrameReceipt(1, 3000, 0),
        FrameReceipt(1, 100, 0),
    ]


@pytest.mark.parametrize(
    "stored, budget",
    [
        ("matching", 20_000),
        ("different", 20_000),
        ("missing", 20_000),
        ("different", 4399),
        ("missing", 4399),
    ],
)
def test_vouch_checks_live_key_after_wallet_approval(stored: str, budget: int) -> None:
    """Only a successful key check warms its paid slots for the next frame."""
    # The wallet approves at VERIFY, then changes its own delegation to the default account.
    wallet = bytes.fromhex("36 6009 57 6003 5f 5f aa 5b 618141 a7")
    current = word(SENDER if stored == "matching" else keyed.SPONSOR)
    sender = keyed._account(current, verifier=SECP256K1_VERIFIER, code=DISABLED + DELEGATE)
    if stored == "missing":
        sender[4] = []
    pre = rlp.encode([sender, [DELEGATE, b"", b"", wallet, []]])
    change = frame(Mode.SENDER, execution=20_000, data=b"\x01")
    # With 4399 gas a wrong key still reverts before the write can run out of gas.
    entry = _vouch(budget)
    result = run(frame_tx([change, entry, entry]), pre)
    assert frame_receipts(result)[2].status == 1
    if stored == "matching":
        assert frame_receipts(result)[3:] == [FrameReceipt(1, 4400, 0), FrameReceipt(1, 400, 0)]
    else:
        assert frame_receipts(result)[3:] == [FrameReceipt(0, 4300, 0)] * 2
    assert account_of(result, SENDER).code == keyed.KEYED
