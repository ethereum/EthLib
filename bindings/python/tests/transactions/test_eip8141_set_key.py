"""EIP-8141 set-key frames at Hegotá."""

# EIP-8141, Default code, Account key and Set-key operation.
# EIP-8037, New parameters. EIP-8038, Parameters. EIP-2200, Specification.
# Repository: ethereum/EIPs
# Commit: 255a0b123e449404e1fa8c732cd14a5afda3ca2b

import pytest

from ethlib.execution import transactions
from ethlib.serialization import rlp
from ethlib.serialization.rlp import Item
from frame_transactions import (
    APPROVE_EXECUTION,
    APPROVE_PAYMENT,
    ATOMIC_BATCH_FLAG,
    SECP256K1_VERIFIER,
    Mode,
    claim,
    frame,
)
from rlp_items import as_list

from . import test_eip8141 as basic, test_eip8141_keyed as keyed
from .hegota import (
    DELEGATE,
    DISABLED,
    SENDER,
    Account,
    account_of,
    frame_receipts,
    frame_tx,
    run,
    state,
    word,
)


def _logs(result: transactions.Run) -> Item:
    return as_list(rlp.decode(result.receipt[1:]), 2, -1, 2)


def _proof(key: bytes, width: int = 32) -> list[Item]:
    return frame(
        Mode.PROOF, target=keyed.VERIFIER, execution=10000, data=claim(key, bytes(width)) + b"\xab"
    )


def _set(key: bytes, execution: int = 70000, pool: int = 400000, flags: int = 0) -> list[Item]:
    return frame(
        Mode.SENDER,
        execution=execution,
        state=pool,
        flags=flags,
        data=b"\x01" + keyed.VERIFIER + key,
    )


def _words(key: bytes) -> dict[int, int]:
    packed = keyed.VERIFIER + bytes([len(key)]) + key
    return {
        keyed.KEY_SLOT + i // 32: int.from_bytes(packed[i : i + 32].ljust(32, b"\0"), "big")
        for i in range(0, len(packed), 32)
    }


@pytest.mark.parametrize("k", [32, 43, 44, 64])
@pytest.mark.parametrize("width", [32, 40])
def test_set_key_first_install(k: int, width: int) -> None:
    """A funded sender proves its existing and proposed keys, then installs the indicator."""
    key = bytes(range(1, k + 1))
    pre = state(Account(keyed.VERIFIER, b"\x00"))
    # Charge 100 for entry, 9000 for the indicator and 12100 for each cold zero slot.
    # At 1530 per byte, reserve 23 bytes for the indicator and 64 for each new slot.
    cost, pool = (33300, 231030) if k <= 43 else (45400, 328950)
    tx = frame_tx([_set(key, cost, pool)], proofs=[_proof(key, width)])
    result = run(tx, pre)
    assert frame_receipts(result)[-1] == (1, cost, pool)
    account = account_of(result, SENDER)
    assert (account.nonce, account.code, account.storage) == (1, keyed.KEYED, _words(key))
    assert _logs(result) == []


@pytest.mark.parametrize(
    ("before", "after", "cost", "pool"),
    [(43, 43, 20500, 0), (43, 44, 32600, 97920), (44, 43, 20600, 0), (64, 64, 30700, 0)],
)
def test_set_key_rotation(before: int, after: int, cost: int, pool: int) -> None:
    """The original words are warm after VERIFY, and a short replacement leaves slot 2 intact."""
    # Entry costs 100. Each old word costs 100 to read and 10100 to replace.
    # Growing past 43 bytes adds one cold slot. Shrinking skips its write.
    old, new = b"a" * before, b"b" * after
    tx = keyed._transaction(_set(new, cost, pool), key=old, extra_proofs=(_proof(new),))
    result = run(tx, keyed._state(old))
    assert frame_receipts(result)[-1] == (1, cost, pool)
    assert account_of(result, SENDER).storage == _words(old) | _words(new)
    assert _logs(result) == []


@pytest.mark.parametrize(("limit", "status", "cost"), [(2700, 0, 2700), (2701, 1, 500)])
def test_set_key_stipend(limit: int, status: int, cost: int) -> None:
    """Each unchanged SSTORE still needs more than 2,300 execution gas before it starts."""
    tx = keyed._transaction(_set(keyed.KEY, limit, 0))
    result = run(tx, keyed._state())
    assert frame_receipts(result)[-1] == (status, cost, 0)
    assert account_of(result, SENDER).storage == _words(keyed.KEY)


@pytest.mark.parametrize(("execution", "pool"), [(33300, 231029), (33299, 231030)])
def test_set_key_rolls_back_partial_writes(execution: int, pool: int) -> None:
    """A short second write must also undo the indicator and the first word."""
    new = bytes(range(1, 33))
    pre = state(Account(keyed.VERIFIER, b"\x00"))
    tx = frame_tx([_set(new, execution, pool)], proofs=[_proof(new)])
    result = run(tx, pre)
    assert frame_receipts(result)[-1] == (0, execution, 0)
    sender = account_of(result, SENDER)
    assert (sender.nonce, sender.code, sender.storage) == (1, b"", {})


@pytest.mark.parametrize("payload", [b"\x01", b"\x01" + bytes(51), b"\x01" + bytes(85)])
def test_set_key_length_before_reads(payload: bytes) -> None:
    """A malformed operation pays only the entry access."""
    tx = keyed._transaction(frame(Mode.SENDER, execution=1200, data=payload))
    assert frame_receipts(run(tx, keyed._state()))[-1] == (0, 100, 0)


def test_set_key_missing_new_claim() -> None:
    """A valid current key alone is insufficient for replacement."""
    new = bytes(range(1, 34))
    result = run(keyed._transaction(_set(new)), keyed._state())
    assert frame_receipts(result)[-1] == (0, 300, 0)
    assert account_of(result, SENDER).storage == _words(keyed.KEY)


def test_set_key_batch() -> None:
    """Undo a first installation and zero its receipt's state gas on a later failure."""
    new = b"k" * 32
    pre = state(Account(keyed.VERIFIER, b"\x00"))
    fail = frame(Mode.SENDER, execution=99)
    tx = frame_tx([_set(new, flags=ATOMIC_BATCH_FLAG), fail], proofs=[_proof(new)])
    result = run(tx, pre)
    assert frame_receipts(result)[-2:] == [(1, 33300, 0), (0, 99, 0)]
    sender = account_of(result, SENDER)
    assert (sender.code, sender.storage) == (b"", {})


def test_set_key_selector_controls() -> None:
    """DEFAULT, another target and an unknown selector keep their existing call behavior."""
    other = b"\x77" * 20
    tx = frame_tx(
        [
            frame(Mode.DEFAULT, execution=900, target=SENDER, data=b"\x01"),
            frame(Mode.SENDER, execution=4000, target=other, data=b"\x01"),
            frame(Mode.SENDER, execution=900, data=b"\x03"),
        ]
    )
    assert frame_receipts(run(tx, state()))[-3:] == [(1, 100, 0), (1, 3000, 0), (1, 100, 0)]


@pytest.mark.parametrize("k", [32, 43, 44, 64])
def test_set_key_before_payment(k: int) -> None:
    """Creating a sponsored sender must pay for existence once, before the payer approves."""
    new = b"n" * k
    pre = state(
        Account(keyed.VERIFIER, b"\x00"),
        Account(basic.PAYMASTER, basic.APPROVE_PAYMENT_CODE, 10**18),
        sender=None,
    )
    # The missing sender costs another 120 * 1530 units of state gas.
    cost, pool = (33300, 414630) if k <= 43 else (45400, 512550)
    payer = frame(Mode.VERIFY, target=basic.PAYMASTER, execution=50000, flags=APPROVE_PAYMENT)
    tx = frame_tx([_set(new, cost, pool), payer], proofs=[_proof(new)], scope=APPROVE_EXECUTION)
    result = run(tx, pre)
    install, payment = frame_receipts(result)[-2:]
    assert install == (1, cost, pool)
    assert (payment.status, payment.state) == (1, 0)
    sender = account_of(result, SENDER)
    assert (sender.nonce, sender.code, sender.storage) == (1, keyed.KEYED, _words(new))


def test_set_key_prior_receipt_refill() -> None:
    """A used zero word returns the state gas to its original paying frame."""
    first, second = b"a" * 64, b"b" * 43 + bytes(21)
    pre = state(Account(keyed.VERIFIER, b"\x00"))
    tx = frame_tx([_set(first), _set(second)], proofs=[_proof(first), _proof(second)])
    result = run(tx, pre)
    assert frame_receipts(result)[-2:] == [(1, 45400, 231030), (1, 700, 0)]
    expected = {k: v for k, v in _words(second).items() if v}
    assert account_of(result, SENDER).storage == expected


def test_set_key_after_wallet_approval() -> None:
    """A wallet approval does not replace a current claim, and a reverted read stays cold."""
    # The wallet approves at VERIFY, then changes its own delegation to the default account.
    wallet = bytes.fromhex("36 6009 57 6003 5f 5f aa 5b 618141 a7")
    sender = keyed._account(
        word(keyed.SPONSOR), verifier=SECP256K1_VERIFIER, code=DISABLED + DELEGATE
    )
    pre = rlp.encode([sender, [DELEGATE, b"", b"", wallet, []]])
    change = frame(Mode.SENDER, execution=20000, data=b"\x01")
    # The normal proof proves the proposed key, but not the current one.
    data = b"\x01" + SECP256K1_VERIFIER + word(SENDER)
    entry = frame(Mode.SENDER, execution=20000, data=data)
    result = run(frame_tx([change, entry, entry]), pre)
    assert frame_receipts(result)[2].status == 1
    assert frame_receipts(result)[3:] == [(0, 4300, 0), (0, 4300, 0)]
    assert account_of(result, SENDER).code == keyed.KEYED


def test_set_key_wrong_verifier() -> None:
    """A proof of the new bytes under a different verifier cannot authorize the write."""
    key = b"k" * 32
    other = b"\x45" * 20
    install = frame(Mode.SENDER, execution=70000, state=400000, data=b"\x01" + other + key)
    tx = keyed._transaction(install, extra_proofs=(_proof(key),))
    result = run(tx, keyed._state())
    assert frame_receipts(result)[-1] == (0, 300, 0)
    assert account_of(result, SENDER).storage == _words(keyed.KEY)


def test_set_key_read_new_key() -> None:
    """The next set-key reads all three warm slots of the newly installed key."""
    new = b"k" * 44
    tx = keyed._transaction(_set(new), _set(new), extra_proofs=(_proof(new),))
    result = run(tx, keyed._state())
    assert frame_receipts(result)[-2:] == [(1, 32600, 97920), (1, 700, 0)]
    assert account_of(result, SENDER).storage == _words(new)


def test_set_key_refunds_a_cleared_word() -> None:
    """Clearing a nonzero original third word reduces the payer's charge."""
    old, new = b"a" * 64, b"b" * 43 + bytes(21)
    tx = keyed._transaction(_set(new, 30700, 0), key=old, extra_proofs=(_proof(new),))
    result = run(tx, keyed._state(old))
    assert frame_receipts(result)[-1] == (1, 30700, 0)
    # EIP-8141, Transaction settlement, and EIP-8038, SSTORE pricing.
    # Intrinsic gas is 9000 + 4 * 475 + 1232 + 948 + 1108.
    # The 11616 refund fits the cap and leaves the charge above the calldata floor.
    assert result.gas_used == 14188 + 20000 + 6400 + 30700 - 11616
    assert account_of(result, SENDER).balance == 10**19 - 2 * 59672
