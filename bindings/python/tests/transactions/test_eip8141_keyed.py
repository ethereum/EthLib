"""Authentication and wallet delegation of keyed accounts under EIP-8141 at Hegotá."""

# EIP-8141, Default code, Account key, Delegation to the default code and Set-delegate operation.
# The charges follow EIP-8038, Parameters.
# Repository: ethereum/EIPs
# Commit: 9d3f9505124460a9c2bfe1b5e3a78b052c1b16c1

from typing import Final

import pytest

from ethlib.execution import transactions
from ethlib.serialization import rlp
from ethlib.serialization.rlp import Item
from frame_transactions import (
    APPROVE_EXECUTION,
    APPROVE_EXECUTION_AND_PAYMENT,
    APPROVE_PAYMENT,
    ATOMIC_BATCH_FLAG,
    FRAME_TX_TYPE,
    LEANSPHINCS_VERIFIER,
    SECP256K1_VERIFIER,
    Mode,
    claim,
    frame,
    int_bytes,
)
from raising import raises
from rlp_items import as_int, as_list

from . import test_eip8141_mixed_signatures as mixed
from .hegota import (
    CHAIN_ID,
    DELEGATE,
    DISABLED,
    ENABLED,
    SENDER,
    Account,
    FrameReceipt,
    account_of,
    frame_receipts,
    frame_tx,
    run,
    state,
    word,
)

DEFAULT_ACCOUNT: Final = (0x8141).to_bytes(20, "big")
KEYED: Final = DISABLED + DEFAULT_ACCOUNT
SET_TO_DELEGATE: Final = b"\x00" + DELEGATE
KEY_SLOT: Final = 0x4CF110AF0614B7ABFDF5BFD60516D2AF6541BC1D8BEA938B4179B8D8C495C500
VERIFIER: Final = b"\x33" * 20
SPONSOR: Final = b"\x44" * 20
KEY: Final = bytes(range(1, 41))
VERIFY_FAILED: Final = (
    "frameExecution (EthLib.Execution.FrameTransactions.FrameInvalidity.verifyFailed 1)"
)


def _account(
    key: bytes,
    *,
    address: bytes = SENDER,
    verifier: bytes = VERIFIER,
    code: bytes = KEYED,
    nonce: int = 0,
) -> list[Item]:
    """A funded account with the verifier, key length and key in consecutive storage slots."""
    data = verifier + bytes([len(key)]) + key
    slots: list[Item] = [
        [
            (KEY_SLOT + offset // 32).to_bytes(32, "big"),
            data[offset : offset + 32].ljust(32, b"\0").lstrip(b"\0"),
        ]
        for offset in range(0, len(data), 32)
    ]
    return [address, int_bytes(nonce), int_bytes(10**19), code, slots]


def _state(key: bytes = KEY, *, code: bytes = KEYED, verifier: bytes = VERIFIER) -> bytes:
    """A STOP verifier accepts any claim, so only the account's own check can reject it."""
    return rlp.encode(
        [_account(key, code=code, verifier=verifier), [VERIFIER, b"", b"", b"\0", []]]
    )


def _transaction(
    *body: list[Item],
    key: bytes = KEY,
    message: bytes = bytes(40),
    execution: int = 50_000,
    scope: int = APPROVE_EXECUTION_AND_PAYMENT,
    data: bytes = b"",
    extra_proofs: tuple[list[Item], ...] = (),
) -> bytes:
    """A claim under the contract verifier, then a VERIFY on the sender and any later frames."""
    proof = frame(Mode.PROOF, execution=10_000, target=VERIFIER, data=claim(key, message) + b"\xab")
    verify = frame(Mode.VERIFY, execution=execution, flags=scope, data=data)
    fields: list[Item] = [
        int_bytes(CHAIN_ID),
        [],
        b"",
        SENDER,
        [proof, *extra_proofs, verify, *body],
        [int_bytes(10**16), b"\x01"],
        [],
    ]
    return bytes([FRAME_TX_TYPE]) + rlp.encode(fields)


# A warm sender costs 100 gas and each cold slot costs 2100.
# After the 21 bytes of verifier and length, two slots hold up to 43 bytes of key.
@pytest.mark.parametrize("length, cost", [(32, 4300), (43, 4300), (44, 6400), (64, 6400)])
@pytest.mark.parametrize("width", [32, 40])
def test_keyed_approval_charges_exactly_the_slots_read(length: int, cost: int, width: int) -> None:
    key = bytes(range(1, length + 1))
    pre = _state(key)
    result = run(_transaction(key=key, message=bytes(width), execution=cost), pre)
    assert frame_receipts(result) == [FrameReceipt(1, 10_000, 0), FrameReceipt(1, cost, 0)]
    sender = account_of(result, SENDER)
    assert (sender.nonce, sender.code, sender.balance) == (1, KEYED, 10**19 - 2 * result.gas_used)
    with raises(transactions.TransactionError, VERIFY_FAILED):
        run(_transaction(key=key, message=bytes(width), execution=cost - 1), pre)


@pytest.mark.parametrize(
    "tx, pre",
    [
        (_transaction(), _state(KEY[:-1] + b"\xff")),
        (_transaction(), _state(verifier=SPONSOR)),
        (_transaction(message=bytes(33)), _state()),
        (_transaction(message=b"\x01" * 40), _state()),
        (_transaction(data=b"\x01"), _state()),
        (_transaction(scope=0), _state()),
        (_transaction(), _state(code=b"")),
    ],
    ids=["last-key-byte", "verifier", "width", "literal", "nonempty-data", "scope", "empty-code"],
)
def test_keyed_approval_needs_the_exact_claim_and_scope(tx: bytes, pre: bytes) -> None:
    with raises(transactions.TransactionError, VERIFY_FAILED):
        run(tx, pre)


@pytest.mark.parametrize("length", [0, 31, 40, 65])
def test_disabled_key_cannot_fall_back_to_the_sender_signature(length: int) -> None:
    # The ordinary sender's signature is valid, but the account uses a different key.
    with raises(transactions.TransactionError, VERIFY_FAILED):
        run(frame_tx([]), _state(b"\x55" * length))


def test_keyed_sponsor_proves_its_own_key() -> None:
    pre = rlp.encode(
        [
            _account(KEY),
            _account(KEY[::-1], address=SPONSOR),
            [VERIFIER, b"", b"", b"\0", []],
        ]
    )
    pay = frame(Mode.VERIFY, target=SPONSOR, flags=APPROVE_PAYMENT, execution=7200)
    # Only the sender's claim is present.
    message = "frameExecution (EthLib.Execution.FrameTransactions.FrameInvalidity.verifyFailed 2)"
    with raises(transactions.TransactionError, message):
        run(_transaction(pay, scope=APPROVE_EXECUTION), pre)
    proof = frame(Mode.PROOF, target=VERIFIER, execution=10_000, data=claim(KEY[::-1]))
    result = run(_transaction(pay, scope=APPROVE_EXECUTION, extra_proofs=(proof,)), pre)
    # Cold sponsor access costs 3000 gas and the sponsor's two slots are cold as well.
    assert frame_receipts(result)[2:] == [FrameReceipt(1, 4300, 0), FrameReceipt(1, 7200, 0)]
    assert account_of(result, SENDER).balance == 10**19
    assert account_of(result, SPONSOR).balance == 10**19 - 2 * result.gas_used


def test_keyed_sender_pays_no_delegation_access() -> None:
    # The first two frames access the keyed sender, then the third calls the reserved address.
    sender = frame(Mode.SENDER, execution=100)
    default = frame(Mode.DEFAULT, execution=100, target=SENDER)
    reserved = frame(Mode.SENDER, execution=3000, target=DEFAULT_ACCOUNT)
    result = run(_transaction(sender, default, reserved), _state())
    assert frame_receipts(result)[2:] == [
        FrameReceipt(1, 100, 0),
        FrameReceipt(1, 100, 0),
        FrameReceipt(1, 3000, 0),
    ]


# EIP-8141, Behavior, gives an active precompile priority over the keyed indicator.
# IDENTITY costs 15 gas for empty input after 100 for warm access (Yellow Paper, Appendix E).
# Repository: ethereum/yellowpaper
# Commit: efc5f9a1f356cba376c978eedb63cb0363c2aa85
@pytest.mark.parametrize("limit, status", [(115, 1), (114, 0)])
def test_precompile_takes_priority_over_the_keyed_indicator(limit: int, status: int) -> None:
    identity = (4).to_bytes(20, "big")
    pre = state(Account(identity, code=KEYED))
    entry = frame(Mode.SENDER, execution=limit, target=identity)
    result = run(frame_tx([entry]), pre)
    assert frame_receipts(result)[2] == FrameReceipt(status, limit, 0)


def test_verify_calls_identity_even_with_a_keyed_indicator() -> None:
    # The sender has already approved. A native verification would reject the empty scope.
    identity = (4).to_bytes(20, "big")
    pre = state(Account(identity, code=KEYED))
    entry = frame(Mode.VERIFY, execution=115, target=identity)
    assert frame_receipts(run(frame_tx([entry]), pre))[2] == FrameReceipt(1, 115, 0)

    # One gas short, IDENTITY fails and the failed VERIFY invalidates the transaction.
    short = frame(Mode.VERIFY, execution=114, target=identity)
    message = "frameExecution (EthLib.Execution.FrameTransactions.FrameInvalidity.verifyFailed 2)"
    with raises(transactions.TransactionError, message):
        run(frame_tx([short]), pre)


def test_enabled_delegation_does_not_authorize_the_stored_key() -> None:
    # With EIP-7702 the call executes empty code at the delegate and never grants approval.
    message = "frameExecution (EthLib.Execution.FrameTransactions.FrameInvalidity.noPayer)"
    with raises(transactions.TransactionError, message):
        run(_transaction(), _state(code=ENABLED + DEFAULT_ACCOUNT))


def test_keyed_account_cannot_be_a_proof_verifier() -> None:
    proof = frame(Mode.PROOF, execution=10_000, target=SENDER, data=claim(KEY))
    message = "frameExecution (EthLib.Execution.FrameTransactions.FrameInvalidity.claimFailed 1)"
    with raises(transactions.TransactionError, message):
        run(frame_tx([], proofs=[proof]), _state())


def test_keyed_account_accepts_the_signed_leansphincs_vector() -> None:
    # Use the exact signed EIP transaction with its 40-byte public key in the sender's storage.
    vector = mixed._vector()
    key = vector.resolved_claims[mixed.LEANSPHINCS_FRAME][2:42]
    pre = _account(key, address=mixed.SENDER, verifier=LEANSPHINCS_VERIFIER, nonce=mixed.NONCE)
    result = run(vector.raw, rlp.encode([pre]))
    assert frame_receipts(result)[2] == FrameReceipt(1, 4300, 0)
    assert account_of(result, mixed.SENDER).nonce == mixed.NONCE + 1


def test_payment_reuses_the_warm_slots_of_execution_approval() -> None:
    # Two cold slots and the warm sender cost 4300 gas on the first approval.
    # Both slots and the sender are warm on the next approval, which costs only 300.
    pay = frame(Mode.VERIFY, target=SENDER, flags=APPROVE_PAYMENT, execution=300)
    tx = _transaction(pay, scope=APPROVE_EXECUTION, execution=4300)
    result = run(tx, _state())
    assert frame_receipts(result)[1:] == [FrameReceipt(1, 4300, 0), FrameReceipt(1, 300, 0)]
    assert account_of(result, SENDER).nonce == 1
    short = frame(Mode.VERIFY, target=SENDER, flags=APPROVE_PAYMENT, execution=299)
    message = "frameExecution (EthLib.Execution.FrameTransactions.FrameInvalidity.verifyFailed 2)"
    with raises(transactions.TransactionError, message):
        run(_transaction(short, scope=APPROVE_EXECUTION), _state())
    # Payment must follow execution approval, and only one payer may approve.
    with raises(transactions.TransactionError, VERIFY_FAILED):
        run(_transaction(scope=APPROVE_PAYMENT), _state())
    repeated = "frameExecution (EthLib.Execution.FrameTransactions.FrameInvalidity.verifyFailed 3)"
    with raises(transactions.TransactionError, repeated):
        run(_transaction(pay, pay, scope=APPROVE_EXECUTION), _state())


@pytest.mark.parametrize("length", [44, 64])
def test_last_key_byte_in_the_third_word_must_match(length: int) -> None:
    key = bytes(range(1, length + 1))
    with raises(transactions.TransactionError, VERIFY_FAILED):
        run(_transaction(key=key), _state(key[:-1] + b"\xff"))


def test_nested_call_follows_the_indicator() -> None:
    # CALL the keyed sender with no value and empty input and output.
    # Its ordinary delegation warms the default account, even though its code is empty.
    caller = b"\x55" * 20
    code = bytes.fromhex("5f5f5f5f5f73") + SENDER + bytes.fromhex("5af100")
    pre = rlp.encode([_account(KEY), [VERIFIER, b"", b"", b"\0", []], [caller, b"", b"", code, []]])
    call = frame(Mode.SENDER, target=caller, execution=20_000)
    probe = frame(Mode.SENDER, target=DEFAULT_ACCOUNT, execution=100)
    receipts = frame_receipts(run(_transaction(call, probe), pre))
    assert receipts[2].status == 1
    assert receipts[3] == FrameReceipt(1, 100, 0)


# EIP-8141, Account key and Set-delegate operation, steps 2 to 5.
# VERIFY leaves the sender and key slots warm, so each access costs 100 gas.
# Replacing the indicator costs 9000 execution gas and no state gas.
@pytest.mark.parametrize(
    "length, slots, target",
    [(43, 2, b""), (44, 3, SENDER)],
    ids=["two-slots-implicit", "three-slots-explicit"],
)
def test_keyed_set_delegate_charges_the_warm_key_and_write(
    length: int, slots: int, target: bytes
) -> None:
    key = bytes(range(1, length + 1))
    pre = _state(key)
    read = 100 + 100 * slots
    cost = read + 9000
    entry = frame(Mode.SENDER, execution=cost, target=target, data=SET_TO_DELEGATE)
    result = run(_transaction(entry, key=key), pre)
    assert frame_receipts(result)[1:] == [
        FrameReceipt(1, 100 + 2100 * slots, 0),
        FrameReceipt(1, cost, 0),
    ]
    sender = account_of(result, SENDER)
    assert (sender.nonce, sender.code) == (1, DISABLED + DELEGATE)
    # EIP-8141, Keyed Accounts, leaves the old key in storage.
    assert sender.storage == {
        as_int(slot, 0): as_int(slot, 1) for slot in as_list(rlp.decode(pre), 0, 4)
    }
    for limit in (read - 1, cost - 1):
        short = frame(Mode.SENDER, execution=limit, target=target, data=SET_TO_DELEGATE)
        failed = run(_transaction(short, key=key), pre)
        assert frame_receipts(failed)[2] == FrameReceipt(0, limit, 0)
        assert account_of(failed, SENDER).code == KEYED


# EIP-8141, Behavior, checks the balance before reading the key, even for a self-transfer.
# APPROVE has already collected the maximum cost from the sender.
@pytest.mark.parametrize(
    "value, receipt, code",
    [(1, FrameReceipt(1, 9300, 0), DISABLED + DELEGATE), (10**19, FrameReceipt(0, 100, 0), KEYED)],
    ids=["self-transfer", "insufficient-balance"],
)
def test_signed_keyed_set_delegate_with_value(
    value: int, receipt: FrameReceipt, code: bytes
) -> None:
    pre = rlp.encode([_account(word(SENDER), verifier=SECP256K1_VERIFIER)])
    entry = frame(Mode.SENDER, execution=20_000, state=100_000, data=SET_TO_DELEGATE)
    entry[4] = int_bytes(value)
    result = run(frame_tx([entry]), pre)
    assert frame_receipts(result)[1:] == [FrameReceipt(1, 4300, 0), receipt]
    # EIP-8141, Receipt Encoding, puts logs last in each frame receipt.
    receipts = as_list(rlp.decode(result.receipt[1:]), 2)
    assert as_list(receipts[-1], 2) == []
    sender = account_of(result, SENDER)
    assert (sender.nonce, sender.code, sender.balance) == (1, code, 10**19 - 2 * result.gas_used)


# EIP-8141, Set-delegate operation, step 1, rejects malformed data before any key read.
# Behavior and Receipt Encoding require a skipped transfer after failure in the batch.
@pytest.mark.parametrize(
    "data, limit, receipt",
    [
        (SET_TO_DELEGATE, 9300, FrameReceipt(1, 9300, 0)),
        (SET_TO_DELEGATE, 9299, FrameReceipt(0, 9299, 0)),
        (b"\x00", 9300, FrameReceipt(0, 100, 0)),
        (SET_TO_DELEGATE[:-1], 9300, FrameReceipt(0, 100, 0)),
        (SET_TO_DELEGATE + b"\0", 9300, FrameReceipt(0, 100, 0)),
        (bytes(21), 9300, FrameReceipt(0, 100, 0)),
        (b"\0" + DEFAULT_ACCOUNT, 9300, FrameReceipt(0, 100, 0)),
    ],
    ids=["valid", "gas", "selector-alone", "short", "long", "zero", "reserved"],
)
def test_keyed_set_delegate_batches_a_transfer(
    data: bytes, limit: int, receipt: FrameReceipt
) -> None:
    sender = _account(word(SENDER), verifier=SECP256K1_VERIFIER)
    payee = b"\x55" * 20
    pre = rlp.encode([sender, [payee, b"", b"\x01", b"", []]])
    entry = frame(Mode.SENDER, execution=limit, flags=ATOMIC_BATCH_FLAG, data=data)
    transfer = frame(Mode.SENDER, execution=3000, target=payee)
    transfer[4] = b"\x01"
    result = run(frame_tx([entry, transfer]), pre)
    payment = FrameReceipt(1, 3000, 0) if receipt.status else FrameReceipt(2, 0, 0)
    assert frame_receipts(result)[2:] == [receipt, payment]
    assert account_of(result, payee).balance == (2 if receipt.status else 1)
    assert account_of(result, SENDER).code == (DISABLED + DELEGATE if receipt.status else KEYED)


@pytest.mark.parametrize(
    "flags, code", [(0, DISABLED + DELEGATE), (ATOMIC_BATCH_FLAG, KEYED)], ids=["single", "batch"]
)
def test_wallet_revert_undoes_only_a_batched_replacement(flags: int, code: bytes) -> None:
    # EIP-8141, Set-delegate operation, leaves the wallet cold until the next frame.
    # The sender costs 100, the wallet 3000 and PUSH0, PUSH0, REVERT cost 4 (EIP-3855 and EIP-140).
    sender = _account(word(SENDER), verifier=SECP256K1_VERIFIER)
    pre = rlp.encode([sender, [DELEGATE, b"", b"", bytes.fromhex("5f5ffd"), []]])
    entry = frame(Mode.SENDER, execution=9300, flags=flags, data=SET_TO_DELEGATE)
    call = frame(Mode.SENDER, execution=10_000)
    result = run(frame_tx([entry, call]), pre)
    assert frame_receipts(result)[2:] == [FrameReceipt(1, 9300, 0), FrameReceipt(0, 3104, 0)]
    assert account_of(result, SENDER).code == code


def test_set_delegate_checks_the_stored_key_after_wallet_approval() -> None:
    # EIP-8141, Set-delegate in the default code, requires a claim even after wallet approval.
    # The wallet approves both scopes on empty calldata and jumps to byte 9 on nonempty calldata.
    # There it runs SETSELFDELEGATE(DEFAULT_ACCOUNT), leaving the key slots cold.
    wallet = bytes.fromhex("36 6009 57 6003 5f 5f aa 5b 618141 a7")
    sender = _account(word(SPONSOR), verifier=SECP256K1_VERIFIER, code=DISABLED + DELEGATE)
    pre = rlp.encode([sender, [DELEGATE, b"", b"", wallet, []]])
    move = frame(Mode.SENDER, execution=20_000, data=b"\x01")
    entry = frame(Mode.SENDER, execution=20_000, data=SET_TO_DELEGATE)
    result = run(frame_tx([move, entry, entry]), pre)
    # The sender's signature cannot prove the sponsor's key, and a revert undoes the warmth.
    assert frame_receipts(result)[2].status == 1
    assert frame_receipts(result)[3:] == [FrameReceipt(0, 4300, 0)] * 2
    assert account_of(result, SENDER).code == KEYED


def test_keyed_set_delegate_needs_the_mode_target_and_selector() -> None:
    pre = rlp.encode(
        [_account(KEY), _account(KEY, address=SPONSOR), [VERIFIER, b"", b"", b"\0", []]]
    )
    default = frame(Mode.DEFAULT, execution=100, data=SET_TO_DELEGATE)
    other = frame(Mode.SENDER, execution=3000, target=SPONSOR, data=SET_TO_DELEGATE)
    unknown = frame(Mode.SENDER, execution=100, data=b"\xff" + DELEGATE)
    result = run(_transaction(default, other, unknown), pre)
    assert frame_receipts(result)[2:] == [
        FrameReceipt(1, 100, 0),
        FrameReceipt(1, 3000, 0),
        FrameReceipt(1, 100, 0),
    ]
    assert account_of(result, SENDER).code == account_of(result, SPONSOR).code == KEYED
