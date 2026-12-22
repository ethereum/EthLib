"""The mixed signature vector of EIP-8141: a secp256k1 and a leanSPHINCS proof frame."""

# The vector and the rule come from EIP-8141, Protocol Verifiers and Test Cases.
# Repository: ethereum/EIPs
# Commit: 9d3f9505124460a9c2bfe1b5e3a78b052c1b16c1

from collections.abc import Callable
from functools import cache
from pathlib import Path
from typing import Final, NamedTuple

import pytest

import rlp_items
from ethlib.cryptography import leansphincs
from ethlib.execution import transactions
from ethlib.execution.network import wire_hash
from ethlib.serialization import rlp
from frame_transactions import FRAME_TX_TYPE, Mode, claim_length, int_bytes, signature_hash_40
from json_values import as_list, as_str, load
from raising import raises

from .hegota import FORK, FrameReceipt, account_of, frame_receipts

VECTOR: Final = (
    Path(__file__).resolve().parent / "eip8141_mixed_signatures" / "mixed_signatures.json"
)

# The vector's chain, sender and nonce; its frames are secp256k1, leanSPHINCS, VERIFY and SENDER.
CHAIN_ID: Final = 1
SENDER: Final = b"\x11" * 20
NONCE: Final = 7
SECP256K1_FRAME: Final = 0
LEANSPHINCS_FRAME: Final = 1

# The EIP says the sender needs code that accepts these keys, not default code.
# PUSH1 3, PUSH1 0, PUSH1 0, APPROVE: the sender approves execution and payment.
APPROVE_CODE: Final = bytes.fromhex("6003 6000 6000 aa")

# The block of each run, as `hegota.py` builds it: base fee 1 wei, gas limit 30000000.
_ENV: Final = rlp.encode(
    [bytes(20), int_bytes(30_000_000), b"\x01", b"\x01", b"", b"\x01", bytes(32), b"", [], b""]
)


class Vector(NamedTuple):
    """The fields of the vector that the tests read."""

    raw: bytes
    sig_hash: bytes
    wide_sig_hash: bytes
    tx_hash: bytes
    payload_hash: bytes
    resolved_claims: list[bytes]


def _bytes(text: str) -> bytes:
    return bytes.fromhex(text.removeprefix("0x"))


@cache
def _vector() -> Vector:
    entry = load(VECTOR)
    return Vector(
        raw=_bytes(as_str(entry, "rawTransaction")),
        sig_hash=_bytes(as_str(entry, "sigHash")),
        wide_sig_hash=_bytes(as_str(entry, "wideSigHash")),
        tx_hash=_bytes(as_str(entry, "txHash")),
        payload_hash=_bytes(as_str(entry, "payloadHash")),
        resolved_claims=[_bytes(as_str(c)) for c in as_list(entry, "resolvedClaims")],
    )


def _fields(raw: bytes) -> list[rlp.Item]:
    """The fields of a typed frame transaction."""
    return rlp_items.as_list(rlp.decode(raw[1:]))


def _frame_data(raw: bytes, index: int) -> bytes:
    """The data of the frame at `index`."""
    return rlp_items.as_bytes(_fields(raw), 4, index, 5)


def _with_frame_data(raw: bytes, index: int, data: bytes) -> bytes:
    """The transaction with the data of the frame at `index` replaced."""
    fields = _fields(raw)
    rlp_items.as_list(fields, 4, index)[5] = data
    return bytes([FRAME_TX_TYPE]) + rlp.encode(fields)


def _run(raw: bytes, code: bytes = APPROVE_CODE, *, fork: str = FORK) -> transactions.Run:
    """Run the transaction with a funded sender of this code, at its nonce."""
    sender: list[rlp.Item] = [SENDER, int_bytes(NONCE), int_bytes(10**19), code, []]
    return transactions.run(fork, CHAIN_ID, raw, rlp.encode([sender]), _ENV)


def test_signature_and_transaction_hashes() -> None:
    vector = _vector()
    assert signature_hash_40(_fields(vector.raw)) == vector.wide_sig_hash
    assert vector.wide_sig_hash[:32] == vector.sig_hash
    assert transactions.tx_hash(FORK, vector.raw) == vector.tx_hash == vector.sig_hash
    assert wire_hash(FORK, rlp.encode(vector.raw)) == vector.payload_hash


def test_leansphincs_claim_resolves_to_the_40_byte_hash() -> None:
    vector = _vector()
    data = _frame_data(vector.raw, LEANSPHINCS_FRAME)
    end = claim_length(data)
    # The claim is `[40, 40] || key || 40 zero bytes`, then the 6772-byte signature.
    assert (data[0], data[1], end, len(data)) == (40, 40, 82, 6854)
    assert data[42:82] == bytes(40)
    resolved = vector.resolved_claims[LEANSPHINCS_FRAME]
    assert resolved == data[:42] + vector.wide_sig_hash
    # EthLib's leanSPHINCS check accepts the signature of the resolved message.
    assert leansphincs.verify(resolved[2:42], resolved[42:82], data[end:])


def test_both_proof_frames_hold() -> None:
    vector = _vector()
    receipts = frame_receipts(_run(vector.raw))
    # EIP-8141, Transaction settlement: a proof frame is charged its whole execution limit.
    # 3000 and 23500 for the verifiers, after the 100 of warm access.
    assert receipts[SECP256K1_FRAME] == FrameReceipt(1, 3_100, 0)
    assert receipts[LEANSPHINCS_FRAME] == FrameReceipt(1, 23_600, 0)
    assert [receipt.status for receipt in receipts] == [1, 1, 1, 1]
    assert [rlp_items.as_int(entry, 0) for entry in rlp_items.as_list(_fields(vector.raw), 4)] == [
        Mode.PROOF,
        Mode.PROOF,
        Mode.VERIFY,
        Mode.SENDER,
    ]


# EIP-8141, Gas Accounting and Transaction settlement, price the signed vector above.
# Repository: ethereum/EIPs
# Commit: fe87cdec84fe63ad65fe6976fb9268d81a1beb0c
@pytest.mark.parametrize("fork", [FORK, "provisional"])
def test_mixed_proof_floor_and_payment(fork: str) -> None:
    raw = _vector().raw
    # The frames list starts with f9 1b b9, so its four frames encode to 7097 bytes in total.
    # The 66- and 82-byte claims, the RLP headers and all other frame fields pay 64 gas per byte.
    proof_bytes = 65 + 6_772
    floor = 9_000 + 64 * (0x1BB9 - proof_bytes) + 48 * proof_bytes
    result = _run(raw, fork=fork)
    assert result.gas_used == floor
    # The base fee is 1 wei and the signed budget covers the full tip of 1 gwei per gas.
    assert account_of(result, SENDER).balance == 10**19 - floor * (1 + 10**9)


def test_proof_claim_must_fit_before_pricing() -> None:
    raw = _vector().raw
    # The 82-byte leanSPHINCS claim is missing one byte of its message.
    truncated = _with_frame_data(raw, LEANSPHINCS_FRAME, _frame_data(raw, LEANSPHINCS_FRAME)[:81])
    message = (
        "frame (EthLib.Execution.FrameTransactions.FrameError.invalidFrame 1 "
        "(EthLib.Execution.FrameTransactions.FrameRule.proofDataLength 81))"
    )
    with raises(transactions.TransactionError, message):
        transactions.check(FORK, CHAIN_ID, truncated)


def test_frame_type_before_hegota() -> None:
    with raises(transactions.TransactionError, "unsupportedType (type := 6)"):
        transactions.check("glamsterdam", CHAIN_ID, _vector().raw)


# The first byte of the signature, and its last.
@pytest.mark.parametrize("position", [82, 6853])
def test_flipped_leansphincs_signature_fails_the_claim(position: int) -> None:
    raw = _vector().raw
    data = bytearray(_frame_data(raw, LEANSPHINCS_FRAME))
    data[position] ^= 0x01
    changed = _with_frame_data(raw, LEANSPHINCS_FRAME, bytes(data))
    assert transactions.tx_hash(FORK, changed) == _vector().tx_hash
    assert wire_hash(FORK, rlp.encode(changed)) != _vector().payload_hash
    message = "frameExecution (EthLib.Execution.FrameTransactions.FrameInvalidity.claimFailed 1)"
    with raises(transactions.TransactionError, message):
        _run(changed)


def _hasclaim_code(query: bytes) -> bytes:
    """Code that approves only when HASCLAIM finds `query` for the leanSPHINCS verifier."""
    # CODECOPY the query, stored after the code at byte 28, to memory 0.
    copy = bytes([0x60, len(query), 0x60, 28, 0x5F, 0x39])
    # HASCLAIM(LEANSPHINCS_VERIFIER, 0, len(query)).
    ask = bytes([0x60, len(query), 0x5F, 0x61, 0x81, 0xA3, 0xB4])
    # JUMPI to the JUMPDEST at byte 19 on a match; otherwise REVERT(0, 0).
    branch = bytes.fromhex("601357 5f5ffd")
    # APPROVE(3), the scope of the VERIFY frame, then STOP.
    approve = bytes.fromhex("5b 6003 6000 6000 aa 00")
    code = copy + ask + branch + approve
    assert len(code) == 28
    return code + query


# The VERIFY frame, frame 2, that reverts without approving.
MISSED: Final = "frameExecution (EthLib.Execution.FrameTransactions.FrameInvalidity.verifyFailed 2)"


# EIP-8141, `HASCLAIM`: the query `0x2828 || stored_key || bytes(40)` matches the frame.
# Both zero messages resolve to the same 40-byte signature hash.
def test_hasclaim_finds_the_40_byte_leansphincs_claim() -> None:
    raw = _vector().raw
    data = _frame_data(raw, LEANSPHINCS_FRAME)
    receipts = frame_receipts(_run(raw, _hasclaim_code(data[:82])))
    assert [receipt.status for receipt in receipts] == [1, 1, 1, 1]


def _flip(data: bytes, index: int) -> bytes:
    return data[:index] + bytes([data[index] ^ 1]) + data[index + 1 :]


# Another key, and a zero message of 32 bytes, which resolves to the 32-byte hash.
@pytest.mark.parametrize(
    "query",
    [
        lambda claim: _flip(claim, 2),
        lambda claim: bytes([40, 32]) + claim[2:42] + bytes(32),
    ],
    ids=["other-key", "zero-32"],
)
def test_hasclaim_misses_other_leansphincs_claims(
    query: Callable[[bytes], bytes],
) -> None:
    raw = _vector().raw
    claim = _frame_data(raw, LEANSPHINCS_FRAME)[:82]
    # The VERIFY frame reverts without approval, so the transaction is invalid.
    with raises(transactions.TransactionError, MISSED):
        _run(raw, _hasclaim_code(query(claim)))
