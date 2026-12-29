"""An eth/72 Cells reply checked against the pooled transactions that supplied its proofs."""

import hashlib

import pytest

from ethlib.cryptography import keccak
from ethlib.execution.network import EthWireError, verify_pooled_cells
from ethlib.serialization import rlp
from raising import raises

from .test_cells_kzg import BLOBS, COMMITMENTS, INDICES, PROOFS, _group, _mask


def _transaction(
    commitments: list[bytes], proofs: list[bytes], *, wrapped: list[bytes] | None = None
) -> tuple[bytes, bytes]:
    # EIP-4844, Blob transaction. The last three fields stand in for a signature.
    hashes = [b"\x01" + hashlib.sha256(c).digest()[1:] for c in commitments]
    body = [
        b"\x01",
        b"",
        b"\x01",
        b"\x0a",
        b"\x52\x08",
        b"\x11" * 20,
        b"",
        b"",
        [],
        b"\x01",
        hashes,
        b"",
        b"\x01",
        b"\x01",
    ]
    # The hash covers the signed envelope. EIP-8070 elides the blobs in the EIP-7594 wrapper.
    signed = b"\x03" + rlp.encode(body)
    points = commitments if wrapped is None else wrapped
    wrapper = b"\x03" + rlp.encode([body, b"\x01", [], points, proofs])
    return keccak.keccak256(signed), wrapper


# The commitments, cells and proofs come from the pinned KZG vectors in test_cells_kzg.
A, TX_A = _transaction(COMMITMENTS[1:], PROOFS[128:])
B, TX_B = _transaction(COMMITMENTS, PROOFS)
POOL_REQUEST = rlp.encode([b"\x09", [A, B]])
POOL_RESPONSE = rlp.encode([b"\x09", [TX_A, TX_B]])
REQUEST = rlp.encode([b"\x03", [A, B], _mask(INDICES)])
# Cells (0x15) permits omissions and a smaller bitmap across all remaining blobs.
RETURNED = [0, 64]
GROUP_A = [BLOBS[1][1][i] for i in RETURNED]
GROUP_B = _group(RETURNED)


def _reply(hashes: list[bytes], groups: list[list[bytes]]) -> bytes:
    return rlp.encode([b"\x03", hashes, groups, _mask(RETURNED)])


def test_only_b() -> None:
    # B needs four cells and proofs 0, 64, 128 and 192, even when A is absent locally.
    response = _reply([B], [GROUP_B])
    assert verify_pooled_cells(72, POOL_REQUEST, POOL_RESPONSE, REQUEST, response)
    only_b = rlp.encode([b"\x09", [TX_B]])
    assert verify_pooled_cells(72, POOL_REQUEST, only_b, REQUEST, response)
    empty = rlp.encode([b"\x09", []])
    assert verify_pooled_cells(72, POOL_REQUEST, empty, REQUEST, _reply([], []))


def test_reply_order_differs_from_pool_order() -> None:
    request = rlp.encode([b"\x03", [B, A], _mask(INDICES)])
    response = _reply([B, A], [GROUP_B, GROUP_A])
    assert verify_pooled_cells(72, POOL_REQUEST, POOL_RESPONSE, request, response)


def test_a_cannot_stand_for_b() -> None:
    with raises(EthWireError, "group 0 has 2 cells, not 4") as info:
        verify_pooled_cells(72, POOL_REQUEST, POOL_RESPONSE, REQUEST, _reply([B], [GROUP_A]))
    assert info.value.code == 404
    # Repeating A gives the right count but the wrong opening for B's first blob.
    assert not verify_pooled_cells(
        72, POOL_REQUEST, POOL_RESPONSE, REQUEST, _reply([B], [GROUP_A * 2])
    )


def test_missing_b_and_bad_replies() -> None:
    only_a = rlp.encode([b"\x09", [TX_A]])
    response = _reply([B], [GROUP_B])
    with raises(EthWireError, f"no pooled transaction for hash 0x{B.hex()}") as info:
        verify_pooled_cells(72, POOL_REQUEST, only_a, REQUEST, response)
    assert info.value.code == 410
    # The request ID and requested hashes can be checked even when B is missing.
    wrong_id = rlp.encode([b"\x04", [B], [GROUP_B], _mask(RETURNED)])
    with raises(EthWireError, "response is not Cells with the request ID of the request") as info:
        verify_pooled_cells(72, POOL_REQUEST, only_a, REQUEST, wrong_id)
    assert info.value.code == 406
    request = rlp.encode([b"\x03", [A], _mask(INDICES)])
    message = "transactions are not requested ones in the order of the request"
    with raises(EthWireError, message) as info:
        verify_pooled_cells(72, POOL_REQUEST, only_a, request, response)
    assert info.value.code == 402


def test_substituted_commitments() -> None:
    # All four cells would open if A's commitment and proofs could replace those of B.
    _, forged = _transaction(COMMITMENTS, PROOFS[128:] * 2, wrapped=COMMITMENTS[1:] * 2)
    pool = rlp.encode([b"\x09", [forged]])
    with raises(EthWireError, f"invalid elided blob transaction for hash 0x{B.hex()}") as info:
        verify_pooled_cells(72, POOL_REQUEST, pool, REQUEST, _reply([B], [GROUP_A * 2]))
    assert info.value.code == 411


def test_invalid_wrapper_and_wrong_proofs() -> None:
    response = _reply([B], [GROUP_B])
    # Changing the wrapper preserves B's hash. A missing proof fails the elision check.
    _, short = _transaction(COMMITMENTS, PROOFS[:-1])
    with raises(EthWireError, f"invalid elided blob transaction for hash 0x{B.hex()}") as info:
        verify_pooled_cells(72, POOL_REQUEST, rlp.encode([b"\x09", [short]]), REQUEST, response)
    assert info.value.code == 411
    # With enough proofs, the batch check still needs B's own proofs.
    _, wrong = _transaction(COMMITMENTS, PROOFS[128:] * 2)
    assert not verify_pooled_cells(
        72, POOL_REQUEST, rlp.encode([b"\x09", [wrong]]), REQUEST, response
    )


@pytest.mark.parametrize(
    "version, pool, code, message",
    [
        (
            71,
            POOL_RESPONSE,
            1,
            "message ID 20 is not used by this eth version, or not read by EthLib yet",
        ),
        (
            72,
            rlp.encode([b"\x08", [TX_B]]),
            303,
            "response is not PooledTransactions with the request ID of the request",
        ),
        (
            72,
            rlp.encode([b"\x09", [TX_B, TX_A]]),
            302,
            "transactions are not requested ones in the order of the request",
        ),
    ],
)
def test_negotiation_and_pool_checks(version: int, pool: bytes, code: int, message: str) -> None:
    with raises(EthWireError, message) as info:
        verify_pooled_cells(version, POOL_REQUEST, pool, REQUEST, _reply([B], [GROUP_B]))
    assert info.value.code == code
