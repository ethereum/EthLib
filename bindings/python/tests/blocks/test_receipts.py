"""Receipts and the logs Bloom filter against the blockchain tests of execution-specs."""

from pathlib import Path
from typing import TypedDict

import pytest

from ethlib import JsonValue
from ethlib.execution import blocks
from ethlib.serialization import rlp
from json_values import as_int, as_list, as_str, load
from raising import raises

from .test_blocks import FORK_OF_NETWORK

_REPO = Path(__file__).resolve().parents[4]
_CASES_FILE = _REPO / "tests" / "execution" / "blocks" / "receipts.json"


class ReceiptCase(TypedDict):
    """The fields of a receipt of the file that the tests read."""

    test: str
    network: str
    type: str
    logs: int
    rlp: str
    bloom: str


def _receipt_case(value: JsonValue) -> ReceiptCase:
    """The fields of one receipt of the file; any other shape raises TypeError."""
    return ReceiptCase(
        test=as_str(value, "test"),
        network=as_str(value, "network"),
        type=as_str(value, "type"),
        logs=as_int(value, "logs"),
        rlp=as_str(value, "rlp"),
        bloom=as_str(value, "bloom"),
    )


CASES = [_receipt_case(value) for value in as_list(load(_CASES_FILE))]


def _case_id(case: ReceiptCase) -> str:
    return f"{case['network']}-type{case['type']}-logs{case['logs']}-{case['test'][-40:]}"


@pytest.mark.parametrize("case", CASES, ids=[_case_id(c) for c in CASES])
def test_fixture_receipt(case: ReceiptCase) -> None:
    fork = FORK_OF_NETWORK[case["network"]]
    receipt = bytes.fromhex(case["rlp"])
    # The decoder accepts the receipt, and its encoding gives back the same bytes.
    assert blocks.receipt_reencode(fork, receipt) == receipt
    # The filter of its logs is the filter of the fixture.
    assert blocks.receipt_logs_bloom(fork, receipt) == bytes.fromhex(case["bloom"])


def _first(network: str, type_: str) -> bytes:
    case = next(c for c in CASES if c["network"] == network and c["type"] == type_)
    return bytes.fromhex(case["rlp"])


def test_typed_receipt_rejected_before_its_fork() -> None:
    # Type 4 transactions start at Pectra, so Dencun has no such receipt.
    with raises(
        ValueError, "receipt rejected: EthLib.Execution.Blocks.ReceiptError.unsupportedType 4"
    ):
        blocks.receipt_reencode("dencun", _first("Amsterdam", "0x04"))


def test_state_root_receipt_rejected_from_byzantium() -> None:
    # From Byzantium the outcome is a status, and a 32-byte state root is no status.
    with raises(
        ValueError,
        (
            "receipt rejected: EthLib.Execution.Blocks.ReceiptError.decoding\n  "
            "(EthLib.Serialization.Rlp.RlpError.inField 0 "
            "(EthLib.Serialization.Rlp.RlpError.scalarTooLong 32 1))"
        ),
    ):
        blocks.receipt_reencode("byzantium", _first("Frontier", "0x00"))


def test_status_receipt_rejected_before_byzantium() -> None:
    # Before Byzantium the outcome is a 32-byte state root, and a status is no root.
    with raises(
        ValueError,
        (
            "receipt rejected: EthLib.Execution.Blocks.ReceiptError.decoding\n  "
            "(EthLib.Serialization.Rlp.RlpError.inField 0 "
            "(EthLib.Serialization.Rlp.RlpError.wrongLength 32 1))"
        ),
    ):
        blocks.receipt_reencode("frontier", _first("Byzantium", "0x00"))


def test_empty_receipt_rejected() -> None:
    with raises(ValueError, "receipt rejected: EthLib.Execution.Blocks.ReceiptError.emptyReceipt"):
        blocks.receipt_reencode("fusaka", b"")


# The root of the empty trie: the Keccak-256 hash of the RLP of the empty string, 0x80.
EMPTY_TRIE_ROOT = bytes.fromhex("56e81f171bcc55a6ff8345e692c0f86e5b48e01b996cadc001622fb5e363b421")


def test_make_receipts_of_no_transactions() -> None:
    assert blocks.make_receipts("frontier", b"\xc0") == (EMPTY_TRIE_ROOT, [])


@pytest.mark.parametrize(
    ("results", "message", "code"),
    [
        pytest.param(
            b"\x80",
            "results rejected: EthLib.Serialization.Rlp.RlpError.bytesAsList",
            10,
            id="results-not-a-list",
        ),
        pytest.param(
            b"\xc1\xc0",
            "result rejected: EthLib.Serialization.Rlp.RlpError.wrongFieldCount 4 0",
            13,
            id="result-of-no-field",
        ),
    ],
)
def test_make_receipts_rejects(results: bytes, message: str, code: int) -> None:
    with raises(blocks.BlockError, message) as error:
        blocks.make_receipts("frontier", results)
    assert error.value.code == code


@pytest.mark.parametrize("type_byte", [0x05, 0x7F], ids=["type-5", "type-0x7f"])
def test_make_receipts_rejects_a_byte_of_no_transaction_type(type_byte: int) -> None:
    # One result of the type byte, status 1, 21000 gas and no logs: the RLP list of the four.
    result = bytes([0xC6, type_byte, 0x01, 0x82, 0x52, 0x08, 0xC0])
    # No error type covers this check of the binding, so its code is 0.
    with raises(blocks.BlockError, "type is no transaction type") as error:
        blocks.make_receipts("pectra", b"\xc7" + result)
    assert error.value.code == 0


def test_make_receipts_rejects_results_of_another_type() -> None:
    # The results are read in Lean, so text in place of bytes fails there with code 0.
    with raises(blocks.BlockError, "expected bytes") as error:
        # A wrong type on purpose: the test asserts the runtime rejection.
        blocks.make_receipts("frontier", "c0")  # ty: ignore[invalid-argument-type]
    assert error.value.code == 0


def test_frame_status_out_of_range_rejected() -> None:
    # EIP-8141: a frame status is 0, 1 or 2, so the status 3 holds no frame receipt.
    frame = [b"\x03", [b"\x64", b""], []]
    receipt = b"\x06" + rlp.encode([b"\x52\x08", bytes(20), [frame]])
    with raises(
        ValueError,
        (
            "receipt rejected: EthLib.Execution.Blocks.ReceiptError.decoding\n  "
            "(EthLib.Serialization.Rlp.RlpError.inField\n    2\n    "
            "(EthLib.Serialization.Rlp.RlpError.inField 0 "
            "(EthLib.Serialization.Rlp.RlpError.scalarOutOfRange 3 3)))"
        ),
    ):
        blocks.receipt_reencode("hegota", receipt)
