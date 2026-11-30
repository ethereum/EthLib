"""The receipts of each block of the release blockchain tests, made from its results."""

from pathlib import Path

import pytest

from ethlib import JsonValue
from ethlib.execution import blocks
from ethlib.serialization import rlp
from json_values import as_bool, as_list, as_object, as_str, load
from transactions.test_transactions import FORK_OF_NETWORK

ARCHIVE = "execution-specs/tests@v21.0.3/fixtures"

_ROOT = "fixtures/blockchain_tests"
_FORKS = [
    "frontier",
    "homestead",
    "tangerinewhistle",
    "spuriousdragon",
    "byzantium",
    "constantinoplefix",
    "istanbul",
    "berlin",
    "london",
    "paris",
    "shanghai",
    "cancun",
    "prague",
    "osaka",
]

# Logs before and after Byzantium, failed transactions, and every transaction type.
SOURCES = [
    *(f"{_ROOT}/for_{fork}/frontier/opcodes" for fork in _FORKS),
    f"{_ROOT}/for_berlin/berlin",
    f"{_ROOT}/for_london/london",
    *(f"{_ROOT}/for_cancun/ported_static/{test}" for test in ("stLogTests", "stRevertTest")),
    f"{_ROOT}/for_cancun/cancun/eip4844_blobs/blob_txs",
    f"{_ROOT}/for_prague/prague/eip7702_set_code_tx",
]

pytestmark = pytest.mark.archive(ARCHIVE, *SOURCES)


def _bytes(value: str) -> bytes:
    return bytes.fromhex(value.removeprefix("0x"))


def _scalar(value: int) -> bytes:
    return value.to_bytes((value.bit_length() + 7) // 8, "big")


def _log(log: JsonValue) -> list[rlp.Item]:
    topics: list[rlp.Item] = [_bytes(as_str(t)) for t in as_list(log, "topics")]
    return [_bytes(as_str(log, "address")), topics, _bytes(as_str(log, "data"))]


def _results(receipts: list[JsonValue]) -> bytes:
    """The results of the transactions: type, outcome, gas used, logs.

    The gas used is the step of the cumulative gas of the receipts.
    """
    results: list[rlp.Item] = []
    cumulative = 0
    for receipt in receipts:
        if "postState" in as_object(receipt):
            outcome = _bytes(as_str(receipt, "postState"))
        else:
            outcome = b"\x01" if as_bool(receipt, "status") else b""
        gas = int(as_str(receipt, "cumulativeGasUsed"), 16)
        logs: list[rlp.Item] = [_log(log) for log in as_list(receipt, "logs")]
        results.append(
            [
                _scalar(int(as_str(receipt, "type"), 16)),
                outcome,
                _scalar(gas - cumulative),
                logs,
            ]
        )
        cumulative = gas
    return rlp.encode(results)


def _files(archive: Path, source: str) -> list[Path]:
    return sorted((archive / source).rglob("*.json"))


@pytest.mark.parametrize("source", SOURCES, ids=lambda s: s.removeprefix(f"{_ROOT}/"))
def test_make_receipts(archive: Path, source: str) -> None:
    made = 0
    for path in _files(archive, source):
        for fixture in as_object(load(path)).values():
            network = as_str(fixture, "network")
            if network not in FORK_OF_NETWORK:
                continue
            fork = FORK_OF_NETWORK[network]
            for block in as_list(fixture, "blocks"):
                if "receipts" not in as_object(block):
                    continue
                expected = as_list(block, "receipts")
                root, receipts = blocks.make_receipts(fork, _results(expected))
                # The receipts are those of the release, and so is the root of the header.
                assert receipts == [_bytes(as_str(r, "rlp")) for r in expected]
                assert root == _bytes(as_str(block, "blockHeader", "receiptTrie"))
                made += len(receipts)
    assert made > 0
