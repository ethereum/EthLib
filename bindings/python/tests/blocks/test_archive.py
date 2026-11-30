"""The vendored blocks and receipts against the release archive of execution-specs."""

from functools import cache
from pathlib import Path

import pytest

from ethlib import JsonValue
from json_values import as_int, as_list, as_object, as_str, load

ARCHIVE = "execution-specs/tests@v21.0.3/fixtures"

_CASES = Path(__file__).resolve().parents[4] / "tests" / "execution" / "blocks"
BLOCKS = [as_object(case) for case in as_list(load(_CASES / "blockchain_tests.json"))]
RECEIPTS = [as_object(case) for case in as_list(load(_CASES / "receipts.json"))]

_SOURCES = sorted({as_str(case, "source") for case in BLOCKS + RECEIPTS})

pytestmark = pytest.mark.archive(ARCHIVE, *_SOURCES)


@cache
def _fixture(root: Path, source: str, test: str) -> dict[str, JsonValue]:
    return as_object(load(root / source), test)


def _hex(value: str) -> str:
    return value.removeprefix("0x")


@pytest.mark.parametrize("case", BLOCKS, ids=lambda c: f"{c['source']}-{c['block']}")
def test_block(archive: Path, case: dict[str, JsonValue]) -> None:
    fixture = _fixture(archive, as_str(case, "source"), as_str(case, "test"))
    assert case["network"] == fixture["network"]
    if case["block"] == "genesis":
        rlp, header = as_str(fixture, "genesisRLP"), fixture["genesisBlockHeader"]
    else:
        block = as_object(fixture, "blocks", as_int(case, "block"))
        rlp, header = as_str(block, "rlp"), block["blockHeader"]
    # The block and its header hash are those of the release.
    assert case["rlp"] == _hex(rlp)
    assert case["hash"] == _hex(as_str(header, "hash"))


@pytest.mark.parametrize(
    "case", RECEIPTS, ids=lambda c: f"{c['source']}-{c['block']}-{c['receipt']}"
)
def test_receipt(archive: Path, case: dict[str, JsonValue]) -> None:
    fixture = _fixture(archive, as_str(case, "source"), as_str(case, "test"))
    assert case["network"] == fixture["network"]
    receipt = as_object(
        fixture, "blocks", as_int(case, "block"), "receipts", as_int(case, "receipt")
    )
    # The receipt, its type, its number of logs and its Bloom filter are those of the release.
    assert case["rlp"] == _hex(as_str(receipt, "rlp"))
    assert case["type"] == receipt["type"]
    assert case["logs"] == len(as_list(receipt, "logs"))
    assert case["bloom"] == _hex(as_str(receipt, "bloom"))
