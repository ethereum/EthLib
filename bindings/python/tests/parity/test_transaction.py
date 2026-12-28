"""Check which differences a transaction fixture reports in one run."""

import json
from pathlib import Path

import pytest

from archives import REPO, MismatchError
from json_values import as_object, as_str, load
from raising import raises

from .catalogue import Case
from .runners import FORMAT_RUNNERS

# A valid transaction with a known sender, intrinsic gas and hash.
FIXTURE = (
    REPO
    / "tests/execution/transactions/for_frontier/frontier/validation/transaction_rlp"
    / "valid_reencoded_transaction.json"
)


@pytest.mark.parametrize(
    "fields",
    [
        (),
        ("sender",),
        ("intrinsicGas",),
        ("hash",),
        ("sender", "intrinsicGas"),
        ("sender", "hash"),
        ("intrinsicGas", "hash"),
        ("sender", "intrinsicGas", "hash"),
    ],
    ids=lambda fields: "-".join(fields) or "match",
)
def test_transaction_differences(tmp_path: Path, fields: tuple[str, ...]) -> None:
    fixtures = as_object(load(FIXTURE))
    (name,) = fixtures
    case = Case("execution-spec-tests", "", "Frontier", "transaction_test", name, "tx.json")
    outcome = as_object(fixtures, name, "result", case.fork)
    # Change only the expected fields in a temporary copy of the fixture.
    wrong = {"sender": "0x" + "11" * 20, "intrinsicGas": "0x01", "hash": "0x" + "22" * 32}
    messages = {
        "sender": f"sender expected {wrong['sender']} got {as_str(outcome, 'sender')}",
        "intrinsicGas": "intrinsicGas expected 1 got 21000",
        "hash": f"hash expected {wrong['hash']} got {as_str(outcome, 'hash')}",
    }
    for field in fields:
        outcome[field] = wrong[field]
    (tmp_path / case.path).write_text(json.dumps(fixtures), encoding="utf-8")

    run = FORMAT_RUNNERS[case.group]
    if fields:
        with raises(MismatchError, "\n".join(messages[field] for field in fields)):
            run(tmp_path, case)
    else:
        run(tmp_path, case)
