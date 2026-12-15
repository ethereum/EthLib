"""The catalogue, shard counts and case identities that the parity tests record."""

import dataclasses
import json
from pathlib import Path

import pytest

from raising import raises

from . import harness, report
from .catalogue import Case
from .report import _catalogue_of, _counts

ROW = "execution-spec-tests - Osaka state_test"


def test_a_catalogue_reads_back() -> None:
    text = (
        f'{{"{ROW}": {{"rank": 17, "cases": 5, "runnable": 4, '
        '"plan": "later", "digest": "sample"}}'
    )
    assert _catalogue_of(text) == {
        ROW: {"rank": 17, "cases": 5, "runnable": 4, "plan": "later", "digest": "sample"}
    }


@pytest.mark.parametrize(
    ("recorded", "message"),
    [
        pytest.param(None, "expected the catalogue as JSON text, got None", id="not-text"),
        pytest.param("[]", "expected the catalogue as a JSON object, got []", id="not-an-object"),
        pytest.param(
            f'{{"{ROW}": []}}', "expected a catalogue row, got []", id="row-not-an-object"
        ),
        pytest.param(
            f'{{"{ROW}": {{"rank": 1, "cases": 1, "runnable": 1}}}}',
            "expected a plan in a catalogue row, got None",
            id="no-plan",
        ),
        pytest.param(
            f'{{"{ROW}": {{"rank": 1, "cases": 1, "runnable": 1, "plan": ""}}}}',
            "expected the digest of the runnable cases, got None",
            id="no-digest",
        ),
        pytest.param(
            f'{{"{ROW}": {{"rank": true, "cases": 1, "runnable": 1, "plan": ""}}}}',
            "expected an integer rank, got True",
            id="rank-a-bool",
        ),
    ],
)
def test_a_catalogue_of_another_shape_is_rejected(recorded: object, message: str) -> None:
    with raises(TypeError, message):
        _catalogue_of(recorded)


CATALOGUE = {ROW: {"rank": 17, "cases": 5, "runnable": 4, "plan": "later", "digest": "sample"}}


def test_the_counts_of_a_shard_read_back() -> None:
    shard = {
        "index": 1,
        "count": 1,
        "identities": {ROW: list("abcd")},
        "catalogue": CATALOGUE,
        "outcomes": {ROW: {"passed": 3, "failed": 1}},
    }
    assert _counts(shard) == shard


@pytest.mark.parametrize(
    ("shard", "message"),
    [
        pytest.param([], "expected the counts of a shard, got []", id="not-an-object"),
        pytest.param(
            {"catalogue": CATALOGUE},
            "expected the outcomes of a shard, got None",
            id="no-outcomes",
        ),
        pytest.param(
            {"catalogue": CATALOGUE, "outcomes": {ROW: []}},
            f"expected the outcomes of a row by its name, got {ROW!r}: []",
            id="outcomes-not-an-object",
        ),
        pytest.param(
            {"catalogue": CATALOGUE, "outcomes": {ROW: {"passed": "3"}}},
            "expected an integer passed, got '3'",
            id="count-not-an-integer",
        ),
        pytest.param(
            {"catalogue": CATALOGUE, "outcomes": {}, "index": 1, "count": 1},
            "expected the case identities by row, got None",
            id="no-identities",
        ),
        pytest.param(
            {
                "catalogue": CATALOGUE,
                "outcomes": {},
                "index": 1,
                "count": 1,
                "identities": {ROW: [1]},
            },
            f"expected a list of case identities for {ROW!r}, got [1]",
            id="identity-not-text",
        ),
        pytest.param(
            {
                "catalogue": CATALOGUE,
                "outcomes": {},
                "index": 1,
                "count": 1,
                "identities": {ROW: "abcd"},
            },
            f"expected a list of case identities for {ROW!r}, got 'abcd'",
            id="identities-not-a-list",
        ),
        pytest.param(
            {"catalogue": None, "outcomes": {}},
            "expected the catalogue as a JSON object, got None",
            id="no-catalogue",
        ),
    ],
)
def test_the_counts_of_another_shape_are_rejected(shard: object, message: str) -> None:
    with raises(TypeError, message):
        _counts(shard)


def test_a_shard_writes_its_number(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    data = tmp_path / "parity.json"
    monkeypatch.setenv(report.SHARD, "2/3")
    monkeypatch.setenv(report.DATA, str(data))
    for variable in (report.ENVIRONMENT, "GITHUB_STEP_SUMMARY"):
        monkeypatch.setenv(variable, "")
    monkeypatch.setitem(report._catalogue, ROW, CATALOGUE[ROW])
    report.write()
    written = json.loads(data.read_text(encoding="utf-8"))
    assert (written["index"], written["count"]) == (2, 3)


# Three cases of one row of the legacy tests.
CASES = [
    Case("legacytests", "", "Frontier", "legacy_header", f"case{i}", "case.json") for i in range(3)
]


def test_the_catalogue_digests_only_the_runnable_cases(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(harness, "runner", lambda case: None if case is CASES[2] else print)
    monkeypatch.setattr(harness, "plan", lambda _: "later")
    row = json.loads(harness.catalogue(CASES))[CASES[0].row]
    assert (row["cases"], row["runnable"]) == (3, 2)
    assert row["digest"] == report.digest([harness.identity(case) for case in CASES[:2]])


def test_two_runnable_cases_of_one_identity_are_rejected(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(harness, "runner", lambda _: print)
    message = f"two runnable cases of {CASES[0].row} have the same group and identifier"
    with raises(ValueError, message):
        harness.catalogue([*CASES, CASES[1]])


def test_the_identity_of_a_case_holds_its_whole_group() -> None:
    first = Case("consensus-spec-tests", "minimal", "electra", "operations/deposit", "a", "a")
    second = dataclasses.replace(first, group="operations/withdrawals")
    assert first.row == second.row
    assert harness.identity(first) != harness.identity(second)
