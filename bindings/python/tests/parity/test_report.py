"""The catalogue that a parity test records, read back for the report."""

import pytest

from raising import raises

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
            "expected the case identities by row",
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
            f"invalid case identities for {ROW!r}",
            id="identity-not-text",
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
