"""The reader of a YAML document keeps the values of JSON and rejects the other."""

import datetime
from pathlib import Path

import pytest

from ethlib import JsonValue
from raising import raises
from yaml_values import load, parse

DOCUMENT: JsonValue = {"cases": [{"name": "a", "count": 2, "valid": True}], "note": None}


def test_load_reads_the_file(tmp_path: Path) -> None:
    path = tmp_path / "document.yaml"
    path.write_text("cases:\n- {name: a, count: 2, valid: true}\nnote: null\n", encoding="utf-8")
    assert load(path) == DOCUMENT


def test_parse_reads_mappings_and_sequences() -> None:
    assert parse("a: [null, true, 1, 1.5, x, {}]") == {"a": [None, True, 1, 1.5, "x", {}]}


def test_a_timestamp_is_rejected() -> None:
    # YAML reads an unquoted date as a timestamp, which JSON does not have.
    with raises(TypeError, f"expected a JSON value, got {datetime.date(2001, 12, 14)!r}"):
        parse("a: 2001-12-14")


def test_a_key_outside_json_is_rejected() -> None:
    with raises(TypeError, "expected a JSON key, got 1"):
        parse("1: a")


def test_binary_data_is_rejected() -> None:
    with raises(TypeError, "expected a JSON value, got b'hello'"):
        parse("a: !!binary aGVsbG8=")


@pytest.mark.parametrize(
    ("text", "number"),
    [("a: .nan", "nan"), ("a: .inf", "inf"), ("a: -.inf", "-inf")],
    ids=["nan", "inf", "-inf"],
)
def test_a_number_that_is_not_finite_is_rejected(text: str, number: str) -> None:
    with raises(TypeError, f"expected a finite JSON number, got {number}"):
        parse(text)


def test_a_repeated_key_is_rejected() -> None:
    message = (
        "expected distinct keys in a YAML mapping, "
        'found duplicate key "a" with value "2" (original value: "1")'
    )
    with raises(TypeError, message):
        parse("a: 1\na: 2")
