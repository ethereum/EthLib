"""The helpers that read a JSON value keep the value of their shape and reject the other."""

import json
import math
from pathlib import Path

import pytest

from ethlib import JsonValue
from json_values import (
    as_bool,
    as_int,
    as_list,
    as_object,
    as_optional_str,
    as_str,
    load,
    parse,
    typed,
)
from raising import raises

DOCUMENT: JsonValue = {"cases": [{"name": "a", "count": 2, "valid": True}], "note": None}


def test_load_reads_the_file(tmp_path: Path) -> None:
    path = tmp_path / "document.json"
    path.write_text(json.dumps(DOCUMENT))
    assert load(path) == DOCUMENT


def test_parse_reads_every_kind_of_value() -> None:
    text = '{"a": [null, true, 1, 1.5, "x", {}]}'
    assert parse(text) == {"a": [None, True, 1, 1.5, "x", {}]}


def test_a_value_outside_json_is_rejected() -> None:
    # json.loads gives only JSON values, but another loader, such as one of YAML, may not.
    with raises(TypeError, "expected a JSON value, got (1,)"):
        typed({"a": (1,)})


def test_a_value_outside_json_in_an_array_is_rejected() -> None:
    with raises(TypeError, "expected a JSON value, got (1,)"):
        typed([(1,)])


def test_a_constant_outside_json_is_rejected() -> None:
    # json.loads reads NaN, Infinity and -Infinity by default, though JSON has none of them.
    with raises(TypeError, "expected a JSON value, got the constant NaN"):
        parse('{"a": NaN}')


@pytest.mark.parametrize("number", [math.nan, math.inf, -math.inf], ids=["nan", "inf", "-inf"])
def test_a_number_that_is_not_finite_is_rejected(number: float) -> None:
    # JSON has no such number, but another loader, such as one of YAML, may give one.
    with raises(TypeError, f"expected a finite JSON number, got {number!r}"):
        typed({"a": number})


def test_a_repeated_key_is_rejected() -> None:
    # json.loads keeps the last of two members with one key by default.
    with raises(TypeError, "expected distinct keys in a JSON object, got 'a' twice"):
        parse('{"a": 1, "a": 2}')


def test_a_key_outside_json_is_rejected() -> None:
    with raises(TypeError, "expected a JSON key, got 1"):
        typed({1: None})


def test_as_object_keeps_the_object() -> None:
    assert as_object(DOCUMENT) is DOCUMENT


def test_as_object_follows_the_path() -> None:
    assert as_object(DOCUMENT, "cases", 0) == {"name": "a", "count": 2, "valid": True}


def test_as_object_rejects_an_array() -> None:
    with raises(TypeError, "expected a JSON object, got [1]"):
        as_object([1])


def test_a_missing_key_is_rejected() -> None:
    # The message lists the keys in order, whatever the order of the document.
    with raises(TypeError, "expected a JSON object with the key 'c', got ['a', 'b']"):
        as_str({"b": 1, "a": 2}, "c")


def test_an_index_past_the_end_is_rejected() -> None:
    with raises(TypeError, "expected a JSON array with the index 1, got 1 items"):
        as_object(DOCUMENT, "cases", 1)


def test_a_negative_index_is_rejected() -> None:
    # Python would read the last item, but a path names an index from the start.
    with raises(TypeError, "expected a JSON array with the index -1, got 1 items"):
        as_object(DOCUMENT, "cases", -1)


def test_a_bool_step_is_rejected() -> None:
    with raises(TypeError, "expected a key or an index, got True"):
        as_object(DOCUMENT, "cases", True)


def test_as_list_follows_the_path() -> None:
    assert as_list(DOCUMENT, "cases") is as_object(DOCUMENT)["cases"]


def test_as_list_rejects_null() -> None:
    with raises(TypeError, "expected a JSON array, got None"):
        as_list(DOCUMENT, "note")


def test_a_key_on_an_array_is_rejected() -> None:
    # The path names a key of the array of cases, which has only indices.
    with raises(
        TypeError, "expected a JSON object, got [{'name': 'a', 'count': 2, 'valid': True}]"
    ):
        as_str(DOCUMENT, "cases", "name")


def test_an_index_on_an_object_is_rejected() -> None:
    with raises(TypeError, "expected a JSON array, got {'name': 'a', 'count': 2, 'valid': True}"):
        as_str(DOCUMENT, "cases", 0, 0)


def test_as_str_reads_a_string() -> None:
    assert as_str(DOCUMENT, "cases", 0, "name") == "a"


def test_as_str_rejects_a_number() -> None:
    with raises(TypeError, "expected a JSON string, got 2"):
        as_str(DOCUMENT, "cases", 0, "count")


def test_as_int_reads_an_integer() -> None:
    assert as_int(DOCUMENT, "cases", 0, "count") == 2


def test_as_int_rejects_a_boolean() -> None:
    # A bool is an int in Python, but JSON tells true from 1.
    with raises(TypeError, "expected a JSON integer, got True"):
        as_int(DOCUMENT, "cases", 0, "valid")


def test_as_int_rejects_a_float() -> None:
    with raises(TypeError, "expected a JSON integer, got 2.0"):
        as_int(2.0)


def test_as_bool_reads_a_boolean() -> None:
    assert as_bool(DOCUMENT, "cases", 0, "valid") is True


def test_as_bool_rejects_an_integer() -> None:
    with raises(TypeError, "expected a JSON boolean, got 1"):
        as_bool(1)


def test_as_optional_str_reads_a_string() -> None:
    assert as_optional_str(DOCUMENT, "cases", 0, "name") == "a"


def test_as_optional_str_reads_null_as_none() -> None:
    assert as_optional_str(DOCUMENT, "note") is None


def test_as_optional_str_rejects_a_number() -> None:
    with raises(TypeError, "expected a JSON string or null, got 2"):
        as_optional_str(DOCUMENT, "cases", 0, "count")


def test_as_optional_str_rejects_a_missing_key() -> None:
    # A missing member is no null: the path must name a member that is there.
    with raises(TypeError, "expected a JSON object with the key 'other', got ['cases', 'note']"):
        as_optional_str(DOCUMENT, "other")
