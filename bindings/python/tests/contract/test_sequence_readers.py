"""Each way that the extension reads a list argument matches the type that the stub states."""

import json
import re
from pathlib import Path
from typing import Literal, TypedDict

import pytest

from ethlib.cryptography import _native
from raising import raises

Reader = Literal["list_or_tuple", "sequence", "list"]


class _Method(TypedDict):
    """The fields of a method of the contract that these tests read."""

    method: str
    signature: str
    sequence_reader: Reader | None


def _methods() -> list[_Method]:
    """The methods of the contract, each with the fields that these tests read."""
    document = json.loads((Path(__file__).parents[3] / "contract" / "contract.json").read_text())
    return [
        {
            "method": m["method"],
            "signature": m["signature"],
            "sequence_reader": m["sequence_reader"],
        }
        for m in document["methods"]
    ]


_BINDINGS = Path(__file__).parents[2]
_CONTRACT = _methods()

# The body of each C function, by its file and its name.
# A definition starts with its name and `(` at the start of a line, and its parameters hold no `;`.
_FUNCTIONS: dict[tuple[str, str], str] = {
    (path.name, m.group(1)): m.group(2)
    for path in sorted(_BINDINGS.glob("*.c"))
    for m in re.finditer(
        r"\n([a-z_][a-z0-9_]*)\(\n[^;{}]*?\) \{\n(.*?)\n\}\n", path.read_text(), re.S
    )
}


def _calls(body: str) -> set[str]:
    """The names of the functions that a C body calls."""
    return set(re.findall(r"\b([a-z_][a-z0-9_]*)\(", body))


def _definitions(file: str, name: str) -> list[tuple[str, str]]:
    """The definitions that a call of the name in the file reaches: its own file's first."""
    if (file, name) in _FUNCTIONS:
        return [(file, name)]
    return [key for key in _FUNCTIONS if key[1] == name]


def _reaching(target: str) -> set[tuple[str, str]]:
    """The functions that call the target, directly or through other functions."""
    found: set[tuple[str, str]] = set()
    while True:
        more = {
            key
            for key, body in _FUNCTIONS.items()
            if key not in found
            and any(
                name == target or any(d in found for d in _definitions(key[0], name))
                for name in _calls(body)
            )
        }
        if not more:
            return found
        found.update(more)


def _reached(start: tuple[str, str]) -> set[tuple[str, str]]:
    """The functions that a function calls, directly or through other functions, and itself."""
    found = {start}
    todo = [start]
    while todo:
        key = todo.pop()
        for name in _calls(_FUNCTIONS[key]):
            for d in _definitions(key[0], name):
                if d not in found:
                    found.add(d)
                    todo.append(d)
    return found


_SNAPSHOT = _reaching("sequence_snapshot")
_CONVERTER = _reaching("call_pyvalue_export")
_WRAPPERS = {key[1].removeprefix("py_"): key for key in _FUNCTIONS if key[1].startswith("py_")}


def _split(text: str) -> list[str]:
    """The parts of a parameter list between commas outside brackets."""
    parts: list[str] = []
    depth, part = 0, ""
    for char in text:
        depth += {"[": 1, "]": -1}.get(char, 0)
        if char == "," and depth == 0:
            parts.append(part.strip())
            part = ""
        else:
            part += char
    return [*parts, part.strip()] if part.strip() else parts


def _parameters(method: _Method) -> list[str]:
    """The parameters of a method, each a name and a type."""
    return _split(method["signature"].split(") ->")[0].removeprefix("("))


def _parsed(method: str, body: str) -> list[str]:
    """The variable that `PyArg_ParseTuple` fills first for each argument, in order."""
    found = re.search(r'PyArg_ParseTuple\(\s*args,\s*"([^"]*)",(.*?)\)\s*\)', body, re.S)
    if found is None:
        pytest.fail(f"{method}: no PyArg_ParseTuple")
    # The units in use are O and y#, and `|` before the optional ones.
    units = found.group(1)
    if not re.fullmatch(r"(O|y#|\|)*", units):
        pytest.fail(f"{method}: unsupported format {units!r}")
    variables = re.findall(r"&(\w+)", found.group(2))
    first: list[str] = []
    for unit in re.findall(r"O|y#", units):
        first.append(variables.pop(0))
        # The `#` of y# fills one more variable, the length.
        if unit == "y#":
            variables.pop(0)
    assert variables == [], method
    return first


def _snapshot_arguments(file: str, body: str) -> set[str]:
    """The variables that a body passes to a function that reaches `sequence_snapshot`."""
    read: set[str] = set()
    for m in re.finditer(r"\b([a-z_][a-z0-9_]*)\(", body):
        name = m.group(1)
        if name != "sequence_snapshot" and not any(
            d in _SNAPSHOT for d in _definitions(file, name)
        ):
            continue
        depth, end = 1, m.end()
        while depth:
            depth += {"(": 1, ")": -1}.get(body[end], 0)
            end += 1
        read |= set(re.findall(r"\b\w+\b", body[m.end() : end - 1]))
    return read


def _reader(method: str) -> Reader:
    """The reader of a method's list arguments, as its C wrapper shows it."""
    key = _WRAPPERS[method]
    snapshot, converter = key in _SNAPSHOT, key in _CONVERTER
    # No wrapper reads one list argument as a snapshot and another through the converter.
    assert not (snapshot and converter), method
    if snapshot:
        return "sequence"
    if converter:
        return "list_or_tuple"
    # A wrapper that reads a list only checks for a list, in a function that it calls.
    assert any("PyList_Check(" in _FUNCTIONS[d] for d in _reached(key)), method
    return "list"


_READERS = {m["method"]: m["sequence_reader"] for m in _CONTRACT if m["sequence_reader"]}
_SEQUENCE_METHODS = [m for m in _CONTRACT if m["sequence_reader"] == "sequence"]


# The size of an item of each copied argument, so that the copy reads every item of it.
_ITEM_SIZES = {
    "pubkeys": _native.BYTES_PER_PUBKEY,
    "blobs": _native.BYTES_PER_BLOB,
    "commitments": _native.BYTES_PER_COMMITMENT,
    "proofs": _native.BYTES_PER_PROOF,
    "cells": _native.BYTES_PER_CELL,
    "cosets_evals": _native.BYTES_PER_FIELD_ELEMENT,
    "expected": 32,
}

# The number of items of the innermost level of a copied argument, when it must hold that many.
_ITEM_COUNTS = {"cosets_evals": _native.FIELD_ELEMENTS_PER_CELL}


def _argument(name: str, type_: str, *, as_tuple: bool, bad_depth: int | None = None) -> object:
    """A value of a parameter, with each `Sequence` level a list or a tuple of its items.

    At `bad_depth`, counted from 0 for the argument itself, the value is an object of no type.
    """
    if bad_depth == 0:
        return object()
    deeper = None if bad_depth is None else bad_depth - 1
    inner = re.fullmatch(r"Sequence\[(.*)\]", type_)
    if inner:
        count = _ITEM_COUNTS.get(name, 1) if inner.group(1) == "bytes" else 1
        items = [
            _argument(name, inner.group(1), as_tuple=as_tuple, bad_depth=deeper)
            for _ in range(count)
        ]
        return tuple(items) if as_tuple else items
    if type_ == "bytes":
        return bytes(_ITEM_SIZES.get(name, 1))
    values: dict[str, object] = {"int": 0, "str": "minimal"}
    if type_ not in values:
        pytest.fail(f"no value for the type {type_}")
    return values[type_]


def _outcome(method: str, arguments: list[object]) -> tuple[str, object]:
    """What a call gives: its result, or the class and the message of its error."""
    # Any error is an outcome here: the test compares the outcomes of two calls.
    try:
        return ("result", getattr(_native, method)(*arguments))
    except Exception as error:
        return (type(error).__name__, str(error))


def test_functions_are_definitions() -> None:
    # A prototype of a Lean export ends in `;`, so it never swallows the definition after it.
    assert ("bls.c", "parse_bytes_sequence") in _FUNCTIONS
    assert ("module.c", "sequence_snapshot") in _FUNCTIONS
    assert not any(name.startswith("eth_") for _, name in _FUNCTIONS)


@pytest.mark.parametrize(("method", "expected"), list(_READERS.items()), ids=list(_READERS))
def test_reader_matches_wrapper(method: str, expected: Reader) -> None:
    assert _reader(method) == expected


@pytest.mark.parametrize("method", _SEQUENCE_METHODS, ids=[m["method"] for m in _SEQUENCE_METHODS])
def test_each_sequence_argument_is_a_snapshot(method: _Method) -> None:
    key = _WRAPPERS[method["method"]]
    variables = _parsed(method["method"], _FUNCTIONS[key])
    read = _snapshot_arguments(key[0], _FUNCTIONS[key])
    for param, variable in zip(_parameters(method), variables, strict=True):
        if "Sequence[" in param:
            assert variable in read, (method["method"], param)


@pytest.mark.parametrize("method", _SEQUENCE_METHODS, ids=[m["method"] for m in _SEQUENCE_METHODS])
def test_sequence_arguments_read_tuples_as_lists(method: _Method) -> None:
    # A wrapper that narrowed a copied argument to a list, at any depth, would answer otherwise.
    params = [param.split(": ", 1) for param in _parameters(method)]
    lists = [_argument(name, type_, as_tuple=False) for name, type_ in params]
    tuples = [_argument(name, type_, as_tuple=True) for name, type_ in params]
    outcome = _outcome(method["method"], lists)
    assert _outcome(method["method"], tuples) == outcome
    # The call reads each level of each copied argument: an object of no type there is a TypeError.
    for index, (name, type_) in enumerate(params):
        for depth in range(type_.count("Sequence[") + 1):
            bad = [*lists]
            bad[index] = _argument(name, type_, as_tuple=False, bad_depth=depth)
            broken = _outcome(method["method"], bad)
            assert broken[0] == "TypeError" and broken != outcome, (name, depth, broken)


def test_every_snapshot_wrapper_has_a_sequence_reader() -> None:
    # A wrapper that copies a sequence has a contract that says so, whatever its signature says.
    snapshot = {method for method, key in _WRAPPERS.items() if key in _SNAPSHOT}
    assert snapshot == {m["method"] for m in _SEQUENCE_METHODS}


def test_converter_reads_a_tuple_as_a_list() -> None:
    # The nibbles 1, 2, 3 of an extension: flag 1, then the nibbles, so 11 23.
    assert _native.trie_hex_prefix((1, 2, 3), False) == bytes.fromhex("1123")
    assert _native.trie_hex_prefix([1, 2, 3], False) == bytes.fromhex("1123")


def test_snapshot_reads_any_sequence() -> None:
    # The cell indices are a range, which is no list or tuple.
    # An empty batch of cells verifies, as the batch check of EIP-7594 holds for no cell.
    assert _native.verify_cell_kzg_proof_batch((), range(0), (), ()) is True


def test_list_reader_rejects_a_tuple() -> None:
    with raises(TypeError, "an RLP item must be bytes or a list of items"):
        # A wrong type on purpose: the test asserts the runtime rejection.
        _native.rlp_encode((b"",))  # ty: ignore[invalid-argument-type]
