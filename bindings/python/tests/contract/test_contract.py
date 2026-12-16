"""The contract that `lake exe gen-bindings` writes agrees with the built extension."""

import ast
import inspect
import re
from pathlib import Path

import pytest

from ethlib import JsonValue, errors
from ethlib.cryptography import _native
from ethlib.serialization import rlp
from json_values import as_list, as_object, as_str, load
from raising import raises

DOCUMENT = as_object(load(Path(__file__).parents[3] / "contract" / "contract.json"))
CONTRACT = as_list(DOCUMENT, "methods")


# The C body of each wrapper, from its name to the closing brace at the start of a line.
WRAPPERS = {
    m.group(1): m.group(2)
    for path in (Path(__file__).parents[2]).glob("*.c")
    for m in re.finditer(r"\n(py_[a-z0-9_]+)\(\n.*?\) \{\n(.*?)\n\}\n", path.read_text(), re.S)
}

# The calls by which a wrapper builds each kind of result.
SIMPLE_RESULTS = {
    "bool": ("except_into_pybool", "Py_RETURN_TRUE"),
    "int": ("except_into_pyint", "PyLong_From"),
    "Item": ("except_into_pyitem",),
    "None": ("Py_None", "Py_RETURN_NONE"),
    "tuple": ("PyTuple_Pack",),
}
RESULT_MARKERS = {
    **SIMPLE_RESULTS,
    "bytes": ("except_into_pybytes", "pybytes_of_bytearray", "PyBytes_FromStringAndSize"),
    "bytes | None": ("Py_None", "Py_RETURN_NONE"),
    "list[bytes]": ("PyList_New", "bytes_list("),
    "tuple[bytes, bytes]": ("PyTuple_Pack",),
    "tuple[list[bytes], list[bytes]]": ("PyTuple_Pack", "cells_and_proofs("),
}


def arity(method) -> int:
    """The number of arguments of a wrapper: from the TypeError of a call with none, or zero."""
    try:
        method()
    except TypeError as error:
        found = re.search(r"(?:exactly|expected) (\d+) arguments?", str(error))
        if found:
            return int(found.group(1))
    else:
        # A wrapper that answers a call with no argument takes none.
        return 0
    raise AssertionError(f"{method.__name__} does not state its arity")


def parameter_count(params: str) -> int:
    """The number of parameters in a signature, whose types may hold commas inside brackets."""
    if not params.strip():
        return 0
    depth = 0
    commas = 0
    for char in params:
        if char == "[":
            depth += 1
        elif char == "]":
            depth -= 1
        elif char == "," and depth == 0:
            commas += 1
    return commas + 1


@pytest.mark.parametrize("entry", CONTRACT, ids=[as_str(m, "method") for m in CONTRACT])
def test_method_matches_contract(entry: JsonValue) -> None:
    name, signature = as_str(entry, "method"), as_str(entry, "signature")
    method = getattr(_native, name)
    # The method table carries the one-line docstring that the generator wrote.
    assert method.__doc__ == as_str(entry, "summary")
    assert "\n" not in method.__doc__
    # The class that the method raises exists in ethlib.errors.
    error_class = as_object(entry)["error_class"]
    if error_class is not None:
        assert inspect.isclass(getattr(errors, as_str(error_class)))
    # The wrapper states how many arguments it takes when it gets too few.
    params = signature.split(") ->")[0].lstrip("(")
    assert arity(method) == parameter_count(params)
    # The C wrapper builds the result type that the signature declares.
    returns = signature.split(") -> ")[1]
    body = WRAPPERS["py_" + name]
    # The generic converter of typed values builds a result of any type.
    # Only that converter builds a result of a type that the markers do not name.
    uses_converter = "call_pyvalue_export" in body
    assert uses_converter or returns in RESULT_MARKERS, returns
    assert uses_converter or any(marker in body for marker in RESULT_MARKERS[returns]), returns
    for other, markers in SIMPLE_RESULTS.items():
        if other not in returns:
            assert not any(marker in body for marker in markers), other


def test_contract_covers_every_method() -> None:
    methods = {name for name in dir(_native) if callable(getattr(_native, name))}
    assert methods == {as_str(m, "method") for m in CONTRACT}


def test_contract_covers_every_constant() -> None:
    constants = {name for name in dir(_native) if type(getattr(_native, name)) is int}
    assert constants == {as_str(constant) for constant in as_list(DOCUMENT, "constants")}


def test_stub_declares_exactly_the_module_names() -> None:
    stub = ast.parse((Path(_native.__file__).parent / "_native.pyi").read_text())
    declared = {node.name for node in stub.body if isinstance(node, ast.FunctionDef)}
    declared |= {
        node.target.id
        for node in stub.body
        if isinstance(node, ast.AnnAssign) and isinstance(node.target, ast.Name)
    }
    # In a stub, only an import of a name as itself re-exports the name.
    declared |= {
        alias.name
        for node in stub.body
        if isinstance(node, ast.ImportFrom)
        for alias in node.names
        if alias.asname == alias.name
    }
    assert declared == {name for name in dir(_native) if not name.startswith("__")}


@pytest.mark.parametrize(
    ("name", "payload"),
    [
        ("trie_witness_get", b"k"),
        ("trie_witness_update", rlp.encode([[b"k", b"v"]])),
    ],
)
def test_contract_lists_witness_missing_node_code(name: str, payload: bytes) -> None:
    root = bytes(32)
    with raises(
        errors.TrieError,
        "proof does not verify: EthLib.Execution.Trie.ProofError.missingNode "
        f"(hash := some 0x{root.hex()})",
    ) as caught:
        getattr(_native, name)(root, False, payload, rlp.encode([]))
    assert caught.value.code == 101
    method = next(entry for entry in CONTRACT if as_str(entry, "method") == name)
    declared = [
        as_object(code)["code"]
        for error in as_list(method, "errors")
        for code in as_list(error, "codes")
    ]
    assert caught.value.code in declared
