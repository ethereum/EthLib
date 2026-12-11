"""The contract that `lake exe gen-bindings` writes agrees with the built extension."""

import ast
import inspect
import os
import re
import sys
from pathlib import Path
from types import ModuleType
from typing import Final

import pytest

from ethlib import JsonValue, errors
from ethlib.cryptography import _native
from json_values import as_list, as_object, as_str, load

DOCUMENT = as_object(load(Path(__file__).parents[3] / "contract" / "contract.json"))
CONTRACT = as_list(DOCUMENT, "methods")
# The contract of the module that only an extension built for the tests holds.
TEST_CONTRACT = as_list(
    as_object(load(Path(__file__).parents[3] / "contract" / "test_exports.json")), "methods"
)
TEST_MODULE: Final = "ethlib.cryptography._test_exports"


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


def _test_module() -> ModuleType:
    """The module of the tests, or a skip when the extension was not built for the tests."""
    module = sys.modules.get(TEST_MODULE)
    if module is None:
        # CI builds the extension with ETHLIB_TEST_EXPORTS=1, so there a missing module fails.
        if os.environ.get("ETHLIB_TEST_EXPORTS") == "1":
            pytest.fail("ETHLIB_TEST_EXPORTS=1, but the extension holds no module of the tests")
        pytest.skip("the extension was not built for the tests")
    return module


@pytest.mark.parametrize(
    ("entry", "tests"),
    [pytest.param(m, False, id=as_str(m, "method")) for m in CONTRACT]
    + [pytest.param(m, True, id=f"tests-{as_str(m, 'method')}") for m in TEST_CONTRACT],
)
def test_method_matches_contract(entry: JsonValue, tests: bool) -> None:
    name, signature = as_str(entry, "method"), as_str(entry, "signature")
    method = getattr(_test_module() if tests else _native, name)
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


def test_test_contract_covers_every_method_of_the_tests() -> None:
    module = _test_module()
    methods = {name for name in dir(module) if callable(getattr(module, name))}
    assert methods == {as_str(m, "method") for m in TEST_CONTRACT}


def test_no_method_of_the_tests_is_in_the_contract() -> None:
    # The public contract names no method of the module of the tests.
    assert TEST_CONTRACT
    assert {as_str(m, "method") for m in TEST_CONTRACT}.isdisjoint(
        as_str(m, "method") for m in CONTRACT
    )


def test_contract_covers_every_constant() -> None:
    constants = {name for name in dir(_native) if type(getattr(_native, name)) is int}
    assert constants == {as_str(constant) for constant in as_list(DOCUMENT, "constants")}


@pytest.mark.parametrize("tests", [False, True], ids=["extension", "tests"])
def test_stub_declares_exactly_the_module_names(tests: bool) -> None:
    module = _test_module() if tests else _native
    stub_name = "_test_exports.pyi" if tests else "_native.pyi"
    stub = ast.parse((Path(_native.__file__).parent / stub_name).read_text())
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
    assert declared == {name for name in dir(module) if not name.startswith("__")}
