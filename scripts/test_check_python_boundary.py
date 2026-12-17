"""Tests of `check_python_boundary.py` on small repositories in a temporary directory."""

import contextlib
import io
import os
import subprocess
import tempfile
import typing
import unittest
from pathlib import Path
from unittest import mock

import check_python_boundary as boundary

WRAPPER = "bindings/python/ethlib/a/__init__.py"

# Every conversion that the check finds, one per line.
# The imports are outside every function, and each other conversion is in a function of its own.
CONVERSIONS = """\
import json
import struct
from struct import pack
from json import loads
import json.decoder
import codecs


def read(out):
    return int.from_bytes(out, "little")


def write(n):
    return n.to_bytes(8, "little")


def unhex(text):
    return bytes.fromhex(text)


def tohex(data):
    return data.hex()


def split(out):
    return out[:32]


def pick(out):
    return out[1:, 0]


def build(code):
    return bytes([code])


def build_array(code):
    return bytearray(code)


def concat(items):
    return b"".join(items)


def name(raw):
    return raw.decode()


def label(text):
    return text.encode("ascii", errors="strict")


def view(data):
    return memoryview(data)


def text(raw):
    return str(raw, "utf-8")
"""

# Code that converts nothing by hand.
CLEAN = """\
from ethlib.cryptography import _native
from ethlib.serialization import rlp

from . import json

def call(data: bytes, read: dict[str, int]) -> list[bytes]:
    empty = bytes()
    words = ", ".join(["a", "b"])
    item = rlp.encode([data])
    return [_native.f(data, read["head"], empty, words, item, rlp.decode(item), str(data))]
"""

NESTED = """\
def outer(out):
    def inner(at):
        return out[at:]

    return inner(0)
"""

MODULE_LEVEL = "HEAD = b'abc'[:2]\n"

METHOD = """\
class Reader:
    HEAD = b"abc"[:1]

    def read(self, out):
        return out[1:]
"""


def problem(line: int, function: str, rule: boundary.Rule, path: str = WRAPPER) -> str:
    what = boundary.RULES[rule]
    return (
        f"{path}:{line}: {function} {what} ({rule}); pass a typed value to the native call instead"
    )


def git(root: Path, *args: str) -> None:
    subprocess.run(["git", *args], cwd=root, check=True, capture_output=True)


def write(root: Path, files: dict[str, str]) -> None:
    for name, text in files.items():
        path = root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")


class CheckAll(unittest.TestCase):
    def run_check(self, files: dict[str, str]) -> list[str]:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            git(root, "init", "--quiet")
            write(root, files)
            return boundary.check_all(root)

    def test_aggregate_verification_still_checks_arguments(self) -> None:
        code = (
            "py_lean_pq.Aggregate.from_bytes(proof, claims)\n"
            "py_lean_pq.Aggregate.from_bytes(proof[1:], int.from_bytes(x))\n"
            "other.Aggregate.from_bytes(proof, claims)\n"
        )
        self.assertEqual(
            self.run_check({WRAPPER: code}),
            [
                problem(2, "<module>", "from_bytes"),
                problem(2, "<module>", "slice"),
                problem(3, "<module>", "from_bytes"),
            ],
        )

    def test_every_rule_is_found(self) -> None:
        self.assertEqual(
            self.run_check({WRAPPER: CONVERSIONS}),
            [
                problem(1, "<module>", "json"),
                problem(2, "<module>", "struct"),
                problem(3, "<module>", "struct"),
                problem(4, "<module>", "json"),
                problem(5, "<module>", "json"),
                problem(6, "<module>", "text"),
                problem(10, "read", "from_bytes"),
                problem(14, "write", "to_bytes"),
                problem(18, "unhex", "fromhex"),
                problem(22, "tohex", "hex"),
                problem(26, "split", "slice"),
                problem(30, "pick", "slice"),
                problem(34, "build", "bytes"),
                problem(38, "build_array", "bytes"),
                problem(42, "concat", "join"),
                problem(46, "name", "text"),
                problem(50, "label", "text"),
                problem(54, "view", "memoryview"),
                problem(58, "text", "text"),
            ],
        )

    def test_every_rule_has_a_message(self) -> None:
        self.assertEqual(set(boundary.RULES), set(typing.get_args(boundary.Rule.__value__)))

    def test_clean_code_passes(self) -> None:
        self.assertEqual(self.run_check({WRAPPER: CLEAN}), [])

    def test_a_nested_function_is_named_after_its_outer_function(self) -> None:
        self.assertEqual(self.run_check({WRAPPER: NESTED}), [problem(3, "outer.inner", "slice")])

    def test_a_method_is_named_after_its_class(self) -> None:
        self.assertEqual(
            self.run_check({WRAPPER: METHOD}),
            [problem(2, "Reader", "slice"), problem(5, "Reader.read", "slice")],
        )

    def test_code_outside_functions_is_named_module(self) -> None:
        self.assertEqual(self.run_check({WRAPPER: MODULE_LEVEL}), [problem(1, "<module>", "slice")])

    def test_files_outside_the_package_are_skipped(self) -> None:
        files = {"bindings/python/tests/test_a.py": CONVERSIONS, "scripts/a.py": CONVERSIONS}
        self.assertEqual(self.run_check(files), [])

    def test_an_allowlisted_conversion_passes(self) -> None:
        allowed = f"# A comment.\n\n{WRAPPER} outer.inner slice\n"
        files = {WRAPPER: NESTED, str(boundary.ALLOWLIST): allowed}
        self.assertEqual(self.run_check(files), [])

    def test_an_entry_covers_only_its_rule(self) -> None:
        files = {WRAPPER: NESTED, str(boundary.ALLOWLIST): f"{WRAPPER} outer.inner json\n"}
        self.assertEqual(
            self.run_check(files),
            [
                problem(3, "outer.inner", "slice"),
                f"{boundary.ALLOWLIST}: {WRAPPER} outer.inner json matches nothing;"
                " remove the entry",
            ],
        )

    def test_a_stale_entry_fails(self) -> None:
        files = {WRAPPER: CLEAN, str(boundary.ALLOWLIST): f"{WRAPPER} call slice\n"}
        self.assertEqual(
            self.run_check(files),
            [f"{boundary.ALLOWLIST}: {WRAPPER} call slice matches nothing; remove the entry"],
        )

    def test_a_malformed_entry_fails(self) -> None:
        files = {str(boundary.ALLOWLIST): f"{WRAPPER} call\n{WRAPPER} call shift\n"}
        self.assertEqual(
            self.run_check(files),
            [
                f"{boundary.ALLOWLIST}:1: expected `path function rule` with a rule in"
                f" {sorted(boundary.RULES)}, got {WRAPPER + ' call'!r}",
                f"{boundary.ALLOWLIST}:2: expected `path function rule` with a rule in"
                f" {sorted(boundary.RULES)}, got {WRAPPER + ' call shift'!r}",
            ],
        )


class Usage(unittest.TestCase):
    def test_outside_a_repository_is_a_usage_error(self) -> None:
        environment = {"LC_ALL": "C", "LANGUAGE": "C", "GIT_CEILING_DIRECTORIES": "/"}
        stderr = io.StringIO()
        with (
            tempfile.TemporaryDirectory() as directory,
            mock.patch.dict(os.environ, environment),
            mock.patch.object(boundary, "ROOT", Path(directory)),
            contextlib.redirect_stderr(stderr),
            self.assertRaises(SystemExit) as raised,
        ):
            boundary.main(["check_python_boundary.py"])
        self.assertEqual(raised.exception.code, 2)
        self.assertEqual(
            stderr.getvalue().splitlines()[-1].partition(": error: ")[2],
            "git ls-files -z --cached --others --exclude-standard -- 'bindings/python/ethlib/*.py':"
            " fatal: not a git repository (or any of the parent directories): .git",
        )


if __name__ == "__main__":
    unittest.main()
