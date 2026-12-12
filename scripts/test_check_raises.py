"""Tests of `check_raises.py` on small repositories in a temporary directory."""

import contextlib
import io
import os
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest import mock

import check_raises

HELPER = """\
import re

import pytest


def raises(exception, message):
    return pytest.raises(exception, match=rf"\\A{re.escape(message)}\\Z")
"""

THROUGH_HELPER = """\
from raising import raises


def test_a():
    with raises(ValueError, "bad length: 3"):
        int("x")
"""

FRAGMENT = """\
import pytest


def test_a():
    with pytest.raises(ValueError, match=r"length"):
        int("x")
"""

NO_MATCH = """\
import pytest


def test_a():
    with pytest.raises(ValueError):
        int("x")
"""

ALIASED = """\
import pytest as pt


def test_a():
    with pt.raises(ValueError, match=r"\\Abad\\Z"):
        int("x")
"""

FROM_IMPORT = """\
from pytest import RaisesExc, raises


def test_a():
    with raises(ValueError):
        int("x")
"""

UNCALLED = """\
import pytest

expect = pytest.raises
"""

NOT_A_CALL = """\
# pytest.raises(ValueError) in a comment is not a use.
TEXT = "pytest.raises(ValueError, match='x')"


def test_a(excinfo):
    excinfo.raises(ValueError)
"""

RUNNER = """\
import pytest


def run_case(case):
    with pytest.raises(ValueError) as error:
        int(case)
    assert case.names(str(error.value))


def other(case):
    with pytest.raises(ValueError):
        int(case)
"""

RUNNER_FRAGMENT = """\
import pytest


def run_case(case):
    with pytest.raises(ValueError, match="length"):
        int(case)
"""

SAME_NAME = """\
import pytest as pt


def run_case():
    with pt.raises(ValueError):
        pass


class Runner:
    def run_case(self):
        with pt.raises(ValueError):
            pass


def outer():
    async def run_case():
        with pt.raises(ValueError):
            pass
"""

SHAPED = """\
from raising import raises_shape


def test_a(n):
    with raises_shape(ValueError, "decoding: inputTooShort {n} {n}"):
        int("x")
    with raises_shape(ValueError, f"decoding: field {n}: wrongLength 20 {{n}}"):
        int("x")
"""


def shape_case(template: str) -> str:
    call = f"with raises_shape(ValueError, {template!r}):\n    pass\n"
    return "from raising import raises_shape\n\n" + call


SHAPE_ELSEWHERE = """\
from helpers import raises_shape
"""

SHAPE_DEFINED = """\
def raises_shape(exception, template):
    return exception
"""

ALLOWED = "runner.py run_case: the vectors name no message\n"


def problem(path: str, line: int, what: str) -> str:
    return f"{path}:{line}: {what}; expect an exception with raises() of raising.py"


class CheckRaises(unittest.TestCase):
    def run_check(self, files: dict[str, str]) -> list[str]:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            subprocess.run(["git", "init", "--quiet"], cwd=root, check=True)
            for name, text in files.items():
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text, encoding="utf-8")
            return check_raises.check(root)

    def test_the_helper_and_its_callers_pass(self) -> None:
        files = {
            str(check_raises.HELPER): HELPER,
            "bindings/python/tests/a/test_a.py": THROUGH_HELPER,
        }
        self.assertEqual(self.run_check(files), [])

    def test_a_fragment_fails(self) -> None:
        self.assertEqual(
            self.run_check({"bindings/python/tests/a/test_a.py": FRAGMENT}),
            [problem("bindings/python/tests/a/test_a.py", 5, "calls pytest.raises")],
        )

    def test_a_call_without_match_fails(self) -> None:
        self.assertEqual(
            self.run_check({"scripts/test_b.py": NO_MATCH}),
            [problem("scripts/test_b.py", 5, "calls pytest.raises")],
        )

    def test_an_alias_of_pytest_fails(self) -> None:
        self.assertEqual(
            self.run_check({"test_c.py": ALIASED}), [problem("test_c.py", 5, "calls pt.raises")]
        )

    def test_an_import_from_pytest_fails(self) -> None:
        self.assertEqual(
            self.run_check({"test_d.py": FROM_IMPORT}),
            [
                problem("test_d.py", 1, "imports RaisesExc from pytest"),
                problem("test_d.py", 1, "imports raises from pytest"),
            ],
        )

    def test_a_reference_without_a_call_fails(self) -> None:
        self.assertEqual(
            self.run_check({"conftest.py": UNCALLED}),
            [problem("conftest.py", 3, "uses pytest.raises")],
        )

    def test_text_and_other_objects_pass(self) -> None:
        self.assertEqual(self.run_check({"test_e.py": NOT_A_CALL}), [])

    def test_the_helper_elsewhere_fails(self) -> None:
        self.assertEqual(
            self.run_check({"bindings/python/raising.py": HELPER}),
            [
                problem("bindings/python/raising.py", 7, "calls pytest.raises"),
                "bindings/python/raising.py:6: defines raises; import it from raising",
            ],
        )

    def test_ignored_files_are_skipped(self) -> None:
        files = {
            ".gitignore": "build/\nvenv/\n",
            "build/lib/test_f.py": NO_MATCH,
            "venv/lib/test_g.py": NO_MATCH,
        }
        self.assertEqual(self.run_check(files), [])

    def test_every_file_is_reported_in_order(self) -> None:
        files = {"b/test_h.py": NO_MATCH, "a/test_i.py": FRAGMENT}
        self.assertEqual(
            [problem.split(":")[0] for problem in self.run_check(files)],
            ["a/test_i.py", "b/test_h.py"],
        )

    def test_an_allowlisted_function_passes_only_with_a_bare_call(self) -> None:
        files = {str(check_raises.ALLOWLIST): ALLOWED, "runner.py": RUNNER}
        self.assertEqual(self.run_check(files), [problem("runner.py", 11, "calls pytest.raises")])

    def test_an_allowlisted_function_with_a_pattern_fails(self) -> None:
        files = {str(check_raises.ALLOWLIST): ALLOWED, "runner.py": RUNNER_FRAGMENT}
        self.assertEqual(
            self.run_check(files),
            [
                problem("runner.py", 5, "calls pytest.raises"),
                "scripts/check_raises_allowlist.txt: runner.py run_case has no bare pytest.raises"
                " call; remove the entry",
            ],
        )

    def test_only_a_bare_raises_call_uses_an_entry(self) -> None:
        for matcher, argument in (
            ("RaisesExc", "ValueError"),
            ("RaisesGroup", "ValueError"),
            ("raises", "*args"),
            ("raises", "ValueError, int, 'x'"),
        ):
            with self.subTest(matcher=matcher):
                source = f"""\
import pytest as pt

def run_case(*args):
    with pt.{matcher}({argument}):
        pass
"""
                files = {str(check_raises.ALLOWLIST): ALLOWED, "runner.py": source}
                self.assertEqual(
                    self.run_check(files),
                    [
                        problem("runner.py", 4, f"calls pt.{matcher}"),
                        "scripts/check_raises_allowlist.txt: runner.py run_case has no bare"
                        " pytest.raises call; remove the entry",
                    ],
                )

    def test_a_method_and_a_nested_function_need_their_own_entries(self) -> None:
        files = {str(check_raises.ALLOWLIST): ALLOWED, "runner.py": SAME_NAME}
        self.assertEqual(
            self.run_check(files),
            [
                problem("runner.py", 11, "calls pt.raises"),
                problem("runner.py", 17, "calls pt.raises"),
            ],
        )

    def test_an_entry_can_name_a_method_or_a_nested_function(self) -> None:
        allowed = (
            "runner.py Runner.run_case: the vectors name no message\n"
            "runner.py outer.run_case: the vectors name no message\n"
        )
        files = {str(check_raises.ALLOWLIST): ALLOWED + allowed, "runner.py": SAME_NAME}
        self.assertEqual(self.run_check(files), [])

    def test_an_entry_applies_only_to_the_named_function_body(self) -> None:
        source = """\
import pytest

class run_case:
    check = pytest.raises(ValueError)

@decorate(pytest.raises(ValueError))
def run_case(check=pytest.raises(ValueError)):
    callback = lambda: pytest.raises(ValueError)
    with pytest.raises(ValueError):
        pass
"""
        files = {str(check_raises.ALLOWLIST): ALLOWED, "runner.py": source}
        self.assertEqual(
            self.run_check(files),
            [problem("runner.py", line, "calls pytest.raises") for line in (4, 6, 7, 8)],
        )

    def test_a_nested_definition_keeps_its_parts_in_the_listed_function(self) -> None:
        source = """\
import pytest

def run_case():
    @decorate(pytest.raises(ValueError))
    def inner(check=pytest.raises(ValueError)):
        with pytest.raises(ValueError):
            pass
    callback = lambda check=pytest.raises(ValueError): check
"""
        files = {str(check_raises.ALLOWLIST): ALLOWED, "runner.py": source}
        self.assertEqual(self.run_check(files), [problem("runner.py", 6, "calls pytest.raises")])

    def test_a_lambda_default_outside_a_function_fails(self) -> None:
        source = """\
import pytest

callback = lambda check=pytest.raises(ValueError): check

def run_case():
    with pytest.raises(ValueError):
        pass
"""
        files = {str(check_raises.ALLOWLIST): ALLOWED, "runner.py": source}
        self.assertEqual(self.run_check(files), [problem("runner.py", 3, "calls pytest.raises")])

    def test_a_default_and_a_body_on_one_line_have_separate_scopes(self) -> None:
        source = """\
import pytest

def run_case(check=pytest.raises(ValueError)): return pytest.raises(ValueError)
"""
        files = {str(check_raises.ALLOWLIST): ALLOWED, "runner.py": source}
        self.assertEqual(self.run_check(files), [problem("runner.py", 3, "calls pytest.raises")])

    def test_a_stale_entry_fails(self) -> None:
        files = {str(check_raises.ALLOWLIST): ALLOWED, "runner.py": THROUGH_HELPER}
        self.assertEqual(
            self.run_check(files),
            [
                "scripts/check_raises_allowlist.txt: runner.py run_case has no bare pytest.raises"
                " call; remove the entry"
            ],
        )

    def test_an_entry_without_a_reason_fails(self) -> None:
        files = {str(check_raises.ALLOWLIST): "# A comment.\n\nrunner.py run_case:\n"}
        self.assertEqual(
            self.run_check(files),
            [
                "scripts/check_raises_allowlist.txt:3: an entry is `path function: reason`,"
                " on one line"
            ],
        )

    def test_a_template_of_text_and_numbers_passes(self) -> None:
        self.assertEqual(self.run_check({"test_j.py": SHAPED}), [])

    def test_a_template_with_an_alternation_fails(self) -> None:
        self.assertEqual(
            self.run_check({"test_k.py": shape_case("inputTooShort|trailingBytes {n}")}),
            ["test_k.py:3: gives raises_shape a template beyond text and {n}"],
        )

    def test_a_template_with_a_wildcard_fails(self) -> None:
        self.assertEqual(
            self.run_check({"test_l.py": shape_case("decoding: .*")}),
            ["test_l.py:3: gives raises_shape a template beyond text and {n}"],
        )

    def test_a_template_with_a_regex_fails(self) -> None:
        for template in ("field \\d+: listAsBytes", "wrongLength {m}", "a{2}"):
            with self.subTest(template=template):
                self.assertEqual(
                    self.run_check({"test_m.py": shape_case(template)}),
                    ["test_m.py:3: gives raises_shape a template beyond text and {n}"],
                )

    def test_raises_shape_from_another_module_fails(self) -> None:
        self.assertEqual(
            self.run_check({"test_n.py": SHAPE_ELSEWHERE}),
            ["test_n.py:1: imports raises_shape from helpers"],
        )

    def test_raises_shape_defined_outside_the_helper_fails(self) -> None:
        self.assertEqual(
            self.run_check({"test_o.py": SHAPE_DEFINED}),
            ["test_o.py:1: defines raises_shape; import it from raising"],
        )


class Usage(unittest.TestCase):
    def test_outside_a_repository_prints_what_git_says(self) -> None:
        environment = {"LC_ALL": "C", "LANGUAGE": "C", "GIT_CEILING_DIRECTORIES": "/"}
        stderr = io.StringIO()
        with (
            tempfile.TemporaryDirectory() as directory,
            mock.patch.dict(os.environ, environment),
            mock.patch.object(check_raises, "ROOT", Path(directory)),
            contextlib.redirect_stderr(stderr),
        ):
            status = check_raises.main()
        self.assertEqual(
            (status, stderr.getvalue()),
            (
                2,
                "git ls-files -z --cached --others --exclude-standard -- '*.py':"
                " fatal: not a git repository (or any of the parent directories): .git\n",
            ),
        )


if __name__ == "__main__":
    unittest.main()
