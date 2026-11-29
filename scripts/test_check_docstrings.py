"""Tests of `check_docstrings.py` on small repositories in a temporary directory."""

import contextlib
import io
import os
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest import mock

import check_docstrings

ONE_LINE = '''\
"""The one line of a module."""


def f():
    """
    The summary of a function.

    One sentence on its line.
    Another sentence on its line.

    A list:

    - an item without a full stop
    - another item;
    1. a numbered item

    ```text
    a fenced block, whose lines
    wrap freely
    ```

    An indented block:

        code that wraps
        freely

    >>> f()
    |a table|row|
    https://example.org/a/link
    """


class A:
    """A class on one line."""
'''

MODULE_LINES = '''\
"""
The first line of a module.

A second paragraph.
"""
'''

MODULE_QUOTES_APART = '''\
"""
The one sentence of a module, apart from its quotes.
"""
'''

MODULE_SPLIT = '''"""The first line of a module,
and the rest of its sentence."""
'''

WRAPPED = '''\
def f():
    """
    The summary of a function.

    A sentence that runs past the end of its line and
    wraps onto the next one.
    """
'''

WRAPPED_INDENTED_SUMMARY = '''\
def f():
    """    A summary that runs
    onto a second line."""
'''

WRAPPED_ITEM = '''\
class A:
    """
    A class.

    - an item that runs past the end of its line and
      wraps onto the next one
    """

    def g(self):
        """A method that wraps its summary
        onto a second line."""
'''


class CheckDocstrings(unittest.TestCase):
    def run_check(self, files: dict[str, str]) -> list[str]:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            subprocess.run(["git", "init", "--quiet"], cwd=root, check=True)
            for name, text in files.items():
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text, encoding="utf-8")
            return check_docstrings.check(root)

    def test_one_line_headers_and_unwrapped_sentences_pass(self) -> None:
        self.assertEqual(self.run_check({"a.py": ONE_LINE}), [])

    def test_a_module_without_a_docstring_passes(self) -> None:
        self.assertEqual(self.run_check({"a.py": "X = 1\n"}), [])

    def test_a_module_docstring_of_several_lines_fails(self) -> None:
        self.assertEqual(
            self.run_check({"a.py": MODULE_LINES}),
            ["a.py:1: the module docstring has more than one line"],
        )

    def test_a_module_docstring_apart_from_its_quotes_fails(self) -> None:
        self.assertEqual(
            self.run_check({"a.py": MODULE_QUOTES_APART}),
            ["a.py:1: the module docstring has more than one line"],
        )

    def test_a_module_docstring_of_one_wrapped_sentence_fails(self) -> None:
        self.assertEqual(
            self.run_check({"a.py": MODULE_SPLIT}),
            ["a.py:1: the module docstring has more than one line"],
        )

    def test_a_wrapped_sentence_fails(self) -> None:
        self.assertEqual(
            self.run_check({"b/c.py": WRAPPED}),
            ["b/c.py:6: a sentence of the docstring of f wraps onto this line"],
        )

    def test_a_wrapped_item_and_a_wrapped_summary_fail(self) -> None:
        self.assertEqual(
            self.run_check({"d.py": WRAPPED_ITEM}),
            [
                "d.py:6: a sentence of the docstring of A wraps onto this line",
                "d.py:11: a sentence of the docstring of g wraps onto this line",
            ],
        )

    def test_an_indented_summary_that_wraps_fails(self) -> None:
        self.assertEqual(
            self.run_check({"a.py": WRAPPED_INDENTED_SUMMARY}),
            ["a.py:3: a sentence of the docstring of f wraps onto this line"],
        )

    def test_ignored_files_are_skipped(self) -> None:
        files = {
            ".gitignore": "build/\nvenv/\n",
            "build/lib/e.py": MODULE_LINES,
            "venv/lib/f.py": MODULE_LINES,
        }
        self.assertEqual(self.run_check(files), [])

    def test_every_file_is_reported_in_order(self) -> None:
        files = {"b/g.py": MODULE_LINES, "a/h.py": WRAPPED}
        self.assertEqual(
            [problem.split(":")[0] for problem in self.run_check(files)],
            ["a/h.py", "b/g.py"],
        )


class Usage(unittest.TestCase):
    def test_outside_a_repository_prints_what_git_says(self) -> None:
        environment = {"LC_ALL": "C", "LANGUAGE": "C", "GIT_CEILING_DIRECTORIES": "/"}
        stderr = io.StringIO()
        with (
            tempfile.TemporaryDirectory() as directory,
            mock.patch.dict(os.environ, environment),
            mock.patch.object(check_docstrings, "ROOT", Path(directory)),
            contextlib.redirect_stderr(stderr),
        ):
            status = check_docstrings.main()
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
