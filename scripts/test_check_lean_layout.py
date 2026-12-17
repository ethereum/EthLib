"""Tests of `check_lean_layout.py` on planted Lean text and on a small git repository."""

import contextlib
import io
import os
import tempfile
import unittest
from pathlib import Path
from unittest import mock

import check_lean_layout as layout
from git_repository import GitRepositoryTestCase

URL = "https://example.org/" + "a" * 120


def lines_of(text: str, changed: set[int] | None = None) -> list[int]:
    return [f.line for f in layout.check_text("T.lean", text, changed)]


def pairs(text: str, changed: set[int] | None = None) -> list[int]:
    return [
        f.line for f in layout.check_text("T.lean", text, changed) if "sentence lines" in f.message
    ]


def wraps(text: str, changed: set[int] | None = None) -> list[int]:
    return [f.line for f in layout.check_text("T.lean", text, changed) if "runs onto" in f.message]


def statements(text: str, changed: set[int] | None = None) -> list[int]:
    return [f.line for f in layout.check_text("T.lean", text, changed) if "no comment" in f.message]


LONG = "theorem t\n" + "    (h : True)\n" * 6 + "    : True := by\n  trivial\n"
COMMENTED = "theorem t\n    -- A fact.\n" + "    (h : True)\n" * 6 + "    : True := by\n  trivial\n"
SHORT = "theorem t\n" + "    (h : True)\n" * 5 + "    : True := by\n  trivial\n"


class StatementComments(unittest.TestCase):
    def test_long_statement_without_comment(self):
        self.assertEqual(statements(LONG), [1])

    def test_comment_line_satisfies(self):
        self.assertEqual(statements(COMMENTED), [])

    def test_short_statement(self):
        self.assertEqual(statements(SHORT), [])

    def test_modifiers_and_attributes(self):
        self.assertEqual(statements("@[simp] private " + LONG), [1])

    def test_only_changed_statements(self):
        self.assertEqual(statements(LONG, {10}), [])
        self.assertEqual(statements(LONG, {4}), [1])

    def test_proof_lines_do_not_count(self):
        text = "theorem t (h : True) : True := by\n" + "  trivial\n" * 10
        self.assertEqual(statements(text), [])

    def test_structure_instance_fields_do_not_count(self):
        text = "theorem t : S where\n" + "  f := trivial\n" * 10
        self.assertEqual(statements(text), [])


class LineLength(unittest.TestCase):
    def test_limit(self):
        self.assertEqual(lines_of("x" * 100), [])
        self.assertEqual(lines_of("x" * 101), [1])

    def test_counts_characters_not_bytes(self):
        self.assertEqual(lines_of("α" * 100), [])
        self.assertEqual(lines_of("α" * 101), [1])

    def test_only_changed_lines(self):
        text = "x" * 101 + "\n" + "y" * 101
        self.assertEqual(lines_of(text, {2}), [2])
        self.assertEqual(lines_of(text, set()), [])

    def test_url_alone(self):
        for line in (
            URL,
            "  " + URL,
            "-- " + URL,
            "/-- " + URL + " -/",
            "/-! " + URL,
            "<" + URL + ">",
            "[draft]: " + URL,
        ):
            with self.subTest(line=line):
                self.assertEqual(lines_of(line), [])

    def test_url_in_a_sentence(self):
        self.assertEqual(lines_of(f"-- See [the draft]({URL}).", {1}), [1])
        self.assertEqual(lines_of(f'def x := "{URL}"', {1}), [1])


class CommentLayout(unittest.TestCase):
    def test_touching_sentences(self):
        self.assertEqual(pairs("/-- One.\nTwo.\nThree. -/\ndef x := 1"), [2, 3])
        self.assertEqual(pairs("/-!\n# Title\n\nOne.\nTwo.\n-/"), [5])

    def test_separated_sentences(self):
        self.assertEqual(pairs("/-- One.\n\nTwo. -/\ndef x := 1"), [])
        self.assertEqual(pairs("/-!\n# Title\nOne.\n\nTwo.\n-/"), [])

    def test_lists_tables_and_links(self):
        text = (
            "/-!\nThe rules:\n- one\n- two,\n  continued\n1. three\n\n| a | b |\n| c | d |\n\n"
            f"See the draft.\n[draft]: {URL}\n{URL}\n-/"
        )
        self.assertEqual(pairs(text), [])

    def test_code_blocks(self):
        fenced = "/-!\nText.\n\n```\nlet a := 1\nlet b := 2\n```\n-/"
        indented = "/-!\nText.\n\n    let a := 1\n    let b := 2\n-/"
        self.assertEqual(pairs(fenced), [])
        self.assertEqual(pairs(indented), [])

    def test_line_comments(self):
        self.assertEqual(pairs("-- One.\n-- Two.\ndef x := 1"), [2])
        self.assertEqual(pairs("-- One.\n--\n-- Two.\ndef x := 1"), [])
        self.assertEqual(pairs("  -- One.\n  -- Two.\ndef x := 1"), [2])

    def test_line_comments_apart(self):
        self.assertEqual(pairs("def x := 1 -- One.\n-- Two.\ndef y := 2"), [])
        self.assertEqual(pairs("-- One.\ndef x := 1\n-- Two."), [])
        self.assertEqual(pairs("-- One.\n\n-- Two."), [])

    def test_decorative_line(self):
        self.assertEqual(pairs("-- One.\n-- ------"), [])

    def test_nested_block_comment(self):
        self.assertEqual(lines_of("/- One. /- inner. -/\nTwo. -/"), [2])

    def test_strings_and_characters(self):
        self.assertEqual(pairs('def s := "-- One.\n-- Two."'), [])
        self.assertEqual(pairs('def s := r#"/- One.\nTwo. -/"#'), [])
        self.assertEqual(pairs("def c := '\"'\n-- One.\n-- Two."), [3])
        self.assertEqual(pairs("def x' := 1\n-- One.\n-- Two."), [3])

    def test_only_changed_pairs(self):
        text = "/-- One.\nTwo.\n\nThree.\nFour. -/\ndef x := 1"
        self.assertEqual(pairs(text, {4}), [5])
        self.assertEqual(pairs(text, {5}), [5])
        self.assertEqual(pairs(text, {3, 6}), [])


# The two wrapped sentences of the network fork identifier that the rule was written for.
FORK_ID_LINK = (
    "/-- The header of that block has the timestamp 0, as\n"
    "[`genesishashestest.json`](https://github.com/ethereum/tests/blob/c67e/genesishashestest.json)\n"
    "of the Ethereum tests holds it. -/\ndef x := 1"
)
FORK_ID_RULE = (
    "/-!\nEIP-6122 says that a node need not tell the two apart, but rule 1a must: it compares the"
    " next\nfork of a peer with the local head.\n-/"
)


WRAP_MESSAGE = "sentence runs onto this line; give each sentence a line of its own"
PAIR_MESSAGE = "comment has two sentence lines in a row; put a blank line between them"


class WrappedSentences(unittest.TestCase):
    def test_fork_id_examples(self):
        self.assertEqual(wraps(FORK_ID_LINK), [2, 3])
        self.assertEqual(wraps(FORK_ID_RULE), [3])
        # The wrap is not also reported as two touching sentence lines.
        self.assertEqual(pairs(FORK_ID_RULE), [])

    def test_split_sentences_and_reference_links(self):
        split = (
            "/-!\nEIP-6122 says that a node need not tell the two apart.\n\n"
            "Rule 1a must, since it compares a peer's next fork with the local head.\n-/"
        )
        reference = (
            "/-- The header of that block has the timestamp 0, as [the file][genesis] holds it."
            f"\n\n[genesis]: {URL}\n[other]: {URL} -/\ndef x := 1"
        )
        self.assertEqual(wraps(split), [])
        self.assertEqual(wraps(reference), [])

    def test_sentence_end(self):
        for end in (".", "?", "!", ":", ".)", ".`", ".*", '."', ".]"):
            with self.subTest(end=end):
                self.assertEqual(wraps(f"/-- One{end}\nTwo. -/\ndef x := 1"), [])
        self.assertEqual(wraps("/-- One,\nTwo. -/\ndef x := 1"), [2])
        self.assertEqual(wraps("/-- One\nmore\nand more. -/\ndef x := 1"), [2, 3])

    def test_list_items(self):
        self.assertEqual(wraps("/-!\n- one\n- two,\n  continued.\n1. three\n-/"), [4])
        # Each sentence of an item on a line of its own is not a wrap.
        self.assertEqual(wraps("/-!\n- One.\n  Two.\n- Three.\n-/"), [])
        self.assertEqual(wraps("/-!\nThe rules\n- one\n- two\n-/"), [])

    def test_blocks_that_are_not_prose(self):
        fenced = "/-!\nText\n```\nlet a := 1\nlet b := 2\n```\nMore\n-/"
        indented = "/-!\nText\n\n    let a := 1\n    let b := 2\n-/"
        table = "/-!\n| a | b\n| c | d\n-/"
        heading = "/-!\n# Title\nText.\n-/"
        self.assertEqual(wraps(fenced), [])
        self.assertEqual(wraps(indented), [])
        self.assertEqual(wraps(table), [])
        self.assertEqual(wraps(heading), [])
        self.assertEqual(wraps("-- One\n-- ------"), [])

    def test_line_comments(self):
        self.assertEqual(wraps("  -- One sentence that\n  -- goes on.\ndef x := 1"), [2])
        self.assertEqual(wraps("def x := 1 -- One\n-- Two."), [])
        self.assertEqual(wraps('def s := "-- One\n-- Two."'), [])
        # An equation aligned under the line above is code, not a wrapped sentence.
        self.assertEqual(wraps("  -- a * v = b * v + c\n  --       = d\ndef x := 1"), [])

    def test_only_changed_pairs(self):
        text = "/-- One\ntwo.\n\nThree\nfour. -/\ndef x := 1"
        self.assertEqual(wraps(text, {1}), [2])
        self.assertEqual(wraps(text, {5}), [5])
        self.assertEqual(wraps(text, {3, 6}), [])

    def test_rules(self):
        text = "x" * 101 + "\n/-- One\ntwo.\nThree. -/\ndef x := 1"
        messages = [f.message for f in layout.check_text("T.lean", text, None, ("wrap",))]
        self.assertEqual(len(messages), 1)
        self.assertIn("runs onto", messages[0])
        self.assertEqual(len(layout.check_text("T.lean", text, None, ("length",))), 1)
        self.assertEqual(len(layout.check_text("T.lean", text, None)), 3)


class ChangedLines(GitRepositoryTestCase):
    def run_main(self, *args: str) -> tuple[int, list[str]]:
        out = io.StringIO()
        with mock.patch.object(layout, "ROOT", self.root), contextlib.redirect_stdout(out):
            status = layout.main(["check_lean_layout.py", *args])
        return status, out.getvalue().splitlines()

    def test_branch(self):
        old = "x" * 101 + "\n/-- One.\nTwo. -/\ndef x := 1\n"
        self.commit({"Old.lean": old, "Doc.md": "y" * 101 + "\n"})
        self.git("checkout", "-q", "-b", "topic")
        self.commit(
            {
                "Old.lean": old + "-- Three.\n",
                "New.lean": "-- One.\n-- Two.\n",
                "Doc.md": "y" * 102 + "\n",
            }
        )
        self.assertEqual(
            self.run_main("--base", "base"),
            (1, [f"New.lean:2: {PAIR_MESSAGE}", "1 layout finding(s)."]),
        )

    def test_git_settings_of_the_checkout_change_nothing(self):
        self.commit({"Old.lean": "def x := 1\n", "Café.lean": "def y := 1\n"})
        self.write({"Old.lean": "def x := 1\n" + "z" * 101 + "\n", "Café.lean": "-- A.\n-- B.\n"})
        expected = (
            1,
            [
                f"Café.lean:2: {PAIR_MESSAGE}",
                "Old.lean:2: line has 101 characters, more than 100",
                "2 layout finding(s).",
            ],
        )
        for option in ("diff.noprefix", "diff.mnemonicPrefix", "core.quotePath"):
            with self.subTest(option=option):
                self.git("config", option, "true")
                try:
                    self.assertEqual(self.run_main("--base", "base"), expected)
                finally:
                    self.git("config", "--unset", option)

    def test_untracked_file(self):
        self.commit({"Old.lean": "def x := 1\n"})
        # A new file that is not added: `git diff` alone does not list it.
        self.write({"New.lean": "-- One.\n-- Two.\n" + "z" * 101 + "\n"})
        self.write({"Ignored.lean": "w" * 101 + "\n", ".gitignore": "Ignored.lean\n"})
        self.assertEqual(
            self.run_main("--base", "base"),
            (
                1,
                [
                    f"New.lean:2: {PAIR_MESSAGE}",
                    "New.lean:3: line has 101 characters, more than 100",
                    "2 layout finding(s).",
                ],
            ),
        )

    def test_a_link_is_never_read(self):
        # The target lies outside the checkout, where the check has nothing to read.
        with tempfile.TemporaryDirectory() as outside:
            target = Path(outside) / "Outside.lean"
            target.write_text("o" * 101 + "\n")
            self.commit({"Old.lean": "def x := 1\n"})
            (self.root / "Link.lean").symlink_to(target)
            self.git("add", "Link.lean")
            self.assertEqual(self.run_main("--base", "base"), (0, ["No layout findings."]))
            self.git("commit", "-q", "-m", "link")
            self.assertEqual(self.run_main("--all"), (0, ["No layout findings."]))

    def test_a_tracked_file_deleted_from_the_working_tree_is_not_read(self):
        self.commit({"Gone.lean": "-- One\n-- two.\n", "Kept.lean": "def x := 1\n"})
        (self.root / "Gone.lean").unlink()
        self.assertEqual(self.run_main("--all"), (0, ["No layout findings."]))

    def test_a_missing_file_named_on_the_command_line_fails(self):
        with self.assertRaises(FileNotFoundError):
            self.run_main(str(self.root / "Missing.lean"))

    def test_a_missing_base_is_a_usage_error(self):
        stderr = io.StringIO()
        with self.assertRaises(SystemExit) as raised, contextlib.redirect_stderr(stderr):
            self.run_main("--base", "missing")
        self.assertEqual(raised.exception.code, 2)
        self.assertEqual(
            stderr.getvalue().splitlines()[-1].partition(": error: ")[2],
            "git merge-base --end-of-options missing HEAD: fatal: Not a valid object name missing",
        )

    def test_all_tracked_files(self):
        self.commit({"Old.lean": "-- One\n-- two.\n" + "x" * 101 + "\n"})
        self.write({"Untracked.lean": "-- One\n-- two.\n"})
        expected = (1, [f"Old.lean:2: {WRAP_MESSAGE}", "1 layout finding(s)."])
        self.assertEqual(self.run_main("--all", "--rule", "wrap"), expected)
        # These variables would make the glob of the listing match no file.
        for variable in ("GIT_LITERAL_PATHSPECS", "GIT_NOGLOB_PATHSPECS"):
            with self.subTest(variable=variable), mock.patch.dict(os.environ, {variable: "1"}):
                self.assertEqual(self.run_main("--all", "--rule", "wrap"), expected)


if __name__ == "__main__":
    unittest.main()
