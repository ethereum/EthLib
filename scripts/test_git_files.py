"""Tests of `git_files.py` on small repositories in a temporary directory."""

import copy
import os
import pickle
import sys
import unittest
from unittest import mock

from git_files import GitError, _line_count, added_lines, git, listed_files, untracked_lines
from git_repository import GitRepositoryTestCase


def lean(path: str) -> bool:
    return path.endswith(".lean")


class AddedLines(GitRepositoryTestCase):
    def test_committed_staged_and_unstaged_lines(self) -> None:
        old = "a\nb\nc\n"
        self.commit({"Old.lean": old, "Doc.md": "y\n"})
        self.git("checkout", "-q", "-b", "topic")
        self.commit({"Old.lean": old + "d\n", "New.lean": "1\n2\n", "Doc.md": "z\n"})
        # A staged change, an unstaged one, and a new file that git does not track yet.
        self.write({"Staged.lean": "s\n"})
        self.git("add", "Staged.lean")
        self.write({"Old.lean": "A\nb\nc\nd\n", "Untracked.lean": "u\nv"})
        self.assertEqual(
            added_lines(self.root, "base", lean),
            {"New.lean": {1, 2}, "Old.lean": {1, 4}, "Staged.lean": {1}},
        )

    def test_lines_that_the_base_adds_after_the_fork_are_not_the_branch_s(self) -> None:
        self.commit({"Shared.lean": "a\nb\nc\n"})
        self.git("checkout", "-q", "-b", "topic")
        self.commit({"Shared.lean": "a\nb\nc\nd\n"})
        self.git("checkout", "-q", "base")
        self.commit({"Shared.lean": "A\nb\nc\n", "Master.lean": "m\n"})
        self.git("checkout", "-q", "topic")
        self.assertEqual(added_lines(self.root, "base", lean), {"Shared.lean": {4}})

    def test_deleted_files_and_removed_lines_add_nothing(self) -> None:
        self.commit({"Gone.lean": "a\n", "Shrunk.lean": "a\nb\n"})
        self.write({"Shrunk.lean": "a\n"})
        (self.root / "Gone.lean").unlink()
        self.assertEqual(added_lines(self.root, "base", lean), {"Shrunk.lean": set()})

    def test_a_rename_adds_only_the_lines_it_changes(self) -> None:
        self.commit({"Old Name.lean": "a\nb\nc\nd\n"})
        self.git("mv", "Old Name.lean", "New Name.lean")
        self.write({"New Name.lean": "a\nb\nc\nd\ne\n"})
        self.git("add", ".")
        self.assertEqual(added_lines(self.root, "base", lean), {"New Name.lean": {5}})

    def test_a_file_that_becomes_a_link_is_listed(self) -> None:
        self.commit({"Target.lean": "t\n", "Link.lean": "a\nb\n"})
        (self.root / "Link.lean").unlink()
        (self.root / "Link.lean").symlink_to("Target.lean")
        self.git("add", ".")
        # The new content of a link is the path that it holds, on one line.
        self.assertEqual(added_lines(self.root, "base", lean), {"Link.lean": {1}})

    def test_staging_a_new_file_changes_none_of_its_lines(self) -> None:
        self.commit({"Old.lean": "a\n"})
        texts = ["", "\n", "a", "a\nb", "a\nb\n", "a\r\nb\r\n", "a\rb\n", "\n\n\n"]
        for number, text in enumerate(texts):
            name = f"New{number}.lean"
            with self.subTest(text=text):
                (self.root / name).write_bytes(text.encode())
                untracked = untracked_lines(self.root, lean)[name]
                self.git("add", name)
                self.assertEqual(added_lines(self.root, "base", lean)[name], untracked)

    def test_git_settings_of_the_checkout_change_nothing(self) -> None:
        names = [
            "plain.lean",
            "space name.lean",
            "café.lean",
            'quote"name.lean',
            "line\nbreak.lean",
            "a[1].lean",
            "*.lean",
            ":(glob)magic.lean",
        ]
        self.commit({name: "a\nb\nc\nd\ne\n" for name in names} | {"Moved.lean": "m\nn\no\np\n"})
        self.write({name: "A\nb\nc\nd\nE\n" for name in names})
        self.git("mv", "Moved.lean", "Renamed.lean")
        # A byte that makes git take the file for binary, which shows no hunk without `--text`.
        self.write({"binary.lean": "A\0\nb\nc\nd\nE\n"})
        self.git("add", "binary.lean")
        expected = {name: {1, 5} for name in names} | {
            "Renamed.lean": set(),
            "binary.lean": {1, 2, 3, 4, 5},
        }
        # A text conversion would number the lines of its output, not those of the file.
        (self.root / ".git/info/attributes").write_text("*.lean diff=shifted\n", encoding="utf-8")
        self.assertEqual(added_lines(self.root, "base", lean), expected)
        settings = [
            ("diff.noprefix", "true"),
            ("diff.mnemonicPrefix", "true"),
            ("core.quotePath", "true"),
            ("diff.renames", "false"),
            ("diff.renames", "copies"),
            ("diff.interHunkContext", "100"),
            ("diff.external", "false"),
            ("color.ui", "always"),
            ("diff.shifted.textconv", "printf 'x\\n'; cat"),
        ]
        for option, value in settings:
            with self.subTest(option=option, value=value):
                self.git("config", option, value)
                try:
                    self.assertEqual(added_lines(self.root, "base", lean), expected)
                finally:
                    self.git("config", "--unset", option)
        variables = [
            ("GIT_DIFF_OPTS", "-u5"),
            ("GIT_LITERAL_PATHSPECS", "1"),
            ("GIT_GLOB_PATHSPECS", "1"),
            ("GIT_NOGLOB_PATHSPECS", "1"),
            ("GIT_ICASE_PATHSPECS", "1"),
        ]
        for variable, value in variables:
            with self.subTest(variable=variable), mock.patch.dict(os.environ, {variable: value}):
                self.assertEqual(added_lines(self.root, "base", lean), expected)

    def test_the_diff_algorithm_of_the_checkout_changes_nothing(self) -> None:
        # In these two edits, another algorithm or no indent heuristic would mark other lines.
        self.commit({"H.lean": "a\na\nc\n", "I.lean": "a\na\nc\n    x\nb\n}\nb\n"})
        self.write({"H.lean": "a\n\nc\nb\n\nc\na\n", "I.lean": "}\nb\n    x\nb\n"})
        expected = {"H.lean": {2, 3, 4, 5, 7}, "I.lean": {2, 3}}
        self.assertEqual(added_lines(self.root, "base", lean), expected)
        for option, value in (("diff.algorithm", "histogram"), ("diff.indentHeuristic", "false")):
            with self.subTest(option=option):
                self.git("config", option, value)
                try:
                    self.assertEqual(added_lines(self.root, "base", lean), expected)
                finally:
                    self.git("config", "--unset", option)

    @unittest.skipUnless(sys.platform == "linux", "only Linux takes any bytes as a file name")
    def test_a_name_that_is_not_utf8(self) -> None:
        name = os.fsdecode(b"\xff.lean")
        self.commit({name: "a\n"})
        self.write({name: "a\nb\n"})
        self.assertEqual(added_lines(self.root, "base", lean), {name: {2}})

    def test_a_missing_base_raises_what_git_says(self) -> None:
        with self.assertRaises(GitError) as raised:
            added_lines(self.root, "missing", lean)
        self.assertEqual(
            raised.exception.command, ("merge-base", "--end-of-options", "missing", "HEAD")
        )
        self.assertEqual(
            str(raised.exception),
            "git merge-base --end-of-options missing HEAD: fatal: Not a valid object name missing",
        )

    def test_a_base_that_starts_with_a_dash_is_a_name(self) -> None:
        self.commit({"a.lean": "a\n"})
        with self.assertRaises(GitError) as raised:
            added_lines(self.root, "--independent", lean)
        self.assertEqual(
            str(raised.exception),
            "git merge-base --end-of-options --independent HEAD:"
            " fatal: Not a valid object name --independent",
        )


class UntrackedLines(GitRepositoryTestCase):
    def test_every_line_of_a_file_that_git_neither_tracks_nor_ignores(self) -> None:
        self.commit({"Tracked.lean": "t\n"})
        self.write({"New.lean": "u\nv", "Doc.md": "d\n", "Tracked.lean": "t\nu\n"})
        self.write({"Ignored.lean": "w\n", ".gitignore": "Ignored.lean\n"})
        self.write({"sub/Deep.lean": "x\n"})
        (self.root / "Link.lean").symlink_to("New.lean")
        # git lists a nested repository as a directory, which holds no line of its own.
        self.git("init", "-q", "Nested.lean")
        self.write({"Nested.lean/Inner.lean": "i\n"})
        self.assertEqual(
            untracked_lines(self.root, lean), {"New.lean": {1, 2}, "sub/Deep.lean": {1}}
        )
        self.assertEqual(
            untracked_lines(self.root, lambda path: True),
            {"New.lean": {1, 2}, "Doc.md": {1}, ".gitignore": {1}, "sub/Deep.lean": {1}},
        )


class ListedFiles(GitRepositoryTestCase):
    def test_only_regular_files_are_listed(self) -> None:
        outside = self.root.parent / "outside.py"
        outside.write_text("o\n", encoding="utf-8")
        (self.root / "inside.py").symlink_to("b.py")
        (self.root / "outside.py").symlink_to(outside)
        self.commit({"b.py": "b\n", "a.py": "a\n", "gone.py": "g\n", "c.lean": "c\n"})
        # A tracked file deleted from the working tree, a new file and an ignored one.
        (self.root / "gone.py").unlink()
        self.write({"new.py": "n\n", "ignored.py": "i\n", ".gitignore": "ignored.py\n"})
        self.assertEqual(listed_files(self.root, "*.py"), ["a.py", "b.py", "new.py"])
        self.assertEqual(
            listed_files(self.root), [".gitignore", "a.py", "b.py", "c.lean", "new.py"]
        )

    def test_an_option_is_a_pathspec(self) -> None:
        self.commit({"-s": "s\n", "a.py": "a\n"})
        self.assertEqual(listed_files(self.root, "-s"), ["-s"])


class Git(GitRepositoryTestCase):
    def test_output_of_a_command(self) -> None:
        self.commit({"a.lean": "a\n"})
        self.assertEqual(git(self.root, "ls-files", "-z"), "a.lean\0")

    def test_an_error_survives_a_copy_and_a_pickle(self) -> None:
        error = GitError(("status",), 128, "fatal: no\n")
        for twin in (copy.copy(error), pickle.loads(pickle.dumps(error))):
            self.assertEqual(
                (twin.command, twin.status, twin.stderr), (("status",), 128, "fatal: no\n")
            )
            self.assertEqual(str(twin), "git status: fatal: no")

    def test_a_failure_without_a_message_names_its_status(self) -> None:
        # Two histories with no common commit have no merge base, and git then says nothing.
        self.commit({"a.lean": "a\n"})
        self.git("checkout", "-q", "--orphan", "other")
        self.commit({"b.lean": "b\n"})
        with self.assertRaises(GitError) as raised:
            added_lines(self.root, "base", lean)
        self.assertEqual(
            str(raised.exception), "git merge-base --end-of-options base HEAD: exit status 1"
        )


class LineCount(unittest.TestCase):
    def test_lines_as_git_counts_them(self) -> None:
        self.assertEqual(_line_count(b""), 0)
        self.assertEqual(_line_count(b"\n"), 1)
        self.assertEqual(_line_count(b"a"), 1)
        self.assertEqual(_line_count(b"a\nb"), 2)
        self.assertEqual(_line_count(b"a\nb\n"), 2)
        self.assertEqual(_line_count(b"a\r\nb\r\n"), 2)


if __name__ == "__main__":
    unittest.main()
