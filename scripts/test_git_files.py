"""Tests of `git_files.py` on small repositories in a temporary directory."""

import os
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from git_files import GitError, added_lines, git, line_count, untracked_lines


def lean(path: str) -> bool:
    return path.endswith(".lean")


class Repository(unittest.TestCase):
    def setUp(self) -> None:
        # The tests read no configuration of the machine or the user.
        environment = {
            key: value for key, value in os.environ.items() if not key.startswith("GIT_")
        }
        environment.update(GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull)
        patcher = mock.patch.dict(os.environ, environment, clear=True)
        patcher.start()
        self.addCleanup(patcher.stop)
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.git("init", "-q", "-b", "base")
        self.git("config", "user.name", "t")
        self.git("config", "user.email", "t@t")
        self.git("config", "commit.gpgsign", "false")
        self.git("config", "core.hooksPath", os.devnull)

    def git(self, *args: str) -> None:
        subprocess.run(["git", *args], cwd=self.root, check=True, capture_output=True)

    def write(self, files: dict[str, str]) -> None:
        for name, text in files.items():
            (self.root / name).write_text(text, encoding="utf-8")

    def commit(self, files: dict[str, str]) -> None:
        self.write(files)
        self.git("add", ".")
        self.git("commit", "-q", "-m", "commit")


class AddedLines(Repository):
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
        (self.root / ".git/info/attributes").write_text("*.lean diff=shifted\n")
        self.assertEqual(added_lines(self.root, "base", lean), expected)
        settings = [
            ("diff.noprefix", "true"),
            ("diff.mnemonicPrefix", "true"),
            ("core.quotePath", "true"),
            ("diff.renames", "false"),
            ("diff.interHunkContext", "100"),
            ("diff.external", "false"),
            ("color.ui", "always"),
            ("diff.shifted.textconv", "printf 'x\\n'; cat"),
        ]
        for option, value in settings:
            with self.subTest(option=option):
                self.git("config", option, value)
                self.assertEqual(added_lines(self.root, "base", lean), expected)
                self.git("config", "--unset", option)

    def test_a_missing_base_raises_what_git_says(self) -> None:
        with self.assertRaises(GitError) as raised:
            added_lines(self.root, "missing", lean)
        self.assertEqual(raised.exception.command, ("merge-base", "missing", "HEAD"))
        self.assertEqual(
            str(raised.exception),
            "git merge-base missing HEAD: fatal: Not a valid object name missing",
        )


class UntrackedLines(Repository):
    def test_every_line_of_a_file_that_git_neither_tracks_nor_ignores(self) -> None:
        self.commit({"Tracked.lean": "t\n"})
        self.write({"New.lean": "u\nv", "Doc.md": "d\n", "Tracked.lean": "t\nu\n"})
        self.write({"Ignored.lean": "w\n", ".gitignore": "Ignored.lean\n"})
        (self.root / "sub").mkdir()
        self.write({"sub/Deep.lean": "x\n"})
        (self.root / "Link.lean").symlink_to("New.lean")
        self.assertEqual(
            untracked_lines(self.root, lean), {"New.lean": {1, 2}, "sub/Deep.lean": {1}}
        )


class Git(Repository):
    def test_output_of_a_command(self) -> None:
        self.commit({"a.lean": "a\n"})
        self.assertEqual(git(self.root, "ls-files", "-z"), "a.lean\0")


class LineCount(unittest.TestCase):
    def test_lines_as_git_counts_them(self) -> None:
        self.assertEqual(line_count(b""), 0)
        self.assertEqual(line_count(b"\n"), 1)
        self.assertEqual(line_count(b"a"), 1)
        self.assertEqual(line_count(b"a\nb"), 2)
        self.assertEqual(line_count(b"a\nb\n"), 2)
        self.assertEqual(line_count(b"a\r\nb\r\n"), 2)


if __name__ == "__main__":
    unittest.main()
