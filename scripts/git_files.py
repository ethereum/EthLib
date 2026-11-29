"""Files and added lines of a git checkout, read the same way under every git configuration."""

import os
import re
import shlex
import subprocess
from collections.abc import Callable
from pathlib import Path
from typing import Final, override

# The new side of a hunk header: `@@ -a,b +first,count @@`, where a missing count means one line.
_HUNK: Final = re.compile(r"^@@ -\d+(?:,\d+)? \+(\d+)(?:,(\d+))? @@", re.MULTILINE)

# Options that override every setting of the checkout that would change what a diff lists.
# Renames are found whatever `diff.renames` says, so a moved file adds only the lines it changes.
# The algorithm and its heuristic decide where an edit adds its lines; these are the defaults.
_DIFF_OPTIONS: Final = (
    "--no-ext-diff",
    "--no-textconv",
    "--find-renames",
    "--diff-algorithm=myers",
    "--indent-heuristic",
)

# Variables of the environment that change what git lists, and that no option overrides.
# `GIT_DIFF_OPTS` adds context to each hunk, and the pathspec variables change what a glob matches.
_IGNORED_VARIABLES: Final = frozenset(
    {
        "GIT_DIFF_OPTS",
        "GIT_LITERAL_PATHSPECS",
        "GIT_GLOB_PATHSPECS",
        "GIT_NOGLOB_PATHSPECS",
        "GIT_ICASE_PATHSPECS",
    }
)


class GitError(Exception):
    """A git command that failed, with its exit status and what git wrote to its standard error."""

    def __init__(self, command: tuple[str, ...], status: int, stderr: str) -> None:
        """Keep the arguments of the command, its exit status and its error output."""
        # The arguments are those of the constructor, so a copy or a pickle rebuilds the error.
        super().__init__(command, status, stderr)
        self.command: Final = command
        self.status: Final = status
        self.stderr: Final = stderr

    @override
    def __str__(self) -> str:
        """Return the command and what git wrote, or its exit status when git wrote nothing."""
        return (
            f"git {shlex.join(self.command)}: {self.stderr.strip() or f'exit status {self.status}'}"
        )


def git(root: Path, *args: str) -> str:
    """Return the standard output of a git command run at the root."""
    # A path that is not UTF-8 still round-trips through `surrogateescape`.
    result = subprocess.run(
        ["git", *args],
        cwd=root,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="surrogateescape",
        check=False,
        env={name: value for name, value in os.environ.items() if name not in _IGNORED_VARIABLES},
    )
    if result.returncode != 0:
        raise GitError(args, result.returncode, result.stderr)
    return result.stdout


def listed_files(root: Path, *pathspecs: str) -> list[str]:
    """Return, sorted, the regular files under the pathspecs that git tracks or would add."""
    # Ignored files, such as a build or a virtual environment, are never listed.
    listed = git(
        root, "ls-files", "-z", "--cached", "--others", "--exclude-standard", "--", *pathspecs
    )
    # A symbolic link may point outside the checkout, or at a device that never ends.
    # A tracked file deleted from the working tree stays listed until its deletion is staged.
    names = set(filter(None, listed.split("\0")))
    return sorted(
        name for name in names if (root / name).is_file() and not (root / name).is_symlink()
    )


def _line_count(data: bytes) -> int:
    """Return the number of lines that git counts in a file, an unterminated last line included."""
    if not data or data.endswith(b"\n"):
        return data.count(b"\n")
    return data.count(b"\n") + 1


def added_lines(root: Path, base: str, select: Callable[[str], bool]) -> dict[str, set[int]]:
    """
    Map each selected file that differs from the merge base to the line numbers that it adds.

    The working tree counts, committed or not; a file that git does not track is not listed.
    A file whose changes add no line, such as a pure rename, maps to the empty set.
    """
    # A base that starts with a dash is a name too, never an option.
    merge_base = git(root, "merge-base", "--end-of-options", base, "HEAD").strip()
    # NUL-separated names depend on no quoting setting and no prefix of a patch header.
    names = iter(
        git(
            root,
            "diff",
            *_DIFF_OPTIONS,
            "--name-status",
            "-z",
            "--diff-filter=ACMRT",
            merge_base,
            "--",
        ).split("\0")
    )
    result: dict[str, set[int]] = {}
    for status in names:
        if not status:
            continue
        source = next(names)
        # A rename or a copy lists its source, then its destination.
        path = next(names) if status[0] in "RC" else source
        if not select(path):
            continue
        # The diff of both sides of a rename shows only the lines that the move changes.
        paths = (source, path) if status[0] in "RC" else (path,)
        diff = git(
            root,
            "--literal-pathspecs",
            "diff",
            *_DIFF_OPTIONS,
            "--text",
            "--unified=0",
            "--inter-hunk-context=0",
            "--no-color",
            merge_base,
            "--",
            *paths,
        )
        lines = result.setdefault(path, set())
        for hunk in _HUNK.finditer(diff):
            first = int(hunk.group(1))
            count = 1 if hunk.group(2) is None else int(hunk.group(2))
            lines.update(range(first, first + count))
    return result


def untracked_lines(root: Path, select: Callable[[str], bool]) -> dict[str, set[int]]:
    """Map each selected file that git does not track, and does not ignore, to all its lines."""
    untracked = git(root, "ls-files", "-z", "--others", "--exclude-standard")
    result: dict[str, set[int]] = {}
    for path in filter(None, untracked.split("\0")):
        file = root / path
        # A symbolic link holds no line of its own.
        if select(path) and file.is_file() and not file.is_symlink():
            result[path] = set(range(1, _line_count(file.read_bytes()) + 1))
    return result
