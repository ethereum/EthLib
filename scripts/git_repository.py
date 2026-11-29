"""A git repository in a temporary directory, for the tests of the scripts that read git."""

import os
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest import mock


class GitRepositoryTestCase(unittest.TestCase):
    """A test case that runs in a new repository, with no git configuration of the machine."""

    def setUp(self) -> None:
        """Create the repository on the branch `base`, and isolate git from the environment."""
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        directory = Path(temporary.name)
        # Variables such as `GIT_DIR` from a hook would point git at another repository.
        # A home that does not exist hides the ignore and attributes files of the user.
        # The C locale keeps the messages of git in English.
        environment = {
            name: value for name, value in os.environ.items() if not name.startswith("GIT_")
        }
        home = str(directory / "home")
        environment.update(
            GIT_CONFIG_NOSYSTEM="1",
            GIT_CONFIG_GLOBAL=os.devnull,
            HOME=home,
            XDG_CONFIG_HOME=home,
            LC_ALL="C",
            LANGUAGE="C",
        )
        patcher = mock.patch.dict(os.environ, environment, clear=True)
        patcher.start()
        self.addCleanup(patcher.stop)
        self.root = directory / "repository"
        self.root.mkdir()
        self.git("init", "-q", "-b", "base")
        self.git("config", "user.name", "t")
        self.git("config", "user.email", "t@t")
        self.git("config", "commit.gpgsign", "false")
        self.git("config", "core.hooksPath", os.devnull)

    def git(self, *args: str) -> None:
        """Run a git command in the repository."""
        subprocess.run(["git", *args], cwd=self.root, check=True, capture_output=True)

    def write(self, files: dict[str, str]) -> None:
        """Write each file of the repository with its text."""
        for name, text in files.items():
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text, encoding="utf-8")

    def commit(self, files: dict[str, str]) -> None:
        """Write the files and commit every change of the working tree."""
        self.write(files)
        self.git("add", ".")
        self.git("commit", "-q", "-m", "commit")
