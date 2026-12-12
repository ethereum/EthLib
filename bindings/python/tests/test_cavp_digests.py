"""Check the files of the NIST Cryptographic Algorithm Validation Program against their pins."""

import hashlib
from pathlib import Path

import pytest

TESTS = Path(__file__).resolve().parent

# The suites that must hold CAVP files, so that deleting a manifest cannot switch the check off.
# Any other suite with a `cavp` directory is checked as well, and must pin it.
REQUIRED = {"aes", "sha256", "sha512", "shake256"}
SUITES = sorted(REQUIRED | {path.parent.name for path in TESTS.glob("*/cavp") if path.is_dir()})


# Each suite's cavp/README.md gives the source and the selection of response files.
@pytest.mark.parametrize("suite", SUITES)
def test_cavp_digests(suite: str) -> None:
    """Every response file has exactly one entry in SHA256SUMS and matches its digest."""
    directory = TESTS / suite / "cavp"
    lines = (directory / "SHA256SUMS").read_text(encoding="utf-8").splitlines()
    # The separator of `sha256sum` is two spaces, and a trailing space is part of the name.
    entries = [line.split("  ", 1) for line in lines if line.strip() and not line.startswith("#")]
    assert entries and all(len(entry) == 2 for entry in entries)

    # Compare lists so that two entries for the same file also fail.
    files = {
        path.relative_to(directory).as_posix() for path in directory.rglob("*") if path.is_file()
    }
    names = [name for _, name in entries]
    assert sorted([*names, "README.md", "SHA256SUMS"]) == sorted(files)
    for digest, name in entries:
        assert hashlib.sha256((directory / name).read_bytes()).hexdigest() == digest, name
