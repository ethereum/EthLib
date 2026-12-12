"""Check the files of the NIST Cryptographic Algorithm Validation Program against their pins."""

import hashlib
from pathlib import Path

import pytest


# Each suite's cavp/README.md gives the source and the selection of response files.
@pytest.mark.parametrize("suite", ["aes", "sha256", "sha512", "shake256"])
def test_cavp_digests(suite: str) -> None:
    """Every response file has exactly one entry in SHA256SUMS and matches its digest."""
    directory = Path(__file__).resolve().parent / suite / "cavp"
    lines = (directory / "SHA256SUMS").read_text(encoding="utf-8").splitlines()
    entries = [line.split() for line in lines if line.strip() and not line.startswith("#")]
    assert entries and all(len(entry) == 2 for entry in entries)

    # Compare lists so that two entries for the same file also fail.
    files = {
        path.relative_to(directory).as_posix() for path in directory.rglob("*") if path.is_file()
    }
    assert sorted(name for _, name in entries) == sorted(files - {"README.md", "SHA256SUMS"})
    for digest, name in entries:
        assert hashlib.sha256((directory / name).read_bytes()).hexdigest() == digest, name
