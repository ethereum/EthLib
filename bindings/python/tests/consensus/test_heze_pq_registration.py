"""The validator PQ registration requests of Heze against the vectors of consensus-specs master."""

import hashlib
from pathlib import Path

import pytest
from ruamel.yaml import YAML

from ethlib import consensus
from ethlib.networking import snappy

from .test_data_column import replacements

FILES = Path(__file__).resolve().parents[4] / "tests" / "consensus" / "heze_pq_registration"
PRESET = "minimal"
HANDLER = "validator_pq_registration_request"
CASES = sorted((FILES / PRESET / "heze" / "operations" / HANDLER / "pyspec_tests").iterdir())


def test_digests() -> None:
    lines = (FILES / "SHA256SUMS").read_text().splitlines()
    entries = [line.split() for line in lines if line and not line.startswith("#")]
    assert all(len(entry) == 2 for entry in entries)
    assert sorted(name for _, name in entries) == sorted(
        path.relative_to(FILES).as_posix()
        for path in FILES.rglob("*")
        if path.is_file() and path.name not in ("SHA256SUMS", "README.md")
    )
    for digest, name in entries:
        assert hashlib.sha256((FILES / name).read_bytes()).hexdigest() == digest, name


def test_case_count() -> None:
    # An empty directory would pass the cases below in silence.
    assert len(CASES) == 18


@pytest.mark.parametrize("case", CASES, ids=[case.name for case in CASES])
def test_case(case: Path) -> None:
    # Every case has a post state: a request that fails a condition changes nothing.
    pre = snappy.decompress((case / "pre.ssz_snappy").read_bytes())
    request = snappy.decompress((case / f"{HANDLER}.ssz_snappy").read_bytes())
    config = replacements(YAML(typ="safe").load((case / "config.yaml").read_text()), PRESET)
    got = consensus.process_operation(PRESET, "hegota", HANDLER, pre, request, True, config, True)
    assert got == snappy.decompress((case / "post.ssz_snappy").read_bytes())
