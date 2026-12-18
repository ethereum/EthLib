"""Heze PQ registration requests of validators and builders against vectors of consensus-specs."""

import hashlib
from pathlib import Path

import pytest
from ruamel.yaml import YAML

from ethlib import consensus
from ethlib.networking import snappy

from .test_data_column import replacements

FILES = Path(__file__).resolve().parents[4] / "tests" / "consensus" / "heze_pq_registration"
PRESET = "minimal"
OPERATIONS = FILES / PRESET / "heze" / "operations"
VALIDATOR = "validator_pq_registration_request"
BUILDER = "builder_pq_registration_request"
CASES = [
    (handler, case)
    for handler in (VALIDATOR, BUILDER)
    for case in sorted((OPERATIONS / handler / "pyspec_tests").iterdir())
]


def _request(handler: str, case: Path) -> bytes:
    return snappy.decompress((case / f"{handler}.ssz_snappy").read_bytes())


def _consolidation(handler: str, case: Path) -> bool:
    # A validator request is a consolidation when the first 32 bytes of its PQ data are zero.
    # Its PQ data follows the 20-byte source address and the 48-byte validator key.
    return handler == VALIDATOR and _request(handler, case)[68:100] == bytes(32)


def _param(handler: str, case: Path) -> pytest.ParameterSet:
    # EthLib does not apply consolidation requests yet, so their cases are skipped.
    marks = [pytest.mark.skip("consolidation requests")] if _consolidation(handler, case) else []
    return pytest.param(handler, case, id=case.name, marks=marks)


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
    assert sum(handler == VALIDATOR for handler, _ in CASES) == 52
    assert sum(handler == BUILDER for handler, _ in CASES) == 12
    # The skipped consolidation cases cannot grow in silence either.
    assert sum(_consolidation(handler, case) for handler, case in CASES) == 22


@pytest.mark.parametrize(("handler", "case"), [_param(handler, case) for handler, case in CASES])
def test_case(handler: str, case: Path) -> None:
    # Every case has a post state: a request that fails a condition changes nothing.
    pre = snappy.decompress((case / "pre.ssz_snappy").read_bytes())
    config = replacements(YAML(typ="safe").load((case / "config.yaml").read_text()), PRESET)
    request = _request(handler, case)
    got = consensus.process_operation(PRESET, "hegota", handler, pre, request, True, config, True)
    assert got == snappy.decompress((case / "post.ssz_snappy").read_bytes())
