"""Heze PQ registration requests of validators and builders against vectors of consensus-specs."""

import hashlib
from pathlib import Path

import pytest

import archives
import yaml_values
from ethlib import JsonValue, consensus
from ethlib.networking import snappy
from json_values import as_object

from .test_data_column import replacements

FILES = Path(__file__).resolve().parents[4] / "tests" / "consensus" / "heze_pq_registration"
PRESET = "minimal"
OPERATIONS = FILES / PRESET / "heze" / "operations"
VALIDATOR = "validator_pq_registration_request"
BUILDER = "builder_pq_registration_request"
# The release archive that holds the same cases.
ARCHIVE = "consensus-specs/v1.7.0/minimal"
CASES = [
    (handler, case)
    for handler in (VALIDATOR, BUILDER)
    for case in sorted((OPERATIONS / handler / "pyspec_tests").iterdir())
]


def _config(case: Path) -> dict[str, JsonValue]:
    return replacements(as_object(yaml_values.load(case / "config.yaml")), PRESET)


def _request(handler: str, case: Path) -> bytes:
    return snappy.decompress((case / f"{handler}.ssz_snappy").read_bytes())


def _consolidation(handler: str, case: Path) -> bool:
    # A validator request is a consolidation when the first 32 bytes of its PQ data are zero.
    # Its PQ data follows the 20-byte source address and the 48-byte validator key.
    return handler == VALIDATOR and _request(handler, case)[68:100] == bytes(32)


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
    # The consolidation cases cannot vanish in silence either.
    assert sum(_consolidation(handler, case) for handler, case in CASES) == 22


@pytest.mark.parametrize(("handler", "case"), CASES, ids=[case.name for _, case in CASES])
def test_case(handler: str, case: Path) -> None:
    # Every case has a post state: a request that fails a condition changes nothing.
    pre = snappy.decompress((case / "pre.ssz_snappy").read_bytes())
    config = _config(case)
    request = _request(handler, case)
    got = consensus.process_operation(PRESET, "hegota", handler, pre, request, True, config, True)
    assert got == snappy.decompress((case / "post.ssz_snappy").read_bytes())


@pytest.mark.parametrize(
    ("case_name", "stage", "keys"),
    [
        ("overwrites_registration", "pre", ["22"]),
        ("overwrites_registration", "post", ["33"]),
        ("registrations_for_two_builders", "post", ["33", "22"]),
    ],
)
def test_registered_builders_at_pq(case_name: str, stage: str, keys: list[str]) -> None:
    """Each builder keeps its latest registered key and stays in the registry without exiting."""
    # These Heze vectors register 40 copies of one byte per key.
    # The overwrite replaces builder 0's key, and the two builders register in order 1, 0.
    case = OPERATIONS / BUILDER / "pyspec_tests" / f"process_{BUILDER}__{case_name}"
    state = snappy.decompress((case / f"{stage}.ssz_snappy").read_bytes())
    upgraded = consensus.upgrade_state(PRESET, "pq", state, config=_config(case))
    # EIP-8530, Key Migration. A registered builder takes its key and keeps its withdrawal epoch.
    for index, byte in enumerate(keys):
        key = "0x" + byte * 40
        response = consensus.api_registry_query(PRESET, "pq", upgraded, "builders", ids=[key])
        (entry,) = response["data"]
        assert entry["index"] == str(index)
        assert entry["builder"]["pubkey"] == key
        assert entry["builder"]["withdrawable_epoch"] == str(2**64 - 1)


@pytest.mark.archive(ARCHIVE)
def test_vendored_cases_are_copies() -> None:
    # Each vendored file is the file of the release, byte for byte.
    prefixes = [f"tests/{PRESET}/heze/operations/{handler}" for handler in (VALIDATOR, BUILDER)]
    root = archives.unpack(ARCHIVE, *prefixes)
    vendored = [path for path in (FILES / PRESET).rglob("*") if path.is_file()]
    assert vendored
    for path in vendored:
        assert path.read_bytes() == (root / "tests" / path.relative_to(FILES)).read_bytes(), path
