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
FAR = 2**64 - 1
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
    ("case_name", "keys"),
    [("overwrites_registration", ["33"]), ("registrations_for_two_builders", ["33", "22"])],
)
def test_builders_at_pq(case_name: str, keys: list[str]) -> None:
    """A registered builder takes its key and stays, and every other builder exits."""
    # These Heze vectors register 40 copies of one byte per key, at slot 0 of epoch 0.
    # The overwrite replaces the key of builder 0, and the two builders register in order 1, 0.
    case = OPERATIONS / BUILDER / "pyspec_tests" / f"process_{BUILDER}__{case_name}"
    state = snappy.decompress((case / "post.ssz_snappy").read_bytes())
    heze = consensus.api_registry_query(PRESET, "hegota", state, "builders")["data"]
    # Each case holds 8 builders, and none of them is exiting before the upgrade.
    assert len(heze) == 8
    assert all(entry["builder"]["withdrawable_epoch"] == str(FAR) for entry in heze)
    upgraded = consensus.upgrade_state(PRESET, "pq", state, config=_config(case))
    # EIP-8530, Key Migration: a registered builder adopts its key.
    # An unregistered one takes the key derived from its BLS key, and is immediately withdrawable.
    # https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8530.md#key-migration
    for entry in heze:
        index = int(entry["index"])
        if index < len(keys):
            key, epoch = "0x" + keys[index] * 40, FAR
        else:
            # The derived key is the first 40 bytes of SHAKE256 of the BLS key and the byte 0x00.
            bls = bytes.fromhex(entry["builder"]["pubkey"].removeprefix("0x"))
            key, epoch = "0x" + hashlib.shake_256(bls + b"\x00").hexdigest(40), 0
        response = consensus.api_registry_query(PRESET, "pq", upgraded, "builders", ids=[key])
        (found,) = response["data"]
        assert found["index"] == str(index)
        assert found["builder"]["pubkey"] == key
        assert found["builder"]["withdrawable_epoch"] == str(epoch)


@pytest.mark.archive(ARCHIVE)
def test_vendored_cases_are_copies() -> None:
    # Each vendored file is the file of the release, byte for byte.
    prefixes = [f"tests/{PRESET}/heze/operations/{handler}" for handler in (VALIDATOR, BUILDER)]
    root = archives.unpack(ARCHIVE, *prefixes)
    vendored = [path for path in (FILES / PRESET).rglob("*") if path.is_file()]
    assert vendored
    for path in vendored:
        assert path.read_bytes() == (root / "tests" / path.relative_to(FILES)).read_bytes(), path
