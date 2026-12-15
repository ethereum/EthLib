"""The vendored legacy blockchain tests of ethereum/legacytests, through the parity runners."""

import hashlib
import os
import re

import pytest

import archives
import json_values
import rlp_items
from ethlib.serialization import rlp
from parity import catalogue, harness, legacy

VENDORED = archives.REPO / "tests" / "execution" / "legacytests"
CASES = harness.runnable(catalogue.legacy_cases(VENDORED))
DISAGREEMENTS = archives.disagreements("legacytests")

# A sealed block builds the 16 MiB Ethash cache of epoch 0, which takes seconds, so it runs weekly.
SLOW = os.environ.get("ETHLIB_SLOW_VECTORS") == "1"
slow = pytest.mark.skipif(not SLOW, reason="the Ethash cache of epoch 0, run weekly")


def _param(case: catalogue.Case):
    marks = [slow] if legacy.sealed(legacy.fixture(VENDORED, case)) else []
    return pytest.param(case, marks=marks, id=f"{case.group}:{case.id}")


@pytest.mark.parametrize("case", [_param(case) for case in CASES])
def test_case(case, request, record_property) -> None:
    harness.run(VENDORED, case, DISAGREEMENTS, request, record_property)


def test_vendored_cases_cover_every_group_and_both_seal_engines() -> None:
    tests = [legacy.fixture(VENDORED, case) for case in CASES]
    assert any(legacy.sealed(test) for test in tests)
    assert any(not legacy.sealed(test) for test in tests)
    assert any(len(catalogue.LEGACY_FORKS[case.fork]) == 2 for case in CASES)
    assert {case.group for case in CASES} == {
        "legacy_blockchain",
        "legacy_header",
        "legacy_ommers",
        "legacy_dao",
    }


def test_vendored_cases_cover_the_networks_from_paris() -> None:
    assert {case.fork for case in CASES} >= {
        "Paris",
        "ParisToShanghaiAtTime15k",
        "Shanghai",
        "ShanghaiToCancunAtTime15k",
        "Cancun",
    }
    # Each transition at time 15,000 has a block before that time and a block from it on.
    sides: set[tuple[str, bool]] = set()
    for case in CASES:
        if case.fork.endswith("AtTime15k"):
            for entry in json_values.as_list(legacy.fixture(VENDORED, case), "blocks"):
                data = bytes.fromhex(json_values.as_str(entry, "rlp").removeprefix("0x"))
                sides.add((case.fork, rlp_items.as_int(rlp.decode(data), 0, 11) >= 15_000))
    assert sides == {
        ("ParisToShanghaiAtTime15k", False),
        ("ParisToShanghaiAtTime15k", True),
        ("ShanghaiToCancunAtTime15k", False),
        ("ShanghaiToCancunAtTime15k", True),
    }


def test_ommer_forks_refuse_a_fork_at_a_later_time() -> None:
    assert legacy.chain_forks("Cancun") == [("dencun", 0)]
    message = (
        "ParisToShanghaiAtTime15k activates shapella at time 15000, expected a block or time 0"
    )
    with pytest.raises(ValueError, match=f"^{re.escape(message)}$"):
        legacy.chain_forks("ParisToShanghaiAtTime15k")


def test_digests() -> None:
    lines = (VENDORED / "SHA256SUMS").read_text().splitlines()
    entries = [line.split() for line in lines if not line.startswith("#")]
    assert len(entries) == sum(1 for _ in VENDORED.rglob("*.json"))
    for digest, name in entries:
        assert hashlib.sha256((VENDORED / name).read_bytes()).hexdigest() == digest, name
