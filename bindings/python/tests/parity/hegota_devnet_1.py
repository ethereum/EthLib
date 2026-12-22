"""Run the Bogota networks of Hegotá devnet-1 by passing this file to pytest."""

from collections import Counter
from functools import cache
from pathlib import Path

import pytest

import archives
from json_values import as_str

from . import catalogue, harness
from .catalogue import HEGOTA_DEVNET_1_ARCHIVE, Case
from .harness import RecordProperty


def cases() -> list[Case]:
    """Check the release index before filtering out earlier networks and client sync tests."""
    if archives.CACHE is None:
        raise pytest.UsageError(archives.NO_CACHE)
    index = catalogue.execution_index(HEGOTA_DEVNET_1_ARCHIVE)
    networks = {as_str(entry, "fork") for entry in index}
    assert networks - set(catalogue.EXECUTION_FORKS) == set(catalogue.BOGOTA_NETWORKS)
    assert harness.unplaced_formats(index) == []
    return catalogue.hegota_devnet_1_cases(index)


CASES = cases()
SHARD = harness.in_shard(CASES)
pytestmark = pytest.mark.archive(HEGOTA_DEVNET_1_ARCHIVE)


@cache
def root() -> Path:
    """Unpack just the files this shard reads, on the first case that needs them."""
    return harness.unpack_read(HEGOTA_DEVNET_1_ARCHIVE, SHARD)


@pytest.mark.parametrize("case", SHARD, ids=lambda case: case.id)
def test_case(case: Case, request: pytest.FixtureRequest, record_property: RecordProperty) -> None:
    # Report every mismatch, even if another suite lists a disagreement for the same test ID.
    harness.run(root(), case, {}, request, record_property)


def test_catalogue(record_property: RecordProperty) -> None:
    # The six Bogota networks in the release index, grouped by fixture format.
    harness.check_groups(CASES)
    assert Counter(case.group for case in CASES) == {
        "blockchain_test": 41579,
        "state_test": 31383,
        "transaction_test": 210,
        "blockchain_test_engine": 41628,
        "blockchain_test_engine_x": 41628,
        "blockchain_test_engine_reorg": 86,
    }
    record_property("parity catalogue", harness.catalogue(CASES))
