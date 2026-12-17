"""Every case of execution-spec-tests in scope, through the runners of EthLib."""

from functools import cache
from pathlib import Path

import pytest

import archives
from json_values import as_str

from . import catalogue, harness, reorg
from .catalogue import Case
from .harness import RecordProperty

SUITE = "execution-spec-tests"
CASES = catalogue.execution_cases() if archives.CACHE else []
SHARD = harness.in_shard(CASES)
DISAGREEMENTS = archives.disagreements(SUITE)

pytestmark = pytest.mark.archive(catalogue.EXECUTION)


# Only the files that this shard reads are unpacked, which is less than the whole release.
# They are unpacked on first use, so the checks of the catalogue unpack nothing.
@cache
def root() -> Path:
    return harness.unpack_read(catalogue.EXECUTION, SHARD)


@pytest.mark.parametrize(
    "case", SHARD, ids=lambda case: harness.case_id(case.suite, case.id, case.group)
)
def test_case(case: Case, request: pytest.FixtureRequest, record_property: RecordProperty) -> None:
    harness.run(root(), case, DISAGREEMENTS, request, record_property)


def test_catalogue(record_property: RecordProperty) -> None:
    record_property("parity catalogue", harness.catalogue(CASES))


def test_every_group_has_a_runner_or_a_plan() -> None:
    harness.check_groups(CASES)


def test_every_network_is_placed() -> None:
    # A network that is not in scope is new upstream.
    networks = {as_str(entry, "fork") for entry in catalogue.execution_index()}
    assert sorted(networks - set(catalogue.EXECUTION_FORKS)) == []


def test_every_format_is_placed() -> None:
    # A format that is neither run, planned nor left out is new upstream.
    assert harness.unplaced_formats(catalogue.execution_index()) == []


def test_disagreements() -> None:
    harness.check_disagreements(CASES, DISAGREEMENTS)


def test_reorg_cases_that_need_an_unspecified_part_do_not_run() -> None:
    parts = harness.reorg_parts(catalogue.EXECUTION, CASES)
    harness.check_reorg_plans(parts)
    # The release holds every listed test, so a stale entry fails here too.
    pool = {case.id.partition("[")[0] for case, part in parts.items() if part == reorg.POOL}
    assert pool == reorg.POOL_TESTS
