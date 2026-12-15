"""Every case of execution-spec-tests in scope, through the runners of EthLib."""

from functools import cache
from pathlib import Path

import pytest

import archives
from json_values import as_list, as_object, as_str, load

from . import catalogue, harness, reorg, runners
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


def test_reorg_cases_that_send_transactions_do_not_run() -> None:
    # The reorg cases without a runner are exactly those whose fixture sends a transaction.
    cases = [case for case in CASES if case.group == "blockchain_test_engine_reorg"]
    root = archives.unpack(catalogue.EXECUTION, *sorted({case.path for case in cases}))
    pool = {
        case
        for case in cases
        if reorg.sends_transactions(as_list(as_object(load(root / case.path), case.id), "steps"))
    }
    assert {case.id.partition("[")[0] for case in pool} == reorg.POOL_TESTS
    assert {case for case in cases if runners.runner(case) is None} == pool
    assert {runners.plan(case) for case in pool} == {reorg.POOL}
