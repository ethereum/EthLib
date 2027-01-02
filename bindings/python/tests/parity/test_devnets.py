"""The cases of the execution-spec-tests devnets that the pinned release lacks."""

import pytest

import archives
from json_values import as_list, as_object, as_str, load

from . import catalogue, harness, reorg, runners
from .catalogue import Case
from .harness import RecordProperty

CASES = (
    {suite: catalogue.devnet_cases(suite) for suite in catalogue.DEVNETS} if archives.CACHE else {}
)

# Most cases of a devnet run in the pinned release, so only the files of the others are unpacked.
ROOTS = {suite: harness.unpack_read(catalogue.DEVNETS[suite], CASES[suite]) for suite in CASES}
DISAGREEMENTS = {suite: archives.disagreements(suite) for suite in catalogue.DEVNETS}

pytestmark = pytest.mark.archive


@pytest.mark.parametrize(
    "case",
    [case for cases in CASES.values() for case in harness.in_shard(cases)],
    ids=lambda case: harness.case_id(case.suite, case.id, case.group),
)
def test_case(case: Case, request: pytest.FixtureRequest, record_property: RecordProperty) -> None:
    harness.run(ROOTS[case.suite], case, DISAGREEMENTS[case.suite], request, record_property)


@pytest.mark.parametrize("suite", catalogue.DEVNETS)
def test_catalogue(suite: str, record_property: RecordProperty) -> None:
    record_property("parity catalogue", harness.catalogue(CASES[suite]))


@pytest.mark.parametrize("suite", catalogue.DEVNETS)
def test_every_group_has_a_runner_or_a_plan(suite: str) -> None:
    harness.check_groups(CASES[suite])


@pytest.mark.parametrize("suite", catalogue.DEVNETS)
def test_every_network_is_placed(suite: str) -> None:
    # A network that is not on the timeline is new upstream.
    networks = {
        as_str(entry, "fork") for entry in catalogue.execution_index(catalogue.DEVNETS[suite])
    }
    assert sorted(networks - set(catalogue.EXECUTION_FORKS)) == []


@pytest.mark.parametrize("suite", catalogue.DEVNETS)
def test_every_format_is_placed(suite: str) -> None:
    # A format that is neither run, planned nor left out is new upstream.
    index = catalogue.execution_index(catalogue.DEVNETS[suite])
    assert harness.unplaced_formats(index) == []


@pytest.mark.parametrize("suite", catalogue.DEVNETS)
def test_disagreements(suite: str) -> None:
    harness.check_disagreements(CASES[suite], DISAGREEMENTS[suite])


@pytest.mark.parametrize("suite", catalogue.DEVNETS)
def test_reorg_cases_of_the_pool_or_a_peer_do_not_run(suite: str) -> None:
    # The reorg cases without a runner are exactly those that send a transaction or serve a peer.
    cases = [case for case in CASES[suite] if case.group == "blockchain_test_engine_reorg"]
    root = archives.unpack(catalogue.DEVNETS[suite], *sorted({case.path for case in cases}))
    steps = {case: as_list(as_object(load(root / case.path), case.id), "steps") for case in cases}
    pool = {case for case in cases if reorg.sends_transactions(steps[case])}
    peer = {case for case in cases if reorg.serves_peer(steps[case])}
    # The devnet holds only the pool cases that the pinned release lacks, so some may be missing.
    assert {case.id.partition("[")[0] for case in pool} <= reorg.POOL_TESTS
    assert {case.id.partition("[")[0] for case in peer} == reorg.PEER_TESTS
    assert {case for case in cases if runners.runner(case) is None} == pool | peer
    assert {runners.plan(case) for case in pool} == {reorg.POOL}
    assert {runners.plan(case) for case in peer} == {reorg.PEER}
