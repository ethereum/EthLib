"""The cases of the execution-spec-tests devnets that the pinned release lacks."""

import pytest

import archives
from json_values import as_str

from . import catalogue, harness, reorg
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
    timeline = catalogue.EXECUTION_FORKS + catalogue.BOGOTA_NETWORKS
    networks = {
        as_str(entry, "fork") for entry in catalogue.execution_index(catalogue.DEVNETS[suite])
    }
    assert sorted(networks - set(timeline)) == []


@pytest.mark.parametrize("suite", catalogue.DEVNETS)
def test_every_format_is_placed(suite: str) -> None:
    # A format that is neither run, planned nor left out is new upstream.
    index = catalogue.execution_index(catalogue.DEVNETS[suite])
    assert harness.unplaced_formats(index) == []


@pytest.mark.parametrize("suite", catalogue.DEVNETS)
def test_disagreements(suite: str) -> None:
    harness.check_disagreements(CASES[suite], DISAGREEMENTS[suite])


def test_reorg_cases_that_need_an_unspecified_part_do_not_run() -> None:
    # The other devnet holds no reorg case.
    suite = catalogue.HEGOTA_DEVNET
    parts = harness.reorg_parts(catalogue.DEVNETS[suite], CASES[suite])
    harness.check_reorg_plans(parts)
    # The fixtures with a peer come from this devnet, since the pinned release has none.
    assert reorg.SYNC in parts.values()
