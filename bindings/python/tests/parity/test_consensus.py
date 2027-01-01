"""Every case of consensus-spec-tests from Phase 0 to Gloas, through the runners of EthLib."""

from functools import cache
from pathlib import Path

import pytest

import archives
from consensus.test_epoch_processing import (
    HANDLERS as EPOCH_STEPS,
    MINIMAL_ONLY as EPOCH_MINIMAL_ONLY,
)
from consensus.test_fork_choice import (
    GLOAS_HANDLERS as GLOAS_FORK_CHOICE,
    HANDLERS as FORK_CHOICE,
    SPECIFIED as FORK_CHOICE_FORKS,
)
from consensus.test_gossip_validation import (
    SPECIFIED as GOSSIP_FORKS,
    TOPICS as GOSSIP_TOPICS,
    runs as runs_gossip,
)
from consensus.test_operations import HANDLERS as OPERATIONS
from consensus.test_rewards import HANDLERS as REWARDS, SPECIFIED as REWARDS_FORKS
from consensus.test_transition import GROUPS as TRANSITION_GROUPS

from . import catalogue, harness
from .catalogue import Case
from .harness import RecordProperty

SUITE = "consensus-spec-tests"
CASES = catalogue.consensus_cases() if archives.CACHE else []


# The archive of a preset, with its runnable cases unpacked on first use.
# So the checks of the catalogue run without unpacking a case.
@cache
def root(preset: str) -> Path:
    name = catalogue.CONSENSUS[preset]
    return harness.unpack(name, [case for case in CASES if case.preset == preset], 5)


DISAGREEMENTS = archives.disagreements(SUITE)

pytestmark = pytest.mark.archive(catalogue.CONSENSUS["mainnet"])


@pytest.mark.parametrize(
    "case",
    harness.in_shard(CASES),
    ids=lambda case: harness.case_id(case.suite, case.id, case.group),
)
def test_case(case: Case, request: pytest.FixtureRequest, record_property: RecordProperty) -> None:
    harness.run(root(case.preset), case, DISAGREEMENTS, request, record_property)


def test_catalogue(record_property: RecordProperty) -> None:
    record_property("parity catalogue", harness.catalogue(CASES))


def test_every_group_has_a_runner_or_a_plan() -> None:
    harness.check_groups(CASES)


# Runnable groups that keep no vendored case, each with the reason.
# A mainnet state case is a few megabytes, so the weekly archive run alone reads them.
# The minimal state cases are vendored, and test_ssz_static decodes an empty mainnet state.
# A mainnet operation, epoch step, fork or transition case holds states of a few hundred kilobytes.
# The same reason applies to them.
# A mainnet rewards case holds one such state.
# A mainnet fork choice or optimistic sync case holds an anchor state of that size too.
# The mainnet archive has no reorg, withholding or deposit reorg case.
# It has merge blocks only at Bellatrix.
# At Gloas it has no proposer head, filtered tree or proposer boost case either.
# A mainnet gossip case holds an anchor state of a few hundred kilobytes too.
# The custody cases of Gloas repeat those of Fulu.
# Only the fork name in their manifest differs, so only the Fulu cases are vendored.
NOT_VENDORED = (
    {
        f"mainnet/{fork}/ssz_static/BeaconState"
        for fork in (
            "phase0",
            "altair",
            "bellatrix",
            "capella",
            "deneb",
            "electra",
            "fulu",
            "gloas",
        )
    }
    | {
        f"mainnet/{fork}/fork/fork"
        for fork in ("altair", "bellatrix", "capella", "deneb", "electra", "fulu", "gloas")
    }
    | {
        f"mainnet/{fork}/operations/{handler}"
        for handler, (_, forks) in OPERATIONS.items()
        for fork in forks
    }
    | {
        f"mainnet/{fork}/epoch_processing/{handler}"
        for handler, forks in EPOCH_STEPS.items()
        if handler not in EPOCH_MINIMAL_ONLY
        for fork in forks
    }
    | {
        f"mainnet/{fork}/rewards/{handler}"
        for handler in REWARDS
        for fork in REWARDS_FORKS
        if fork != "phase0" or handler != "inactivity_scores"
    }
    | {f"mainnet/{fork}/{group}" for group, forks in TRANSITION_GROUPS.items() for fork in forks}
    | {
        f"mainnet/{fork}/fork_choice/{handler}"
        for handler in FORK_CHOICE + GLOAS_FORK_CHOICE
        for fork in FORK_CHOICE_FORKS
        # The optimistic cases sit under sync, not fork_choice.
        if handler not in ("deposit_with_reorg", "reorg", "withholding", "optimistic")
        and handler not in ("filter_node_tree_variants", "should_apply_proposer_boost")
        and (handler != "on_merge_block" or fork == "bellatrix")
        and (handler != "get_proposer_head" or fork != "gloas")
        and (handler not in GLOAS_FORK_CHOICE or fork == "gloas")
    }
    | {
        f"mainnet/{fork}/sync/optimistic"
        for fork in FORK_CHOICE_FORKS
        if fork not in ("altair", "gloas")
    }
    | {
        f"mainnet/{fork}/networking/gossip_{topic}"
        for topic in GOSSIP_TOPICS
        for fork in GOSSIP_FORKS
        # The data column sidecar keeps vendored cases at every fork that runs it.
        if runs_gossip(fork, f"gossip_{topic}") and topic != "data_column_sidecar"
    }
    | {
        f"{preset}/gloas/networking/{handler}"
        for preset in ("mainnet", "minimal")
        for handler in ("get_custody_groups", "compute_columns_for_custody_group")
    }
)


def has_vendored_cases(group: str) -> bool:
    """Whether tests/consensus keeps a case of the group at its path in the archive."""
    vendored = archives.REPO / "tests" / "consensus"
    # The snappy directory keeps single compressed files of some cases, not the cases themselves.
    # The large_amounts directory keeps cases that EthLib generates, not those of the archive.
    return any(
        path.relative_to(vendored).parts[0] not in ("snappy", "large_amounts")
        for path in vendored.glob(f"*/{group}/*/*")
    )


def test_every_runnable_group_has_vendored_cases() -> None:
    # The run on each change reads vendored cases.
    # So each preset, fork and handler that a runner covers keeps some of its cases.
    groups = {"/".join(case.path.split("/")[1:5]) for case in harness.runnable(CASES)}
    # The catalogue stops at Gloas, so the Heze groups of the runners are not listed.
    listed = {group for group in NOT_VENDORED if group.split("/")[1] in catalogue.CONSENSUS_FORKS}
    # An exception for a group that no longer runs is stale.
    assert listed <= groups
    # An exception for a group with vendored cases is stale too.
    assert sorted(filter(has_vendored_cases, listed)) == []
    missing = sorted(group for group in groups - listed if not has_vendored_cases(group))
    assert missing == []


def test_disagreements() -> None:
    harness.check_disagreements(CASES, DISAGREEMENTS)
