"""The Beacon API syncing answer, against the checks of pinned fork choice cases."""

from collections.abc import Sequence
from typing import Any

import pytest

from ethlib import consensus
from json_values import as_int, as_str
from raising import raises

from .test_beacon_api_chain_events import CHAIN_CASES, SECONDS_PER_SLOT, Case, Check, _case
from .test_fork_choice import _hex

# The number of reads of each case that the test replays, as each read replays the case.
READS = 6


def _syncing(
    case: Case,
    end: int,
    *,
    is_syncing: bool = False,
    el_offline: bool = False,
    optimistic_roots: Sequence[bytes] = (),
) -> dict[str, Any]:
    """The syncing answer of the store after the first `end` steps of a case."""
    return consensus.api_syncing(
        *case.store,
        case.steps[:end],
        is_syncing=is_syncing,
        el_offline=el_offline,
        optimistic_roots=optimistic_roots,
        config=case.options["config"],
        verify=case.options["verify"],
    )


def _picked(case: Case) -> list[tuple[int, Check]]:
    """Some reads of a case with a clock: those whose head is behind first, then the others."""
    reads = [(end, check) for end, check in case.reads() if "time" in check]
    behind = [
        (end, c) for end, c in reads if as_int(c, "time") // SECONDS_PER_SLOT > c["head"]["slot"]
    ]
    level = [read for read in reads if read not in behind]
    return (behind[: READS // 2] + level)[:READS]


@pytest.mark.parametrize(("fork", "path"), CHAIN_CASES)
def test_syncing(fork: str, path: str) -> None:
    case = _case(fork, path)
    picked = _picked(case)
    assert picked
    for end, check in picked:
        head = as_int(check, "head", "slot")
        # The genesis time of the cases is 0, so the time of a check gives its slot.
        current = as_int(check, "time") // SECONDS_PER_SLOT
        assert _syncing(case, end) == {
            "data": {
                "head_slot": str(head),
                "sync_distance": str(max(current - head, 0)),
                "is_syncing": False,
                "is_optimistic": False,
                "el_offline": False,
            }
        }


def test_syncing_cases_have_a_distance() -> None:
    # This guards the list of cases: some read has a head behind the clock.
    assert any(
        as_int(c, "time") // SECONDS_PER_SLOT > as_int(c, "head", "slot")
        for fork, path in CHAIN_CASES
        for _, c in _picked(_case(fork, path))
    )


def test_syncing_flags_of_the_node() -> None:
    case = _case(*CHAIN_CASES[0])
    end, _ = case.reads()[-1]
    data = _syncing(case, end, is_syncing=True, el_offline=True)["data"]
    assert (data["is_syncing"], data["el_offline"]) == (True, True)


def test_syncing_optimistic_head() -> None:
    case = _case(*CHAIN_CASES[0])
    end, check = case.reads()[-1]
    head = as_str(check, "head", "root")
    assert _syncing(case, end, optimistic_roots=[_hex(head)])["data"]["is_optimistic"]
    # Another optimistic block does not make the head optimistic.
    other = next(root for root in case.headers if root != head)
    assert not _syncing(case, end, optimistic_roots=[_hex(other)])["data"]["is_optimistic"]


def test_syncing_optimistic_node() -> None:
    case = _case(*CHAIN_CASES[-1])
    statuses: set[int] = set()
    for end, check in case.reads():
        head = check["head"]
        data = _syncing(case, end, optimistic_roots=[_hex(head["root"])])["data"]
        # From Gloas the full node of the head block reads its payload, the empty one its parent's.
        assert data["is_optimistic"] == (head["payload_status"] == 1)
        statuses.add(head["payload_status"])
    assert 1 in statuses
    assert statuses - {1}


def test_syncing_optimistic_head_before_the_gloas_fork_epoch() -> None:
    """In a Gloas store, a head block before the Gloas fork epoch reads its own root."""
    case = _case(*CHAIN_CASES[-1])
    reads = case.reads()
    # The fork epoch moves past the epoch of every head, so each head block is one of Fulu.
    last = max(as_int(check, "head", "slot") for _, check in reads)
    epoch = last // consensus.preset("minimal")["SLOTS_PER_EPOCH"]
    config = {**(case.options["config"] or {}), "GLOAS_FORK_EPOCH": epoch + 1}
    statuses: set[int] = set()
    for end, check in reads:
        head = check["head"]
        statuses.add(head["payload_status"])
        other = next(root for root in case.headers if root != head["root"])
        for root, optimistic in ((head["root"], True), (other, False)):
            data = consensus.api_syncing(
                *case.store,
                case.steps[:end],
                is_syncing=False,
                el_offline=False,
                optimistic_roots=[_hex(root)],
                config=config,
                verify=case.options["verify"],
            )["data"]
            # EthLib reads every node of a block before Gloas by its root.
            assert data["is_optimistic"] is optimistic
    # Both kinds of head occur, so the status of the head does not decide the answer.
    assert 1 in statuses
    assert statuses - {1}


def test_syncing_unknown_fork() -> None:
    case = _case(*CHAIN_CASES[0])
    with raises(consensus.ForkChoiceError, "no fork named altairx"):
        consensus.api_syncing(
            "minimal", "altairx", *case.store[2:], [], is_syncing=False, el_offline=False
        )
