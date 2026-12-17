"""The reorg scripts that need a part of a node that EthLib does not specify."""

import pytest

import archives
from ethlib import JsonValue
from json_values import as_list, as_object, as_str, load
from raising import raises

from . import catalogue, reorg, runners
from .catalogue import HEGOTA_DEVNET, Case

GROUP = "blockchain_test_engine_reorg"
ANCHOR = ("glamsterdam", b"", [])


@pytest.mark.parametrize("kind", ["sendRawTransaction", "servePeer"])
@pytest.mark.parametrize("nested", [False, True])
def test_a_script_that_needs_an_unspecified_part_is_refused(kind: str, nested: bool) -> None:
    # The scripts of the source nest steps in branches, and the check reads them there too.
    step: JsonValue = {"type": kind}
    steps: list[JsonValue] = (
        [{"type": "newPayload", "branches": {"syncing": [step]}}] if nested else [step]
    )
    message = f"a {kind} step needs a plan: {reorg.UNSPECIFIED[kind]}"
    with raises(AssertionError, message):
        reorg.run({"steps": steps}, {}, b"", ANCHOR)


def test_a_script_of_steps_that_the_node_takes_starts(monkeypatch: pytest.MonkeyPatch) -> None:
    started: list[list[JsonValue]] = []

    class Script:
        def __init__(self, *_: object) -> None:
            pass

        def start(self) -> None:
            pass

        def run(self, steps: list[JsonValue]) -> None:
            started.append(steps)

    monkeypatch.setattr(reorg, "ReorgScript", Script)
    steps: list[JsonValue] = [
        {"type": "newPayload", "branches": {"valid": [{"type": "assertHead"}]}}
    ]
    reorg.run({"steps": steps}, {}, b"", ANCHOR)
    assert started == [steps]


def test_a_peer_sync_reorg_fixture_is_planned() -> None:
    path = (
        "fixtures/blockchain_tests_engine_reorg/for_osaka/reorg/peer_sync_reorg/"
        "sync_head_from_peer.json"
    )
    case = Case(HEGOTA_DEVNET, "", "Osaka", GROUP, "id", path)
    assert (runners.runner(case), runners.plan(case)) == (None, reorg.SYNC)


@pytest.mark.parametrize(
    "case_id",
    [
        "test_payload_building_reorg.py::test_pool_tx_built_after_reorg_out[fork_Shanghai]",
        "test_payload_building_reorg.py::test_pool_tx_reorged_out_of_built_payload[scenario_back_in]",
        "test_payload_building_reorg.py::test_two_built_payloads_same_parent[fork_Cancun]",
        "test_tx_receipts_logs_reorg.py::test_txpool_reinjection_after_reorg[fork_Cancun]",
    ],
)
def test_a_pool_reorg_case_is_planned_across_parameters(case_id: str) -> None:
    case = Case(
        "execution-spec-tests", "", "Cancun", GROUP, f"tests/reorg/{case_id}", "fixture.json"
    )
    assert (runners.runner(case), runners.plan(case)) == (None, reorg.POOL)


@pytest.mark.archive(catalogue.EXECUTION)
def test_reorg_plans_match_the_steps_in_the_pinned_fixtures() -> None:
    cases = [case for case in catalogue.execution_cases() if case.group == GROUP]
    assert cases
    root = archives.unpack(catalogue.EXECUTION, *sorted({case.path for case in cases}))
    observed: set[str] = set()
    for case in cases:
        fixture = as_object(load(root / case.path), case.id)
        pending = as_list(fixture, "steps")[:]
        parts = set()
        while pending:
            step = as_object(pending.pop())
            kind = as_str(step, "type")
            if kind == "sendRawTransaction":
                parts.add(reorg.POOL)
            if kind == "servePeer":
                parts.add(reorg.SYNC)
            for branch in as_object(step.get("branches", {})).values():
                pending.extend(as_list(branch))
        assert len(parts) <= 1, case.id
        expected = next(iter(parts), None)
        assert runners.plan(case) == expected, case.id
        assert (runners.runner(case) is None) == (expected is not None), case.id
        observed.update(parts)
    assert reorg.POOL in observed


def test_an_unlisted_reorg_fixture_in_the_same_directory_runs() -> None:
    path = "fixtures/blockchain_tests_engine_reorg/for_osaka/reorg/payload_building_reorg/x.json"
    case = Case(HEGOTA_DEVNET, "", "Osaka", GROUP, "id", path)
    assert runners.runner(case) is runners.FORMAT_RUNNERS[GROUP]
