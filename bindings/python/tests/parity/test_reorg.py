"""The reorg scripts that need a part of a node that EthLib does not specify."""

import pytest

from ethlib import JsonValue
from raising import raises

from . import reorg, runners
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


def _pool_case(group: str, test: str) -> Case:
    """A case of a reorg test in a format, with an identifier in the form that the release uses."""
    case_id = f"tests/reorg/{test}[fork_Cancun-{group}]"
    return Case("execution-spec-tests", "", "Cancun", group, case_id, "fixture.json")


@pytest.mark.parametrize("test", sorted(reorg.POOL_TESTS))
def test_a_case_of_a_pool_test_is_planned_whatever_its_parameters(test: str) -> None:
    case = _pool_case(GROUP, test.removeprefix("tests/reorg/"))
    assert (runners.runner(case), runners.plan(case)) == (None, reorg.POOL)


@pytest.mark.parametrize(
    ("group", "test"),
    [
        # A test of the same module that sends no transaction.
        (GROUP, "test_payload_building_reorg.py::test_build_on_previously_validated_side_payload"),
        # A function whose name extends a listed one.
        (GROUP, "test_payload_building_reorg.py::test_pool_tx_built_after_reorg_out_x"),
        # A listed test in a format other than the reorg scripts.
        (
            "blockchain_test_engine",
            "test_payload_building_reorg.py::test_pool_tx_built_after_reorg_out",
        ),
    ],
)
def test_a_case_of_another_test_or_format_is_not_planned_for_the_pool(
    group: str, test: str
) -> None:
    case = _pool_case(group, test)
    assert (runners.runner(case), runners.plan(case)) == (runners.FORMAT_RUNNERS[group], None)


def test_an_unlisted_reorg_fixture_in_the_same_directory_runs() -> None:
    path = "fixtures/blockchain_tests_engine_reorg/for_osaka/reorg/payload_building_reorg/x.json"
    case = Case(HEGOTA_DEVNET, "", "Osaka", GROUP, "id", path)
    assert runners.runner(case) is runners.FORMAT_RUNNERS[GROUP]
