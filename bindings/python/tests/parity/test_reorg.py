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


@pytest.mark.parametrize(
    ("path", "part"),
    [
        (
            "fixtures/blockchain_tests_engine_reorg/for_osaka/reorg/peer_sync_reorg/"
            "sync_head_from_peer.json",
            reorg.SYNC,
        ),
        (
            "fixtures/blockchain_tests_engine_reorg/for_cancun/reorg/payload_building_reorg/"
            "pool_tx_reorged_out_of_built_payload.json",
            reorg.POOL,
        ),
    ],
)
def test_a_reorg_fixture_that_needs_an_unspecified_part_is_planned(path: str, part: str) -> None:
    case = Case(HEGOTA_DEVNET, "", "Osaka", GROUP, "id", path)
    assert (runners.runner(case), runners.plan(case)) == (None, part)


def test_another_reorg_fixture_runs() -> None:
    path = "fixtures/blockchain_tests_engine_reorg/for_osaka/reorg/payload_building_reorg/x.json"
    case = Case(HEGOTA_DEVNET, "", "Osaka", GROUP, "id", path)
    assert runners.runner(case) is runners.FORMAT_RUNNERS[GROUP]
