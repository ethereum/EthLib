"""The place of each fixture format of execution-spec-tests, and the chains of its networks."""

import pytest

from ethlib import JsonValue
from raising import raises

from . import runners
from .catalogue import EXCLUDED_FORMATS, HEGOTA_DEVNET, HEZE_DEVNET, Case, in_scope
from .harness import unplaced_formats
from .runners import FORMAT_RUNNERS


def _index(*formats: str) -> list[dict[str, JsonValue]]:
    """A release index with one entry of each format."""
    return [{"format": name} for name in formats]


def test_formats_that_run_or_are_left_out_are_placed():
    assert unplaced_formats(_index(*FORMAT_RUNNERS, *EXCLUDED_FORMATS)) == []


def test_a_planned_format_is_placed(monkeypatch: pytest.MonkeyPatch):
    monkeypatch.setitem(runners.NOT_YET, "planned_test", "the runner that brings it")
    assert unplaced_formats(_index("state_test", "planned_test")) == []


def test_new_formats_are_named_by_name():
    # Six names in reverse order, so that the order of a set rarely sorts them by chance.
    new = [f"{letter}_unknown_test" for letter in "fedcba"]
    assert unplaced_formats(_index("state_test", *new, "blockchain_test_sync")) == sorted(new)


def test_a_format_left_out_has_no_runner_and_no_plan():
    assert EXCLUDED_FORMATS.keys() & (FORMAT_RUNNERS.keys() | runners.NOT_YET.keys()) == set()


@pytest.mark.parametrize("name", list(EXCLUDED_FORMATS))
def test_a_format_left_out_gives_no_cases(name: str):
    assert not in_scope(name)


@pytest.mark.parametrize("name", [*FORMAT_RUNNERS, "unknown_test"])
def test_a_format_that_runs_or_is_new_gives_cases(name: str):
    # A format that is new upstream becomes cases, so the check of the groups sees it.
    assert in_scope(name)


_ENGINE_PLAN = "the Engine API of Hegotá, which names no version of engine_newPayload yet"
_HEZE_PLAN = "the Bogota of the Heze devnet, whose EIPs no fork of EthLib holds"


@pytest.mark.parametrize(
    ("suite", "group", "run", "planned"),
    [
        *(
            pytest.param(HEGOTA_DEVNET, name, FORMAT_RUNNERS[name], None, id=f"hegota-{name}")
            for name in ("state_test", "transaction_test", "blockchain_test")
        ),
        *(
            pytest.param(HEGOTA_DEVNET, name, None, _ENGINE_PLAN, id=f"hegota-{name}")
            for name in (
                "blockchain_test_engine",
                "blockchain_test_engine_x",
                "blockchain_test_engine_reorg",
            )
        ),
        pytest.param(HEZE_DEVNET, "state_test", None, _HEZE_PLAN, id="heze-state_test"),
        pytest.param(HEZE_DEVNET, "blockchain_test", None, _HEZE_PLAN, id="heze-blockchain_test"),
    ],
)
def test_bogota_networks_run_only_on_the_hegota_devnet(
    suite: str, group: str, run: object, planned: str | None
):
    case = Case(suite, "", "Bogota", group, "id", "fixtures/x.json")
    assert (runners.runner(case), runners.plan(case)) == (run, planned)


def test_bogota_of_a_suite_without_a_plan_fails():
    # A new suite with Bogota networks needs a plan of its own, not the plan of another devnet.
    with raises(KeyError, "'execution-spec-tests'"):
        runners.plan(Case("execution-spec-tests", "", "Bogota", "state_test", "id", "x.json"))


def _schedule(target: int) -> dict[str, JsonValue]:
    return {"target": hex(target), "max": hex(2 * target), "baseFeeUpdateFraction": "0x10"}


def test_a_bogota_blob_scenario_keeps_the_forks_of_bogota():
    fixture: dict[str, JsonValue] = {
        "network": "BogotaToBPOIncreaseAtTime15k",
        "config": {
            "chainid": "0x01",
            "blobSchedule": {"Bogota": _schedule(1), "BogotaBPOIncrease": _schedule(2)},
        },
    }
    config, activations = runners.chain_of(fixture, fork_of=runners.network_forks(HEGOTA_DEVNET))
    # The Bogota of hegota-devnet-1 is Hegotá, after Glamsterdam.
    assert activations[-2:] == [("glamsterdam", "time", 0), ("hegota", "time", 0)]
    assert config["blobSchedules"] == [
        ["time", 0, 1, 2, 16],
        ["time", 15_000, 2, 4, 16],
    ]


def test_the_transition_to_bogota_activates_hegota_at_its_time():
    fixture: dict[str, JsonValue] = {
        "network": "AmsterdamToBogotaAtTime15k",
        "config": {"chainid": "0x01", "blobSchedule": {"Bogota": _schedule(3)}},
    }
    config, activations = runners.chain_of(fixture, fork_of=runners.network_forks(HEGOTA_DEVNET))
    assert activations[-2:] == [("glamsterdam", "time", 0), ("hegota", "time", 15_000)]
    assert config["blobSchedules"] == [["time", 15_000, 3, 6, 16]]


@pytest.mark.parametrize("suite", ["execution-spec-tests", HEZE_DEVNET])
def test_a_chain_of_bogota_needs_a_suite_that_places_it(suite: str):
    # Only a suite whose Bogota EthLib follows gives it a fork; any other Bogota fails loudly.
    fixture: dict[str, JsonValue] = {"network": "Bogota", "config": {"chainid": "0x01"}}
    with raises(KeyError, "'Bogota'"):
        runners.chain_of(fixture, fork_of=runners.network_forks(suite))


@pytest.mark.parametrize(
    ("suite", "network", "fork"),
    [
        (HEGOTA_DEVNET, "Bogota", "hegota"),
        (HEGOTA_DEVNET, "BogotaBPODecrease", "hegota"),
        (HEGOTA_DEVNET, "AmsterdamBPOIncrease", "glamsterdam"),
        (HEGOTA_DEVNET, "AmsterdamToBogotaAtTime15k", None),
        (HEZE_DEVNET, "Bogota", None),
        (HEZE_DEVNET, "Amsterdam", "glamsterdam"),
    ],
)
def test_static_fork_of_a_network(suite: str, network: str, fork: str | None):
    assert runners.static_fork(network, runners.network_forks(suite)) == fork


# Errors of frame transactions in the form that the checks against the block give them.
_FRAME_ERRORS = "EthLib.Execution.FrameTransactions"


@pytest.mark.parametrize(
    ("exception", "message"),
    [
        ("NONCE_MISMATCH_TOO_LOW", f"frameNonce ({_FRAME_ERRORS}.NonceError.tooLow 2 1)"),
        ("NONCE_MISMATCH_TOO_HIGH", f"frameNonce ({_FRAME_ERRORS}.NonceError.tooHigh 0 1)"),
        (
            "GAS_LIMIT_EXCEEDS_MAXIMUM",
            f"frame ({_FRAME_ERRORS}.FrameError.gasLimitExceeded {2**32})",
        ),
        ("TYPE_6_INVALID_FRAME_FORMAT", f"frame ({_FRAME_ERRORS}.FrameError.reservedNonceKeys)"),
        (
            "TYPE_6_INVALID_SIGNATURE",
            f"frameExecution ({_FRAME_ERRORS}.FrameInvalidity.claimFailed 0)",
        ),
        ("TYPE_6_INVALID_FRAME_EXECUTION", f"frameExecution ({_FRAME_ERRORS}.noPayer)"),
    ],
)
def test_frame_exceptions_name_the_frame_errors(exception: str, message: str):
    assert runners.names_in_block(f"TransactionException.{exception}", message)


@pytest.mark.parametrize("rule, matches", [("totalGasOverflow", True), ("proofStateGas", False)])
def test_frame_gas_limit_exception(rule: str, matches: bool) -> None:
    exception = "TransactionException.GAS_LIMIT_EXCEEDS_MAXIMUM"
    reason = f"({_FRAME_ERRORS}.FrameRule.{rule})"
    message = f"frame ({_FRAME_ERRORS}.FrameError.invalidFrame 2 {reason})"
    assert runners.names_in_block(exception, message) == matches


def test_a_frame_execution_error_is_not_a_format_error():
    message = f"frameExecution ({_FRAME_ERRORS}.FrameInvalidity.noPayer)"
    assert not runners.names_in_block("TransactionException.TYPE_6_INVALID_FRAME_FORMAT", message)
