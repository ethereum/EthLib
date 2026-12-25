"""Check the gas report and its classification of pinned branch witnesses."""

import json
import os
import shlex
import signal
import subprocess
import sys
from collections import Counter
from collections.abc import Callable, Iterator, Mapping
from copy import deepcopy
from pathlib import Path, PurePosixPath
from typing import NoReturn, TypeAlias

import pytest

from ethlib import JsonValue
from ethlib.cryptography.keccak import keccak256
from ethlib.execution import transactions
from ethlib.serialization import rlp
from json_values import as_int, as_list as as_list_json, as_object, as_str, load, parse
from raising import raises
from rlp_items import as_list
from transactions.test_eip3155 import _set_code_to_other
from transactions.test_run_edges import CREATOR, SENDER, TX_GAS_CAP, _legacy, _state
from transactions.test_set_code_nonce import OTHER
from transactions.test_typed import ENV

from . import catalogue, gas_coverage, legacy, runners
from .catalogue import Case

# A program that the bridge starts as its child, and every child started so far.
BridgeChild: TypeAlias = Callable[[str], tuple[Path, list[subprocess.Popen[bytes]]]]

# The fixtures come from the execution release pinned in tests/sources.toml.
VALUE_MOVING_TRANSACTIONS = (
    "fixtures/state_tests/for_amsterdam/amsterdam/eip2780_reduce_intrinsic_tx_gas/"
    "value_moving_transactions"
)
SLOAD = (
    "fixtures/state_tests/for_amsterdam/amsterdam/eip8038_state_access_gas_cost_increase/sload_gas"
)
SSTORE_RESTORATION = (
    "fixtures/state_tests/for_amsterdam/amsterdam/eip8037_state_creation_gas_cost_increase/"
    "state_gas_sstore/sstore_restoration_refund.json"
)
SSTORE_REFUND_CAP_EQUALITY = (
    "fixtures/state_tests/for_amsterdam/amsterdam/eip8038_state_access_gas_cost_increase/"
    "sstore_refunds/sstore_refund_cap_exact_equality.json"
)
CALLDATA_FLOOR_REFUNDS = (
    "fixtures/state_tests/for_prague/prague/eip7623_increase_calldata_cost/"
    "refunds/gas_refunds_from_data_floor.json"
)
BERLIN_REFUNDS = "fixtures/blockchain_tests/for_berlin/ported_static/stRefundTest"
BERLIN_SELFDESTRUCT_WARM = (
    f"{BERLIN_REFUNDS}/refund_suicide50procent_cap/refund_suicide50procent_cap.json"
)
BERLIN_SELFDESTRUCT_COLD = f"{BERLIN_REFUNDS}/refund_tx_to_suicide/refund_tx_to_suicide.json"
AMSTERDAM_SELFDESTRUCT = (
    "fixtures/blockchain_tests/for_amsterdam/amsterdam/eip8037_state_creation_gas_cost_increase/"
    "state_gas_selfdestruct"
)
AMSTERDAM_SELFDESTRUCT_NEW = (
    f"{AMSTERDAM_SELFDESTRUCT}/selfdestruct_new_beneficiary_account_write_cost.json"
)
AMSTERDAM_SELFDESTRUCT_EXISTING = (
    f"{AMSTERDAM_SELFDESTRUCT}/selfdestruct_existing_beneficiary_no_state_gas.json"
)
TRANSITION = (
    "fixtures/blockchain_tests/for_bpo2toamsterdamattime15k/amsterdam/"
    "eip8038_state_access_gas_cost_increase/fork_transition/sstore_write_cost_at_transition.json"
)
BEACON_ROOT_CALL = (
    "fixtures/blockchain_tests/for_cancun/cancun/eip4788_beacon_root/"
    "beacon_root_contract/tx_to_beacon_root_contract.json"
)
REQUEST_FIXTURES = (
    "fixtures/blockchain_tests/for_amsterdam/amsterdam/eip8282_builder_execution_requests"
)
IMPLICIT_REQUESTS = f"{REQUEST_FIXTURES}/modified_builder_contract/partial_request_records.json"
REQUEST_SUBMISSIONS = f"{REQUEST_FIXTURES}/request_predeploys/request_overpayment.json"
REQUEST_TESTS = "tests/amsterdam/eip8282_builder_execution_requests"
REQUEST_KINDS = (
    "WithdrawalRequest",
    "ConsolidationRequest",
    "BuilderDepositRequest",
    "BuilderExitRequest",
)
BERLIN_CALL = (
    "fixtures/state_tests/for_berlin/berlin/eip2929_gas_cost_increases/call/"
    "call_insufficient_balance.json"
)
BERLIN_CALL_NEW_ACCOUNT = (
    "fixtures/state_tests/for_berlin/spurious_dragon/eip161_state_trie_clearing/"
    "touched_account_emptiness/call_new_account_charge_after_precompile_touch.json"
)
PRAGUE_DEPTH_CALL = (
    "fixtures/state_tests/for_prague/ported_static/stCallCreateCallCodeTest/"
    "call1024_balance_too_low/call1024_balance_too_low.json"
)
DELEGATED_CALLS = (
    "prague/eip7702_set_code_tx/set_code_txs/"
    "set_code_address_and_authority_warm_state_call_types.json"
)
PRAGUE_DELEGATED_CALLS = f"fixtures/state_tests/for_prague/{DELEGATED_CALLS}"
AMSTERDAM_DELEGATED_CALLS = f"fixtures/state_tests/for_amsterdam/{DELEGATED_CALLS}"
PRAGUE_SELF_DELEGATED_CALL = (
    "fixtures/state_tests/for_prague/prague/eip7702_set_code_tx/gas/self_set_code_cost.json"
)
AMSTERDAM_CALLS = (
    "fixtures/state_tests/for_amsterdam/amsterdam/eip8037_state_creation_gas_cost_increase/"
    "state_gas_call"
)
AMSTERDAM_CALL = f"{AMSTERDAM_CALLS}/call_insufficient_balance_returns_reservoir.json"
AMSTERDAM_CALL_BOUNDARY = f"{AMSTERDAM_CALLS}/call_new_account_state_gas_boundary.json"
AMSTERDAM_JUMPDEST = (
    "fixtures/state_tests/for_amsterdam/amsterdam/eip8024_dupn_swapn_exchange/"
    "eip_vectors/vector_dupn_followed_by_jumpdest.json"
)
DENCUN_TLOAD = (
    "fixtures/state_tests/for_cancun/cancun/eip1153_tstore/basic_tload/basic_tload_gasprice.json"
)
PRAGUE_TRANSACTION_VALIDITY = (
    "fixtures/state_tests/for_prague/prague/eip7623_increase_calldata_cost/"
    "transaction_validity/transaction_validity_type_0.json"
)
EXTCODECOPY_BOUNDS = "frontier/opcodes/extcodecopy/extcodecopy_bounds.json"
EXTCODECOPY_CASES = [
    (f"fixtures/state_tests/for_frontier/{EXTCODECOPY_BOUNDS}", "Frontier", "frontier", 20),
    (
        f"fixtures/state_tests/for_tangerinewhistle/{EXTCODECOPY_BOUNDS}",
        "TangerineWhistle",
        "tangerineWhistle",
        700,
    ),
]
FRONTIER_CALL_MEMORY = (
    "fixtures/state_tests/for_frontier/frontier/opcodes/call/"
    "call_memory_expands_on_early_revert.json"
)
BERLIN_LOG_GAS = "fixtures/state_tests/for_berlin/frontier/opcodes/log/gas.json"


def test_cli_requires_assertions(tmp_path: Path) -> None:
    result = subprocess.run(
        [
            sys.executable,
            "-O",
            "-m",
            "parity.gas_coverage",
            "--executable",
            str(tmp_path / "missing"),
        ],
        cwd=Path(__file__).resolve().parents[1],
        capture_output=True,
        text=True,
        timeout=30,
        check=False,
    )
    assert result.returncode == 2
    assert result.stderr.endswith("error: fixture validation requires Python assertions\n")


@pytest.mark.parametrize("jobs", [0, gas_coverage.MAX_JOBS + 1])
def test_cli_limits_workers(
    jobs: int, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    monkeypatch.setattr(
        sys, "argv", ["gas_coverage", "--executable", sys.executable, "--jobs", str(jobs)]
    )
    with raises(SystemExit, "2"):
        gas_coverage.main()
    assert capsys.readouterr().err.splitlines()[-1] == (
        f"gas_coverage: error: --jobs must be from 1 to {gas_coverage.MAX_JOBS}"
    )


def test_report_lists_each_named_branch() -> None:
    inventory = gas_coverage.InventoryReply(
        0, frozenset({"opcode.sload.warm", "opcode.sload.cold", "opcode.memory.expand"})
    )
    counts = gas_coverage.Counts(
        gas_rules=Counter({"opcode.sload.cold": 3, "opcode.sload.warm": 1}), state_transactions=2
    )
    report = "\n".join(gas_coverage.render_fork("berlin", inventory, counts))
    assert "Observed **2 of 3** instrumented gas rules." in report
    assert "| `opcode.sload.cold` | 3 |" in report
    assert "| `opcode.sload.warm` | 1 |" in report
    assert report.endswith("- `opcode.memory.expand`")


def test_report_orders_forks_and_networks_by_activation() -> None:
    report = gas_coverage.Report()
    report.counts = {
        "berlin": gas_coverage.Counts(),
        "frontier": gas_coverage.Counts(),
        "bpo2": gas_coverage.Counts(),
        "daoFork": gas_coverage.Counts(),
    }
    for network in ("Amsterdam", "Berlin", "Frontier", "NewNetwork", "BPO2"):
        case = Case("execution-spec-tests", "", network, "state_test", "case", "case.json")
        report.outcome(case, "skipped")
    indices = {"frontier": 0, "daoFork": 2, "berlin": 11, "bpo2": 23}

    def inventory(request: Mapping[str, object]) -> dict[str, JsonValue]:
        fork = request["fork"]
        assert isinstance(fork, str), request
        return {"forkIndex": indices[fork], "gasRules": ["opcode.fixed-price.0"]}

    lines = gas_coverage.render_report(report, {}, inventory).splitlines()
    headings = [line[3:] for line in lines if line[3:] in indices and line.startswith("## ")]
    networks = [line.split(" | ")[1] for line in lines if line.startswith("| execution-spec-tests")]
    assert headings == ["frontier", "daoFork", "berlin", "bpo2"]
    assert networks == ["Frontier", "Berlin", "BPO2", "Amsterdam", "NewNetwork"]


def test_selection_and_partition_keep_every_variant() -> None:
    def case(network: str, name: str, path: str) -> Case:
        return Case("execution-spec-tests", "", network, "state_test", name, path)

    cold = case("Amsterdam", "cold", "fixtures/group/shared.json")
    warm = case("Amsterdam", "warm", "fixtures/group/shared.json")
    other = case("Amsterdam", "other", "fixtures/group/other.json")
    selected = gas_coverage.select_cases(
        [
            warm,
            case("Berlin", "cold", cold.path),
            case("Amsterdam", "nearby", "fixtures/group_other/shared.json"),
            cold,
            other,
        ],
        {"Amsterdam"},
        {"state_test"},
        PurePosixPath("fixtures/group"),
    )
    assert selected == [other, cold, warm]
    assert gas_coverage.partition_cases(selected, 3) == [[cold, warm], [other]]


def test_skip_reason_follows_parity_plans_and_exclusions(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setitem(runners.NOT_YET, "planned_test", "the runner that brings it")
    monkeypatch.setitem(catalogue.EXCLUDED_FORMATS, "excluded_test", "outside parity's scope")

    def reason(fork: str, group: str) -> str:
        case = Case("execution-spec-tests", "", fork, group, "case", "case.json")
        return gas_coverage.skip_reason(case, {})

    assert reason("Berlin", "state_test") == ""
    assert reason("Berlin", "planned_test") == "the runner that brings it"
    assert reason("Berlin", "excluded_test") == "outside parity's scope"
    assert reason("Berlin", "blockchain_test_engine") == (
        "the coverage runner does not replay this fixture format"
    )
    assert reason("BPO2ToBPO3AtTime15k", "state_test") == (
        "no parity runner for this fixture at this network"
    )
    assert reason("UnknownNetwork", "blockchain_test") == (
        "fixture network is outside the implemented execution forks"
    )


@pytest.mark.parametrize("group", [None, "state_test"])
def test_skip_reason_uses_listed_disagreements(group: str | None) -> None:
    case = Case("execution-spec-tests", "", "Berlin", "state_test", "case", "case.json")
    disagreements = {("case", group): {"reason": "fixture disagrees"}}
    assert gas_coverage.skip_reason(case, disagreements) == "listed parity disagreement"


@pytest.mark.parametrize(
    ("reply", "error"),
    [
        ("!\n", "gas-coverage returned invalid JSON for the inventory request for berlin"),
        (
            "[" * 100_000,
            "gas-coverage returned invalid JSON for the inventory request for berlin",
        ),
        # JSON has no NaN, and an object names each key once.
        (
            '{"forkIndex":NaN}\n',
            "gas-coverage returned invalid JSON for the inventory request for berlin",
        ),
        (
            '{"forkIndex":0,"forkIndex":1}\n',
            "gas-coverage returned invalid JSON for the inventory request for berlin",
        ),
        ("[]\n", "gas-coverage returned a non-object reply to the inventory request for berlin"),
        (
            '{"error":0}\n',
            "gas-coverage returned an invalid error for the inventory request for berlin",
        ),
        (
            '{"error":{"code":true,"message":"invalid fork"}}\n',
            "gas-coverage returned an invalid error for the inventory request for berlin",
        ),
        (
            '{"error":{"code":0,"message":"invalid fork"}}\n',
            "gas-coverage rejected the inventory request for berlin: invalid fork",
        ),
    ],
)
def test_bridge_diagnostics(reply: str, error: str) -> None:
    # py_ecc raises the recursion limit to 100,000 when another test module imports it.
    # At that limit, Python 3.10 and 3.11 overflow an 8 MiB stack on the nested reply.
    limit = sys.getrecursionlimit()
    sys.setrecursionlimit(1000)
    try:
        with raises(RuntimeError, error):
            gas_coverage.decode_reply(reply.encode(), "inventory", "inventory request for berlin")
    finally:
        sys.setrecursionlimit(limit)


def test_bridge_distinguishes_fixture_error_from_invalid_reply() -> None:
    request = "state request for berlin"
    with raises(gas_coverage.FixtureError, "nonceTooHigh"):
        gas_coverage.decode_reply(
            b'{"error":{"code":0,"message":"nonceTooHigh"}}', "state", request
        )
    with raises(RuntimeError, f"gas-coverage returned an invalid error for the {request}"):
        gas_coverage.decode_reply(b'{"error":{"message":"nonceTooHigh"}}', "state", request)


@pytest.fixture
def bridge_child(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> BridgeChild:
    """Start a test program through the same pipes as the fixture runner."""
    start = subprocess.Popen
    processes: list[subprocess.Popen[bytes]] = []

    # The bridge starts its child with these arguments alone.
    def record(
        command: list[str], *, stdin: int, stdout: int, bufsize: int
    ) -> subprocess.Popen[bytes]:
        process = start(command, stdin=stdin, stdout=stdout, bufsize=bufsize)
        processes.append(process)
        return process

    def program(source: str) -> tuple[Path, list[subprocess.Popen[bytes]]]:
        script = tmp_path / "child.py"
        script.write_text(source)
        executable = tmp_path / "child"
        executable.write_text(f"#!/bin/sh\nexec {shlex.join([sys.executable, str(script)])}\n")
        executable.chmod(0o700)
        return executable, processes

    monkeypatch.setattr(gas_coverage.subprocess, "Popen", record)
    return program


def test_bridge_transfers_multiple_large_messages(bridge_child: BridgeChild) -> None:
    executable, processes = bridge_child(
        "import json, sys\n"
        "for line in sys.stdin:\n"
        "    request = json.loads(line)\n"
        "    print(json.dumps({'echo': request['data']}), flush=True)\n"
    )
    with gas_coverage.open_bridge(executable) as bridge:
        for data in ("a" * 250_000, "b" * 130_000):
            assert bridge.request({"kind": "state", "fork": "berlin", "data": data}) == {
                "echo": data
            }
    assert processes[0].returncode == 0


@pytest.mark.parametrize(
    ("source", "payload_size", "action"),
    [
        ("import time\ntime.sleep(30)\n", 1_000_000, "sending"),
        (
            "import sys, time\nsys.stdin.readline()\n"
            "print('{', end='', flush=True)\ntime.sleep(30)\n",
            0,
            "waiting for",
        ),
    ],
    ids=["full input pipe", "partial output line"],
)
def test_bridge_times_out_and_reaps_child(
    bridge_child: BridgeChild, source: str, payload_size: int, action: str
) -> None:
    executable, processes = bridge_child(source)
    with (
        raises(RuntimeError, f"gas-coverage timed out while {action} the state request for berlin"),
        gas_coverage.open_bridge(executable, timeout=0.5) as bridge,
    ):
        bridge.request({"kind": "state", "fork": "berlin", "data": "x" * payload_size})
    assert processes[0].returncode == -signal.SIGKILL


def test_bridge_reaps_child_after_early_eof(bridge_child: BridgeChild) -> None:
    executable, processes = bridge_child("import sys\nsys.stdin.readline()\n")
    with (
        raises(
            RuntimeError, "gas-coverage stopped before replying to the inventory request for berlin"
        ),
        gas_coverage.open_bridge(executable) as bridge,
    ):
        bridge.request({"kind": "inventory", "fork": "berlin"})
    assert processes[0].returncode is not None


def test_bridge_reaps_a_child_that_ignores_eof(bridge_child: BridgeChild) -> None:
    executable, processes = bridge_child("import sys, time\nsys.stdin.read()\ntime.sleep(30)\n")
    with (
        raises(RuntimeError, "gas-coverage did not exit after closing its input"),
        gas_coverage.open_bridge(executable, exit_timeout=0.5),
    ):
        pass
    assert processes[0].returncode == -signal.SIGKILL


def test_bridge_reaps_child_on_replay_failure(bridge_child: BridgeChild) -> None:
    executable, processes = bridge_child("import time\ntime.sleep(30)\n")
    with raises(ValueError, "caller failed"), gas_coverage.open_bridge(executable):
        raise ValueError("caller failed")
    assert processes[0].returncode == -signal.SIGKILL


def test_reject_duplicate_inventory_and_invalid_event_counts() -> None:
    with raises(RuntimeError, "duplicate gas rules in the berlin inventory"):
        gas_coverage.parse_inventory_reply({"forkIndex": 0, "gasRules": ["warm", "warm"]}, "berlin")
    invalids: tuple[JsonValue, ...] = (["warm"], {"warm": -1}, {"warm": 0}, {"warm": True}, {"": 1})
    for invalid in invalids:
        with raises(RuntimeError, "gas-coverage returned invalid gas event counts"):
            gas_coverage.gas_events({"gasRules": invalid})


@pytest.mark.parametrize("response", [{"gasRules": []}, {"forkIndex": True, "gasRules": []}])
def test_inventory_reply_requires_a_valid_index(response: dict[str, JsonValue]) -> None:
    with raises(RuntimeError, "invalid fork index in the berlin inventory"):
        gas_coverage.parse_inventory_reply(response, "berlin")


@pytest.mark.parametrize("rules", [None, "warm", [""], [0]])
def test_inventory_reply_requires_valid_rules(rules: JsonValue) -> None:
    with raises(RuntimeError, "invalid gas rule inventory for berlin"):
        gas_coverage.parse_inventory_reply({"forkIndex": 0, "gasRules": rules}, "berlin")


@pytest.mark.parametrize(
    ("field", "invalid"),
    [
        ("stateRoot", "01"),
        ("logsHash", "z1" * 32),
        ("gasUsed", True),
        ("succeeded", 1),
        ("receipt", "00 01"),
    ],
)
def test_state_reply_rejects_missing_or_malformed_fields(field: str, invalid: JsonValue) -> None:
    reply = {
        "stateRoot": "01" * 32,
        "logsHash": "02" * 32,
        "gasUsed": 21_000,
        "succeeded": True,
        "receipt": "03",
        "gasRules": {},
    }
    with raises(RuntimeError, f"gas-coverage returned invalid {field}"):
        gas_coverage.parse_state_reply({**reply, field: invalid})
    del reply[field]
    with raises(RuntimeError, f"gas-coverage returned invalid {field}"):
        gas_coverage.parse_state_reply(reply)


@pytest.mark.parametrize(
    ("response", "field"),
    [
        ({"receipts": []}, "state"),
        ({"state": "g0", "receipts": []}, "state"),
        ({"state": "01"}, "receipts"),
        ({"state": "01", "receipts": {"0": "02"}}, "receipts"),
        ({"state": "01", "receipts": ["02", "0"]}, "receipt 1"),
    ],
)
def test_block_reply_rejects_missing_or_malformed_fields(
    response: dict[str, JsonValue], field: str
) -> None:
    with raises(RuntimeError, f"gas-coverage returned invalid {field}"):
        gas_coverage.parse_block_reply({**response, "gasRules": {}})


@pytest.mark.parametrize(
    ("field", "value", "message"),
    [
        ("stateRoot", "ff" * 32, "state root differs"),
        ("logsHash", "ff" * 32, "logs hash differs"),
        ("gasUsed", 21_001, "gas used differs"),
        ("succeeded", False, "transaction status differs"),
        ("receipt", "ff", "receipt bytes differ"),
    ],
)
def test_state_output_mismatch_discards_events(
    monkeypatch: pytest.MonkeyPatch, field: str, value: JsonValue, message: str
) -> None:
    case = Case("execution-spec-tests", "", "Amsterdam", "state_test", "case", "case.json")
    post = {
        "hash": "0x" + "01" * 32,
        "logs": "0x" + "02" * 32,
        "receipt": {"cumulativeGasUsed": "0x5208", "status": True, "rlp": "0x03"},
    }
    monkeypatch.setattr(
        runners, "state_test_input", lambda *_: (("glamsterdam", 1, b"tx", b"pre", b"env"), post)
    )
    response: dict[str, JsonValue] = {
        "stateRoot": "01" * 32,
        "logsHash": "02" * 32,
        "gasUsed": 21_000,
        "succeeded": True,
        "receipt": "03",
        "gasRules": {"opcode.sload.warm": 1},
    }
    report = gas_coverage.replay_cases(Path(), [case], lambda _: {**response, field: value})
    assert report.counts == {}
    assert report.failures == [(case, message)]


def test_expected_admission_error_supplies_no_coverage(monkeypatch: pytest.MonkeyPatch) -> None:
    case = Case("execution-spec-tests", "", "Amsterdam", "state_test", "case", "case.json")
    post = {"expectException": "TransactionException.NONCE_MISMATCH_TOO_HIGH"}
    monkeypatch.setattr(
        runners, "state_test_input", lambda *_: (("glamsterdam", 1, b"tx", b"pre", b"env"), post)
    )

    def reject(_payload: Mapping[str, object]) -> NoReturn:
        raise gas_coverage.FixtureError("nonceTooHigh")

    report = gas_coverage.replay_cases(Path(), [case], reject)
    assert report.counts == {"glamsterdam": gas_coverage.Counts()}
    lines = gas_coverage.render_fork(
        "glamsterdam",
        gas_coverage.InventoryReply(0, frozenset({"opcode.sload.warm"})),
        report.counts["glamsterdam"],
    )
    assert "Observed **0 of 1** instrumented gas rules." in lines
    assert "- `opcode.sload.warm`" in lines
    assert report.failures == []
    assert list(report.outcomes) == [
        (case.suite, case.fork, case.group, "checked without observed events", "")
    ]


@pytest.mark.parametrize(
    ("expected", "rejection", "diagnostic"),
    [
        pytest.param(
            "TransactionException.NONCE_MISMATCH_TOO_HIGH",
            "nonceTooLow (expected := 5) (nonce := 4)",
            "('TransactionException.NONCE_MISMATCH_TOO_HIGH', "
            "'nonceTooLow (expected := 5) (nonce := 4)')",
            id="wrong-rejection-reason",
        ),
        pytest.param(
            None,
            "nonceTooHigh (expected := 0) (nonce := 1)",
            "nonceTooHigh (expected := 0) (nonce := 1)",
            id="unexpected-rejection",
        ),
        pytest.param(
            "TransactionException.NONCE_MISMATCH_TOO_HIGH",
            None,
            "transaction accepted despite expected exception "
            "TransactionException.NONCE_MISMATCH_TOO_HIGH",
            id="unexpected-acceptance",
        ),
    ],
)
def test_admission_expectation_mismatch_supplies_no_coverage(
    monkeypatch: pytest.MonkeyPatch, expected: str | None, rejection: str | None, diagnostic: str
) -> None:
    case = Case("execution-spec-tests", "", "Amsterdam", "state_test", "case", "case.json")
    post: dict[str, JsonValue] = {"hash": "0x" + "01" * 32, "logs": "0x" + "02" * 32}
    if expected is not None:
        post["expectException"] = expected
    monkeypatch.setattr(
        runners, "state_test_input", lambda *_: (("glamsterdam", 1, b"tx", b"pre", b"env"), post)
    )

    # The accepted reply matches the fixture's state root and logs hash and carries a gas event.
    # Counting it despite the expected exception would add a transaction and an event.
    def request(_payload: Mapping[str, object]) -> dict[str, JsonValue]:
        if rejection is not None:
            raise gas_coverage.FixtureError(rejection)
        return {
            "stateRoot": "01" * 32,
            "logsHash": "02" * 32,
            "gasUsed": 21_000,
            "succeeded": True,
            "receipt": "03",
            "gasRules": {"transaction.base.other-no-value": 1},
        }

    report = gas_coverage.replay_cases(Path(), [case], request)
    assert report.outcomes == {
        (case.suite, case.fork, case.group, "failed", "parity check failed"): 1
    }
    assert report.failures == [(case, diagnostic)]
    assert report.counts == {}


def test_later_block_failure_discards_earlier_events(monkeypatch: pytest.MonkeyPatch) -> None:
    case = Case(
        "execution-spec-tests",
        "",
        "CancunToPragueAtTime15k",
        "blockchain_test",
        "case",
        "case.json",
    )

    def check_fixture(_root: Path, _case: Case, transition: legacy.BlockTransition) -> None:
        transition({}, b"", [], "dencun", b"block", False, None)
        pytest.fail("the next block failed its parity check")

    monkeypatch.setattr(runners, "check_blockchain_test", check_fixture)
    response: dict[str, JsonValue] = {
        "state": "01",
        "receipts": [],
        "gasRules": {"opcode.sload.cold": 1},
    }
    report = gas_coverage.replay_cases(Path(), [case], lambda _: response)
    assert report.counts == {}
    assert report.failures == [(case, "the next block failed its parity check")]


@pytest.mark.parametrize(
    ("suite", "network", "fork"),
    [
        ("execution-spec-tests", "Amsterdam", "glamsterdam"),
        ("execution-spec-tests", "AmsterdamToBPOIncreaseAtTime15k", "glamsterdam"),
        ("execution-spec-tests", "BPO2ToAmsterdamAtTime15k", None),
        # The Bogota of hegota-devnet-1 is Hegotá, and no other suite places it.
        (catalogue.HEGOTA_DEVNET, "Bogota", "hegota"),
        (catalogue.HEGOTA_DEVNET, "BogotaBPOIncrease", "hegota"),
        (catalogue.HEZE_DEVNET, "Bogota", None),
    ],
)
def test_network_with_no_accepted_blocks_has_empty_counts(
    monkeypatch: pytest.MonkeyPatch, suite: str, network: str, fork: str | None
) -> None:
    monkeypatch.setattr(runners, "check_blockchain_test", lambda *_: None)
    case = Case(suite, "", network, "blockchain_test", "case", "case.json")
    expected = {fork: gas_coverage.Counts()} if fork is not None else {}
    assert gas_coverage.replay_blockchain(Path(), case, lambda _: {}) == expected


@pytest.fixture(scope="module")
def coverage_executable() -> Path:
    executable = gas_coverage.EXECUTABLE
    if not executable.is_file():
        message = "build the fixture runner with lake build gas-coverage"
        if os.environ.get("ETHLIB_REQUIRE_GAS_COVERAGE") == "1":
            pytest.fail(message)
        pytest.skip(message)
    return executable


@pytest.fixture(scope="module")
def observer(coverage_executable: Path) -> Iterator[gas_coverage.Request]:
    with gas_coverage.open_bridge(coverage_executable) as bridge:
        inventories: dict[str, frozenset[str]] = {}

        # Every observed rule must be in its fork's inventory, as the report requires.
        def request(payload: Mapping[str, object]) -> dict[str, JsonValue]:
            reply = bridge.request(payload)
            rules = reply.get("gasRules")
            if payload["kind"] != "inventory" and isinstance(rules, dict):
                fork = payload["fork"]
                assert isinstance(fork, str), payload
                if fork not in inventories:
                    inventory = bridge.request({"kind": "inventory", "fork": fork})
                    inventories[fork] = gas_coverage.parse_inventory_reply(inventory, fork).rules
                unexpected = sorted(rules.keys() - inventories[fork])
                assert not unexpected, f"gas rules missing from the {fork} inventory: {unexpected}"
            return reply

        yield request


@pytest.mark.archive(catalogue.EXECUTION, PRAGUE_TRANSACTION_VALIDITY)
def test_pinned_calldata_floor_rejection_records_zero_counts(
    archive: Path, observer: gas_coverage.Request
) -> None:
    # The gas limit of 21,009 covers the intrinsic cost of 21,004.
    # EIP-7623 sets a floor of 21,010 for one zero calldata byte.
    # The limit is one gas below that floor, so the fixture expects a floor rejection.
    case = Case(
        "execution-spec-tests",
        "",
        "Prague",
        "state_test",
        "tests/prague/eip7623_increase_calldata_cost/test_transaction_validity.py"
        "::test_transaction_validity_type_0[fork_Prague-state_test-to_eoa-type_0-protected-"
        "insufficient_gas-floor_gas_greater_than_intrinsic_gas]",
        PRAGUE_TRANSACTION_VALIDITY,
    )
    report = gas_coverage.replay_cases(archive, [case], observer)
    assert report.outcomes == {
        (case.suite, case.fork, case.group, "checked without observed events", ""): 1
    }
    assert report.failures == []
    assert report.counts == {"pectra": gas_coverage.Counts()}


def test_vendored_dao_transition(observer: gas_coverage.Request) -> None:
    cases = [
        case
        for case in catalogue.legacy_cases(gas_coverage.VENDORED_LEGACY)
        if case.fork == gas_coverage.DAO and case.group == gas_coverage.LEGACY_FORMAT
    ]
    report = gas_coverage.replay_cases(gas_coverage.VENDORED_LEGACY, cases, observer)
    # The four pinned sequences contain 20 accepted blocks before block 5 and 25 from block 5 on.
    assert len(cases) == 4
    assert report.failures == []
    assert {name: counts.blocks for name, counts in report.counts.items()} == {
        "homestead": 20,
        "daoFork": 25,
    }
    # The accepted blocks contain 17 transactions before block 5 and 25 from block 5 on.
    assert report.counts["homestead"].gas_rules["transaction.base.fixed"] == 17
    assert report.counts["daoFork"].gas_rules["transaction.base.fixed"] == 25
    # Before the fork, four writes set a zero slot. From the fork, five writes pay the reset price.
    assert report.counts["homestead"].gas_rules["opcode.sstore.set-execution-charge"] == 4
    assert report.counts["daoFork"].gas_rules["opcode.sstore.reset-execution-charge"] == 5


def test_cli_reports_legacy_receipt_mismatch(
    coverage_executable: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    read_fixture = legacy.fixture
    case = next(
        case
        for case in gas_coverage.source_cases(gas_coverage.LEGACY, catalogue.LEGACY)
        if case.fork == gas_coverage.DAO and case.path.endswith("/DaoTransactions.json")
    )

    def fixture_with_receipt(root: Path, selected: Case) -> dict[str, JsonValue]:
        fixture = read_fixture(root, selected)
        if selected != case:
            return fixture
        fixture = deepcopy(fixture)
        # The legacy fixture pins the receipt root but gives no encoded receipts.
        # Its first block has one transaction, so supply one incorrect receipt to test the check.
        as_object(fixture, "blocks", 0)["receipts"] = [{"rlp": "0x00"}]
        return fixture

    monkeypatch.setattr(legacy, "fixture", fixture_with_receipt)
    monkeypatch.setattr(
        sys,
        "argv",
        [
            "gas_coverage",
            "--suite",
            gas_coverage.LEGACY,
            "--network",
            gas_coverage.DAO,
            "--executable",
            str(coverage_executable),
        ],
    )
    with raises(SystemExit, "1"):
        gas_coverage.main()
    failure = (
        f"| {case.suite} | `{case.id}` | {case.fork} | {case.group} | "
        "block receipt 0 bytes differ |"
    )
    assert failure in capsys.readouterr().out.splitlines()


@pytest.mark.archive(
    catalogue.EXECUTION,
    f"{VALUE_MOVING_TRANSACTIONS}/value_contract_creation_tx.json",
    f"{VALUE_MOVING_TRANSACTIONS}/value_moving_transactions.json",
)
@pytest.mark.parametrize(
    ("test_name", "variant", "base"),
    [
        # The first two fixtures send value in a creation and in a self-call.
        ("value_contract_creation_tx", "success-non-zero_value", "creation"),
        ("value_moving_transactions", "non-zero_value-recipient_type_RecipientType.SELF", "self"),
        (
            "value_moving_transactions",
            "zero_value-recipient_type_RecipientType.EOA",
            "other-no-value",
        ),
        (
            "value_moving_transactions",
            "non-zero_value-recipient_type_RecipientType.EOA",
            "other-value",
        ),
    ],
)
def test_pinned_intrinsic_base_cases(
    archive: Path, observer: gas_coverage.Request, test_name: str, variant: str, base: str
) -> None:
    case = Case(
        "execution-spec-tests",
        "",
        "Amsterdam",
        "state_test",
        "tests/amsterdam/eip2780_reduce_intrinsic_tx_gas/test_value_moving_transactions.py"
        f"::test_{test_name}[fork_Amsterdam-state_test-{variant}]",
        f"{VALUE_MOVING_TRANSACTIONS}/{test_name}.json",
    )
    counts = gas_coverage.replay_state(archive, case, observer)["glamsterdam"]
    assert counts.state_transactions == 1
    assert {
        rule: n for rule, n in counts.gas_rules.items() if rule.startswith("transaction.base.")
    } == {f"transaction.base.{base}": 1}


@pytest.mark.archive(catalogue.EXECUTION, SLOAD)
def test_pinned_sload_branches(archive: Path, observer: gas_coverage.Request) -> None:
    # EIP-2929 makes the slot warm through the access list or a prior access in the same scope.
    # A reverted subcall's access does not warm the caller's slot.
    witnesses = [
        ("sload_gas", "state_test-cold", 1, 0),
        ("sload_gas", "state_test-warm", 0, 1),
        ("sload_warm_after_prior_touch", "state_test", 1, 1),
        ("sload_warmth_reverts_on_subcall_revert", "state_test", 2, 0),
    ]
    for name, variant, cold, warm in witnesses:
        case = Case(
            "execution-spec-tests",
            "",
            "Amsterdam",
            "state_test",
            "tests/amsterdam/eip8038_state_access_gas_cost_increase/test_sload_gas.py"
            f"::test_{name}[fork_Amsterdam-{variant}]",
            f"{SLOAD}/{name}.json",
        )
        counts = gas_coverage.replay_state(archive, case, observer)["glamsterdam"]
        assert counts.state_transactions == 1
        assert counts.gas_rules["opcode.sload.cold"] == cold
        assert counts.gas_rules["opcode.sload.warm"] == warm


def transition_case(archive: Path) -> Case:
    (name,) = json.loads((archive / TRANSITION).read_text())
    return Case(
        "execution-spec-tests", "", "BPO2ToAmsterdamAtTime15k", "blockchain_test", name, TRANSITION
    )


@pytest.mark.archive(catalogue.EXECUTION, TRANSITION)
def test_pinned_sstore_transition(archive: Path, observer: gas_coverage.Request) -> None:
    counts = gas_coverage.replay_blockchain(archive, transition_case(archive), observer)
    assert {fork: result.blocks for fork, result in counts.items()} == {"bpo2": 1, "glamsterdam": 1}
    # The transaction in each block writes 1 to an empty slot with 0x6001600055.
    # The system calls of the block also write slots, but replay does not count their steps.
    common = {"opcode.sstore.cold": 1, "opcode.sstore.sentry-passed": 1}
    assert {
        fork: {rule: n for rule, n in result.gas_rules.items() if rule.startswith("opcode.sstore.")}
        for fork, result in counts.items()
    } == {
        "bpo2": {**common, "opcode.sstore.set-execution-charge": 1},
        "glamsterdam": {
            **common,
            "opcode.sstore.clean-write-execution-charge": 1,
            "opcode.sstore.new-slot-state-charge": 1,
        },
    }


@pytest.mark.archive(catalogue.EXECUTION, BEACON_ROOT_CALL)
def test_pinned_transaction_reads_beacon_root(
    archive: Path, observer: gas_coverage.Request
) -> None:
    case = Case(
        "execution-spec-tests",
        "",
        "Cancun",
        "blockchain_test",
        "tests/cancun/eip4788_beacon_root/test_beacon_root_contract.py"
        "::test_tx_to_beacon_root_contract"
        "[fork_Cancun-tx_type_0-blockchain_test-call_beacon_root_contract_True-"
        "auto_access_list_False]",
        BEACON_ROOT_CALL,
    )
    counts = gas_coverage.replay_blockchain(archive, case, observer)["dencun"]
    assert counts.blocks == 1
    # The transaction reads the timestamp and root that the implicit call stored.
    assert {
        rule: n
        for rule, n in counts.gas_rules.items()
        if rule.startswith(("opcode.sload.", "opcode.sstore."))
    } == {"opcode.sload.cold": 2}


@pytest.mark.archive(catalogue.EXECUTION, IMPLICIT_REQUESTS)
@pytest.mark.parametrize("kind", REQUEST_KINDS)
def test_pinned_implicit_request_contract_calls(
    archive: Path, observer: gas_coverage.Request, kind: str
) -> None:
    case = Case(
        "execution-spec-tests",
        "",
        "Amsterdam",
        "blockchain_test",
        f"{REQUEST_TESTS}/test_modified_builder_contract.py::test_partial_request_records"
        f"[fork_Amsterdam-request_class_{kind}-blockchain_test-one_byte]",
        IMPLICIT_REQUESTS,
    )
    # The block has no transactions, so its requests come from a system call.
    counts = gas_coverage.replay_blockchain(archive, case, observer)["glamsterdam"]
    assert counts.blocks == 1
    assert not counts.gas_rules


@pytest.mark.archive(catalogue.EXECUTION, REQUEST_SUBMISSIONS)
@pytest.mark.parametrize("kind", REQUEST_KINDS)
def test_pinned_request_contract_submissions(
    archive: Path, observer: gas_coverage.Request, kind: str
) -> None:
    case = Case(
        "execution-spec-tests",
        "",
        "Amsterdam",
        "blockchain_test",
        f"{REQUEST_TESTS}/test_request_predeploys.py::test_request_overpayment"
        f"[fork_Amsterdam-request_class_{kind}-blockchain_test]",
        REQUEST_SUBMISSIONS,
    )
    # The transaction calls the request contract, which runs one LOG.
    counts = gas_coverage.replay_blockchain(archive, case, observer)["glamsterdam"]
    assert counts.blocks == 1
    assert counts.gas_rules["opcode.log.per-data-byte"] == 1
    assert counts.gas_rules["opcode.log.zero-data"] == 0


@pytest.mark.archive(catalogue.EXECUTION, BERLIN_LOG_GAS)
# The topic label counts each LOG with topics once, whatever its number of topics.
@pytest.mark.parametrize(
    ("topics", "logs_with_topics"),
    [
        pytest.param(0, 0, id="LOG0"),
        pytest.param(1, 3, id="LOG1"),
        pytest.param(4, 3, id="LOG4"),
    ],
)
def test_pinned_log_topics_and_zero_data(
    archive: Path, observer: gas_coverage.Request, topics: int, logs_with_topics: int
) -> None:
    name = (
        "tests/frontier/opcodes/test_log.py::test_gas"
        f"[fork_Berlin-state_test-data_size_0-opcode_LOG{topics}-topics_{topics}]"
    )
    case = Case("execution-spec-tests", "", "Berlin", "state_test", name, BERLIN_LOG_GAS)
    counts = gas_coverage.replay_state(archive, case, observer)["berlin"]
    assert counts.state_transactions == 1
    # Three calls pay for a LOG with empty data.
    # The call with one gas too little runs out of gas at the LOG.
    assert counts.gas_rules["opcode.log.zero-data"] == 3
    assert counts.gas_rules["opcode.log.per-topic"] == logs_with_topics
    assert counts.gas_rules["opcode.log.per-data-byte"] == 0


@pytest.mark.archive(catalogue.EXECUTION, FRONTIER_CALL_MEMORY)
def test_pinned_call_memory(archive: Path, observer: gas_coverage.Request) -> None:
    # CALL grows memory to 128 bytes before it returns early for insufficient balance.
    # The following MSTORE writes bytes 64 through 95 within that memory.
    (name,) = json.loads((archive / FRONTIER_CALL_MEMORY).read_text())
    case = Case("execution-spec-tests", "", "Frontier", "state_test", name, FRONTIER_CALL_MEMORY)
    counts = gas_coverage.replay_state(archive, case, observer)["frontier"]
    assert counts.state_transactions == 1
    assert counts.gas_rules["opcode.call.grant-returned-without-child"] == 1
    assert counts.gas_rules["opcode.memory.expand"] == 1
    assert counts.gas_rules["opcode.memory.within-size"] == 1


@pytest.mark.archive(catalogue.EXECUTION, CALLDATA_FLOOR_REFUNDS)
@pytest.mark.parametrize(
    ("relation", "expected"),
    [
        ("LESS_THAN", {"transaction.calldata-floor.at-floor": 1}),
        ("EQUAL_TO", {"transaction.calldata-floor.at-floor": 1}),
        (
            "GREATER_THAN",
            {"transaction.calldata-floor.above-floor": 1, "transaction.refund.below-cap": 1},
        ),
    ],
)
def test_pinned_calldata_floor_refunds(
    archive: Path, observer: gas_coverage.Request, relation: str, expected: dict[str, int]
) -> None:
    name = (
        "tests/prague/eip7623_increase_calldata_cost/test_refunds.py::"
        "test_gas_refunds_from_data_floor"
        "[fork_Prague-state_test-refund_type_RefundType.STORAGE_CLEAR-"
        f"refund_test_type_RefundTestType.EXECUTION_GAS_MINUS_REFUND_{relation}_DATA_FLOOR]"
    )
    case = Case("execution-spec-tests", "", "Prague", "state_test", name, CALLDATA_FLOOR_REFUNDS)
    rules = gas_coverage.replay_state(archive, case, observer)["pectra"].gas_rules
    # The 4,800 gas refund leaves 21,419, 21,420 or 21,421 gas before the EIP-7623 floor.
    # At the floor of 21,420 the settled gas can hide the refund.
    assert {
        rule: count
        for rule, count in rules.items()
        if rule.startswith(("transaction.calldata-floor.", "transaction.refund."))
    } == expected


@pytest.mark.archive(catalogue.EXECUTION, SSTORE_REFUND_CAP_EQUALITY)
def test_pinned_refund_equals_cap(archive: Path, observer: gas_coverage.Request) -> None:
    name = (
        "tests/amsterdam/eip8038_state_access_gas_cost_increase/test_sstore_refunds.py::"
        "test_sstore_refund_cap_exact_equality[fork_Amsterdam-state_test]"
    )
    case = Case(
        "execution-spec-tests", "", "Amsterdam", "state_test", name, SSTORE_REFUND_CAP_EQUALITY
    )
    rules = gas_coverage.replay_state(archive, case, observer)["glamsterdam"].gas_rules
    # The refund counter and the cap are both 11,616 gas.
    # The pinned receipt uses 46,464 gas, above the calldata floor of 15,000 gas.
    # With no data, the floor is the EIP-2780 base cost of a call to another account.
    assert {
        rule: count
        for rule, count in rules.items()
        if rule.startswith(("transaction.calldata-floor.", "transaction.refund."))
    } == {"transaction.calldata-floor.above-floor": 1, "transaction.refund.at-cap": 1}


@pytest.mark.archive(catalogue.EXECUTION, SSTORE_RESTORATION)
def test_pinned_sstore_restores_a_new_slot(archive: Path, observer: gas_coverage.Request) -> None:
    (name,) = json.loads((archive / SSTORE_RESTORATION).read_text())
    case = Case("execution-spec-tests", "", "Amsterdam", "state_test", name, SSTORE_RESTORATION)
    counts = gas_coverage.replay_state(archive, case, observer)["glamsterdam"]
    # The two writes move the same slot from 0 to 1 and back to 0.
    assert {
        rule: count for rule, count in counts.gas_rules.items() if rule.startswith("opcode.sstore.")
    } == {
        "opcode.sstore.sentry-passed": 2,
        "opcode.sstore.cold": 1,
        "opcode.sstore.warm": 1,
        "opcode.sstore.clean-write-execution-charge": 1,
        "opcode.sstore.dirty-write": 1,
        "opcode.sstore.new-slot-state-charge": 1,
        "opcode.sstore.clear-new-slot-state-refill": 1,
        "opcode.sstore.restore-original-refund": 1,
    }


@pytest.mark.archive(
    catalogue.LEGACY,
    *(f"{catalogue.LEGACY_ROOT}/{path}" for path in gas_coverage.LEGACY_GAS_CASES),
)
def test_pinned_legacy_gas_branches(archive: Path, observer: gas_coverage.Request) -> None:
    root = archive / catalogue.LEGACY_ROOT
    labels = {
        "frontier": "opcode.create.skipped-before-grant",
        "homestead": "opcode.create.skipped-before-grant",
        "tangerineWhistle": "opcode.create.skipped-before-grant",
        "istanbul": "opcode.sstore.clear-refund-debit",
    }
    report = gas_coverage.replay_cases(
        root,
        [
            case
            for case in gas_coverage.source_cases(gas_coverage.LEGACY, catalogue.LEGACY)
            if case.path in gas_coverage.LEGACY_GAS_CASES
        ],
        observer,
    )
    assert report.failures == []
    assert report.counts.keys() == labels.keys()
    for fork, label in labels.items():
        assert report.counts[fork].blocks == 1
        assert report.counts[fork].gas_rules[label] == 1


def test_pinned_block_counts_push0_halt_in_paris(observer: gas_coverage.Request) -> None:
    path = "Cancun/BlockchainTests/GeneralStateTests/Shanghai/stEIP3855-push0/push0Gas.json"
    case = Case(
        gas_coverage.LEGACY,
        "",
        "Paris",
        gas_coverage.LEGACY_FORMAT,
        f"{path}::push0Gas_d0g0v0_Paris",
        path,
    )
    counts = gas_coverage.replay_blockchain(gas_coverage.VENDORED_LEGACY, case, observer)["paris"]
    assert counts.blocks == 1
    assert counts.gas_rules["halt.invalid-opcode"] == 1


@pytest.mark.archive(
    catalogue.EXECUTION,
    BERLIN_SELFDESTRUCT_WARM,
    BERLIN_SELFDESTRUCT_COLD,
    AMSTERDAM_SELFDESTRUCT_NEW,
    AMSTERDAM_SELFDESTRUCT_EXISTING,
)
@pytest.mark.parametrize(
    ("network", "fork", "name", "path", "expected"),
    [
        # The child sends its balance to its caller, the warm transaction destination.
        # The refund counter of 144,000 exceeds the cap of 67,581.
        pytest.param(
            "Berlin",
            "berlin",
            "tests/ported_static/stRefundTest/test_refund_suicide50procent_cap.py"
            "::test_refund_suicide50procent_cap"
            "[fork_Berlin-blockchain_test_from_state_test-full_grant]",
            BERLIN_SELFDESTRUCT_WARM,
            {
                "opcode.selfdestruct.warm-beneficiary": 1,
                "opcode.selfdestruct.refund-credit": 1,
                "transaction.refund.capped": 1,
            },
            id="berlin-warm",
        ),
        # The beneficiary is absent from the pre-state and has not been accessed.
        # The refund of 24,000 stays below the cap of 26,801.
        pytest.param(
            "Berlin",
            "berlin",
            "tests/ported_static/stRefundTest/test_refund_tx_to_suicide.py"
            "::test_refund_tx_to_suicide[fork_Berlin-blockchain_test_from_state_test]",
            BERLIN_SELFDESTRUCT_COLD,
            {
                "opcode.selfdestruct.cold-beneficiary-surcharge": 1,
                "opcode.selfdestruct.new-account-execution-charge": 1,
                "opcode.selfdestruct.refund-credit": 1,
                "transaction.refund.below-cap": 1,
            },
            id="berlin-cold-new-account",
        ),
        # Sending 1 wei to the absent beneficiary pays for both the write and the new state.
        pytest.param(
            "Amsterdam",
            "glamsterdam",
            "tests/amsterdam/eip8037_state_creation_gas_cost_increase/"
            "test_state_gas_selfdestruct.py::test_selfdestruct_new_beneficiary_account_write_cost"
            "[fork_Amsterdam-blockchain_test_from_state_test]",
            AMSTERDAM_SELFDESTRUCT_NEW,
            {
                "opcode.selfdestruct.cold-beneficiary-surcharge": 1,
                "opcode.selfdestruct.new-account-execution-charge": 1,
                "opcode.selfdestruct.new-account-state-charge": 1,
                "transaction.calldata-floor.above-floor": 1,
                "transaction.refund.none": 1,
            },
            id="amsterdam-cold-new-account",
        ),
        # The beneficiary already has 1 wei and starts cold.
        pytest.param(
            "Amsterdam",
            "glamsterdam",
            "tests/amsterdam/eip8037_state_creation_gas_cost_increase/"
            "test_state_gas_selfdestruct.py::test_selfdestruct_existing_beneficiary_no_state_gas"
            "[fork_Amsterdam-blockchain_test_from_state_test]",
            AMSTERDAM_SELFDESTRUCT_EXISTING,
            {
                "opcode.selfdestruct.cold-beneficiary-surcharge": 1,
                "transaction.calldata-floor.above-floor": 1,
                "transaction.refund.none": 1,
            },
            id="amsterdam-cold-existing-account",
        ),
    ],
)
def test_pinned_selfdestruct_branches(
    archive: Path,
    observer: gas_coverage.Request,
    network: str,
    fork: str,
    name: str,
    path: str,
    expected: dict[str, int],
) -> None:
    case = Case("execution-spec-tests", "", network, "blockchain_test", name, path)
    counts = gas_coverage.replay_blockchain(archive, case, observer)[fork]
    assert counts.blocks == 1
    # The refund label is recorded only above the calldata floor, so the floor label is pinned too.
    prefixes = ("opcode.selfdestruct.", "transaction.calldata-floor.", "transaction.refund.")
    assert {
        rule: count for rule, count in counts.gas_rules.items() if rule.startswith(prefixes)
    } == expected


@pytest.mark.archive(catalogue.EXECUTION, TRANSITION)
@pytest.mark.parametrize(
    ("field", "error"),
    [("stateRoot", "wrongStateRoot"), ("receiptTrie", "wrongReceiptRoot")],
)
def test_corrupt_pinned_block_root_discards_events(
    archive: Path, observer: gas_coverage.Request, field: str, error: str
) -> None:
    case = transition_case(archive)
    accepted_counts = gas_coverage.replay_blockchain(archive, case, observer)
    fixture = json.loads((archive / case.path).read_text())[case.id]
    root = bytes.fromhex(fixture["blocks"][-1]["blockHeader"][field][2:])
    corrupted = bytes([root[0] ^ 1]) + root[1:]

    def corrupt_amsterdam(payload: Mapping[str, object]) -> Mapping[str, JsonValue]:
        if payload["fork"] == "glamsterdam":
            encoded = payload["block"]
            assert isinstance(encoded, str), payload
            block = as_list(rlp.decode(bytes.fromhex(encoded)))
            as_list(block[0])[runners.HEADER_FIELDS.index(field)] = corrupted
            payload = {**payload, "block": rlp.encode(block).hex()}
        return observer(payload)

    report = gas_coverage.replay_cases(archive, [case], corrupt_amsterdam)
    assert report.counts == {}
    message = f"block invalid: {error} (expected := 0x{corrupted.hex()}) (actual := 0x{root.hex()})"
    assert report.failures == [(case, message)]
    assert gas_coverage.replay_blockchain(archive, case, observer) == accepted_counts


def test_complete_inventory_at_each_execution_fork(observer: gas_coverage.Request) -> None:
    # The labels name the decisions in the Yellow Paper's fee schedule and the fork EIPs below.
    expected: set[str] = set(
        """
        opcode.fixed-price.0 opcode.fixed-price.1 opcode.fixed-price.2 opcode.fixed-price.3
        opcode.fixed-price.5 opcode.fixed-price.8 opcode.fixed-price.10 opcode.fixed-price.20
        opcode.memory.within-size opcode.memory.expand opcode.copy.zero-length opcode.copy.per-word
        opcode.keccak256.zero-length opcode.keccak256.per-word
        opcode.exp.zero-exponent opcode.exp.per-exponent-byte
        opcode.log.per-topic opcode.log.zero-data opcode.log.per-data-byte
        opcode.sload.fixed-price opcode.sstore.set-execution-charge
        opcode.sstore.reset-execution-charge opcode.sstore.clear-refund-credit
        opcode.call.value-charge opcode.call.new-account-execution-charge opcode.call.value-stipend
        opcode.call.requested-gas-grant opcode.call.grant-returned-without-child
        opcode.create.gas-grant opcode.create.grant-spent-on-collision
        opcode.create.skipped-before-grant opcode.selfdestruct.refund-credit
        transaction.base.fixed transaction.data.zero-byte transaction.data.nonzero-byte
        transaction.refund.none transaction.refund.below-cap transaction.refund.at-cap
        transaction.refund.capped
        create.code-deposit.empty create.code-deposit.per-byte
        create.code-deposit.frontier-out-of-gas frame.return.after-success
        frame.return.zero-after-success frame.return.after-exceptional-halt
        frame.refund.kept frame.refund.dropped frame.refund.zero
        halt.stack-underflow halt.stack-overflow halt.out-of-gas halt.invalid-opcode
        halt.invalid-jump-dest halt.address-collision halt.precompile halt.after-partial-charge
    """.split()
    )
    word_price = "base zero-length per-word"
    msm = "invalid-length max-discount " + " ".join(f"discount.{k}" for k in range(1, 129))
    precompiles: dict[str, dict[str, str]] = {
        "frontier": {
            "ECREC": "fixed-price",
            "SHA256": word_price,
            "RIPEMD160": word_price,
            "ID": word_price,
        },
        "byzantium": {
            "MODEXP": (
                "complexity.up-to-64 complexity.65-to-1024 complexity.over-1024 "
                "iterations.short iterations.long iterations.zero-head iterations.nonzero-head "
                "iterations.minimum zero-price positive-price"
            ),
            "BN254_ADD": "fixed-price.500",
            "BN254_MUL": "fixed-price.40000",
            "BN254_PAIRING": "base.100000 zero-pairs per-pair.80000",
        },
        "istanbul": {"BLAKE2F": "invalid-length zero-rounds per-round"},
        "dencun": {"KZG_POINT_EVALUATION": "invalid-length fixed-price"},
        "pectra": {
            "BLS12_G1ADD": "invalid-length fixed-price",
            "BLS12_G1MSM": msm,
            "BLS12_G2ADD": "invalid-length fixed-price",
            "BLS12_G2MSM": msm,
            "BLS12_PAIRING_CHECK": "invalid-length base per-pair",
            "BLS12_MAP_FP_TO_G1": "invalid-length fixed-price",
            "BLS12_MAP_FP2_TO_G2": "invalid-length fixed-price",
        },
        "fusaka": {"P256VERIFY": "fixed-price"},
    }
    phases = [
        ("frontier", "", ""),
        # EIP-2 adds the base for a transaction that creates a contract.
        (
            "homestead",
            "transaction.creation.base create.code-deposit.out-of-gas",
            "create.code-deposit.frontier-out-of-gas",
        ),
        ("daoFork", "", ""),
        # EIP-150 reprices BALANCE and EXTCODESIZE, caps grants and prices new accounts.
        (
            "tangerineWhistle",
            "opcode.fixed-price.400 opcode.fixed-price.700 opcode.call.capped-gas-grant "
            "opcode.selfdestruct.new-account-execution-charge",
            "",
        ),
        ("spuriousDragon", "create.code-deposit.over-size-limit", ""),
        (
            "byzantium",
            "frame.return.after-revert frame.return.zero-after-revert halt.revert "
            "halt.write-in-static-context halt.out-of-bounds-read",
            "",
        ),
        # EIP-1014 adds the init-code hash charge.
        ("constantinople", "opcode.create2.init-code-hash-per-word", ""),
        ("petersburg", "", ""),
        # EIP-1884 retires the 400-gas tier, and EIP-2200 adds net SSTORE metering.
        (
            "istanbul",
            "opcode.sstore.sentry-passed opcode.sstore.unchanged opcode.sstore.dirty-write "
            "opcode.sstore.clear-refund-debit opcode.sstore.restore-original-refund "
            "precompile.BN254_ADD.fixed-price.150 "
            "precompile.BN254_MUL.fixed-price.6000 "
            "precompile.BN254_PAIRING.base.45000 "
            "precompile.BN254_PAIRING.per-pair.34000",
            "opcode.fixed-price.400 precompile.BN254_ADD.fixed-price.500 "
            "precompile.BN254_MUL.fixed-price.40000 "
            "precompile.BN254_PAIRING.base.100000 "
            "precompile.BN254_PAIRING.per-pair.80000",
        ),
        ("muirGlacier", "", ""),
        # EIP-2929 prices warm and cold accesses, and EIP-2930 adds access lists.
        (
            "berlin",
            "opcode.account-read.warm opcode.account-read.cold opcode.sload.warm opcode.sload.cold "
            "opcode.sstore.warm opcode.sstore.cold opcode.call.warm-target opcode.call.cold-target "
            "opcode.selfdestruct.warm-beneficiary opcode.selfdestruct.cold-beneficiary-surcharge "
            "transaction.access-list.address transaction.access-list.storage-key "
            "precompile.MODEXP.complexity.word-square precompile.MODEXP.floor "
            "precompile.MODEXP.above-floor",
            "opcode.fixed-price.700 opcode.sload.fixed-price precompile.MODEXP.complexity.up-to-64 "
            "precompile.MODEXP.complexity.65-to-1024 precompile.MODEXP.complexity.over-1024 "
            "precompile.MODEXP.zero-price precompile.MODEXP.positive-price",
        ),
        # EIP-3529 removes the SELFDESTRUCT refund.
        (
            "london",
            "create.code-deposit.invalid-prefix halt.invalid-contract-prefix",
            "opcode.selfdestruct.refund-credit",
        ),
        ("arrowGlacier", "", ""),
        ("grayGlacier", "", ""),
        ("paris", "", ""),
        # EIP-3860 prices init code separately.
        ("shapella", "opcode.create.init-code-per-word transaction.creation.initcode", ""),
        # EIP-1153 prices TLOAD and TSTORE at 100.
        ("dencun", "opcode.fixed-price.100", ""),
        # EIP-7702 adds authorizations and delegation, and EIP-7623 adds the calldata floor.
        (
            "pectra",
            "opcode.call.warm-delegate opcode.call.cold-delegate transaction.authorizations "
            "transaction.calldata-floor.at-floor transaction.calldata-floor.above-floor",
            "",
        ),
        (
            "fusaka",
            "precompile.MODEXP.complexity.flat precompile.MODEXP.complexity.double-square "
            "precompile.MODEXP.oversize-base precompile.MODEXP.oversize-exponent "
            "precompile.MODEXP.oversize-modulus",
            "precompile.MODEXP.complexity.word-square",
        ),
        ("bpo1", "", ""),
        ("bpo2", "", ""),
        ("bpo3", "", ""),
        ("bpo4", "", ""),
        ("bpo5", "", ""),
        # EIP-2780, EIP-7981, EIP-8037 and EIP-8038 split base, access and state creation charges.
        (
            "glamsterdam",
            "opcode.external-code.read-charge opcode.sstore.clean-write-execution-charge "
            "opcode.sstore.new-slot-state-charge opcode.sstore.clear-new-slot-state-refill "
            "opcode.call.new-account-state-charge opcode.create.new-account-state-charge "
            "opcode.selfdestruct.new-account-state-charge transaction.base.creation "
            "transaction.base.self transaction.base.other-no-value transaction.base.other-value "
            "transaction.access-list.data create.code-deposit.hash-per-word "
            "create.code-deposit.state-per-byte create.code-deposit.hash-out-of-gas "
            "create.code-deposit.state-out-of-gas frame.return.reservoir halt.invalid-parameter",
            "opcode.sstore.set-execution-charge opcode.sstore.reset-execution-charge "
            "opcode.call.new-account-execution-charge transaction.base.fixed "
            "transaction.creation.base create.code-deposit.per-byte",
        ),
    ]
    index = -1
    for fork, added, removed in phases:
        for name, prices in precompiles.get(fork, {}).items():
            expected.add(f"precompile.{name}.out-of-gas")
            expected.update(f"precompile.{name}.{price}" for price in prices.split())
        expected.difference_update(removed.split())
        expected.update(added.split())
        observed = observer({"kind": "inventory", "fork": fork})
        rules, rank = as_list_json(observed["gasRules"]), as_int(observed["forkIndex"])
        assert len(rules) == len(expected), fork
        assert set(rules) == expected, fork
        assert rank > index, fork
        index = rank


def _observe_transaction(
    observer: gas_coverage.Request,
    fork: str,
    to: bytes,
    data: bytes = b"",
    *,
    gas: int = 6_000_000,
    value: int = 0,
    accounts: tuple[tuple[bytes, int, bytes], ...] = (),
) -> gas_coverage.StateReply:
    """Observe a legacy transaction on a state with `accounts`, in the default environment."""
    tx = _legacy(gas, to, value, data)
    return _observe_signed(observer, fork, tx, _state(*accounts))


def _observe_signed(
    observer: gas_coverage.Request, fork: str, tx: bytes, state: bytes
) -> gas_coverage.StateReply:
    """Observe a signed transaction on `state`, in the default environment."""
    return gas_coverage.parse_state_reply(
        observer(
            {
                "kind": "state",
                "fork": fork,
                "chainId": 1,
                "tx": tx.hex(),
                "state": state.hex(),
                "env": ENV.hex(),
            }
        )
    )


@pytest.mark.parametrize(
    ("fork", "address", "data", "prices"),
    [
        ("frontier", 1, b"", "ECREC.fixed-price"),
        ("frontier", 2, b"", "SHA256.base SHA256.zero-length"),
        ("frontier", 3, bytes(33), "RIPEMD160.base RIPEMD160.per-word"),
        ("frontier", 4, b"x", "ID.base ID.per-word"),
        ("byzantium", 6, b"", "BN254_ADD.fixed-price.500"),
        ("istanbul", 6, b"", "BN254_ADD.fixed-price.150"),
        ("istanbul", 8, b"", "BN254_PAIRING.base.45000 BN254_PAIRING.zero-pairs"),
        ("istanbul", 9, bytes(213), "BLAKE2F.zero-rounds"),
        ("istanbul", 9, bytes(3) + b"\x01" + bytes(209), "BLAKE2F.per-round"),
        ("pectra", 12, bytes(160), "BLS12_G1MSM.discount.1"),
        pytest.param("pectra", 12, bytes(160 * 128), "BLS12_G1MSM.discount.128", id="g1-128"),
        pytest.param("pectra", 14, bytes(288 * 129), "BLS12_G2MSM.max-discount", id="g2-129"),
        ("fusaka", 256, b"", "P256VERIFY.fixed-price"),
    ],
)
def test_precompile_transaction(
    observer: gas_coverage.Request, fork: str, address: int, data: bytes, prices: str
) -> None:
    result = _observe_transaction(observer, fork, address.to_bytes(20, "big"), data)
    assert result.succeeded
    assert {k: v for k, v in result.gas_rules.items() if k.startswith("precompile.")} == {
        f"precompile.{price}": 1 for price in prices.split()
    }
    assert not any(rule.startswith(("frame.", "halt.")) for rule in result.gas_rules)


@pytest.mark.parametrize(
    ("fork", "base", "exponent", "complexity", "iterations", "price"),
    [
        ("byzantium", 64, b"", "up-to-64", "short zero-head minimum", "positive-price"),
        ("byzantium", 65, b"\x01", "65-to-1024", "short nonzero-head minimum", "positive-price"),
        ("byzantium", 1025, b"\x04", "over-1024", "short nonzero-head", "positive-price"),
        ("berlin", 32, b"\x02", "word-square", "short nonzero-head", "floor"),
        ("fusaka", 32, b"", "flat", "short zero-head minimum", "floor"),
        ("fusaka", 64, bytes(33), "double-square", "long zero-head", "above-floor"),
    ],
)
def test_modexp_prices(
    observer: gas_coverage.Request,
    fork: str,
    base: int,
    exponent: bytes,
    complexity: str,
    iterations: str,
    price: str,
) -> None:
    lengths = base.to_bytes(32, "big") + len(exponent).to_bytes(32, "big") + bytes(32)
    data = lengths + bytes(base) + exponent
    result = _observe_transaction(observer, fork, (5).to_bytes(20, "big"), data)
    assert result.succeeded
    labels = [f"complexity.{complexity}", price, *(f"iterations.{i}" for i in iterations.split())]
    assert {k: v for k, v in result.gas_rules.items() if k.startswith("precompile.")} == {
        f"precompile.MODEXP.{label}": 1 for label in labels
    }


@pytest.mark.parametrize(
    ("address", "data", "gas", "failure"),
    [
        (4, b"", 21_014, "ID.out-of-gas"),
        (5, (1025).to_bytes(32, "big"), 22_000, "MODEXP.oversize-base"),
        (10, b"", 21_000, "KZG_POINT_EVALUATION.invalid-length"),
        (10, bytes(192), 25_000, "KZG_POINT_EVALUATION.out-of-gas"),
        (12, b"", 21_000, "BLS12_G1MSM.invalid-length"),
    ],
)
def test_failed_precompile(
    observer: gas_coverage.Request, address: int, data: bytes, gas: int, failure: str
) -> None:
    result = _observe_transaction(observer, "fusaka", address.to_bytes(20, "big"), data, gas=gas)
    assert not result.succeeded
    assert {
        k: v for k, v in result.gas_rules.items() if k.startswith(("precompile.", "halt."))
    } == {
        f"precompile.{failure}": 1,
        "halt.precompile": 1,
    }


def test_blake2f_invalid_flag_with_enough_gas(observer: gas_coverage.Request) -> None:
    data = (1).to_bytes(4, "big") + bytes(208) + b"\x02"
    result = _observe_transaction(observer, "istanbul", (9).to_bytes(20, "big"), data, gas=22_000)
    assert not result.succeeded
    assert {
        k: v for k, v in result.gas_rules.items() if k.startswith(("precompile.", "halt."))
    } == {"halt.precompile": 1}


def test_child_precompile_calls(observer: gas_coverage.Request) -> None:
    call = "60006000600060006000600460"
    code = bytes.fromhex(call + "0ff1" + call + "10f1" + call + "0ef100")
    result = _observe_transaction(observer, "berlin", OTHER, accounts=((OTHER, 0, code),))
    assert result.succeeded
    assert result.gas_rules["precompile.ID.zero-length"] == 2
    assert result.gas_rules["precompile.ID.base"] == 2
    assert result.gas_rules["precompile.ID.out-of-gas"] == 1
    assert result.gas_rules["frame.return.zero-after-success"] == 1
    assert result.gas_rules["frame.return.after-success"] == 1
    assert result.gas_rules["frame.return.after-exceptional-halt"] == 1
    assert result.gas_rules["frame.refund.zero"] == 3
    assert result.gas_rules["halt.precompile"] == 1


@pytest.mark.parametrize(
    ("gas", "expected"),
    [
        (204_599, {"halt.out-of-gas": 1}),
        (204_614, {"halt.precompile": 1, "precompile.ID.out-of-gas": 1}),
        (204_615, {"precompile.ID.base": 1, "precompile.ID.zero-length": 1}),
    ],
)
def test_precompile_after_new_account_charge(
    observer: gas_coverage.Request, gas: int, expected: dict[str, int]
) -> None:
    result = _observe_transaction(
        observer, "glamsterdam", (4).to_bytes(20, "big"), gas=gas, value=1
    )
    assert {
        k: v for k, v in result.gas_rules.items() if k.startswith(("precompile.", "halt."))
    } == expected


def test_delegation_disables_precompile(observer: gas_coverage.Request) -> None:
    target = (4).to_bytes(20, "big")
    delegation = b"\xef\x01\x00" + (1).to_bytes(20, "big")
    result = _observe_transaction(observer, "pectra", target, accounts=((target, 0, delegation),))
    assert result.succeeded
    assert not any(rule.startswith("precompile.") for rule in result.gas_rules)


def test_authorization_halts_after_new_account_charge(observer: gas_coverage.Request) -> None:
    tx = _set_code_to_other(210_000)
    result = _observe_signed(observer, "glamsterdam", tx, _state())
    assert not result.succeeded
    assert result.gas_rules["halt.out-of-gas"] == 1
    assert result.gas_rules["halt.after-partial-charge"] == 1


def test_creation_collision_skips_deposit(observer: gas_coverage.Request) -> None:
    target = keccak256(rlp.encode([SENDER, b""]))[12:]
    result = _observe_transaction(observer, "berlin", b"", accounts=((target, 0, b"\x00"),))
    assert not result.succeeded
    assert result.gas_rules["halt.address-collision"] == 1
    assert not any(rule.startswith(("create.", "frame.")) for rule in result.gas_rules)


@pytest.mark.parametrize(
    ("fork", "init", "gas", "succeeded", "deposits", "halts"),
    [
        ("frontier", "", 30_000, True, "empty", ""),
        ("frontier", "60016000f3", 21_484, True, "frontier-out-of-gas", ""),
        ("homestead", "60016000f3", 53_484, False, "out-of-gas", "out-of-gas"),
        ("homestead", "60016000f3", 53_485, True, "per-byte", ""),
        ("byzantium", "60016000fd", 60_000, False, "", "revert"),
        ("berlin", "60ef60005360016000f3", 60_000, True, "per-byte", ""),
        (
            "london",
            "60ef60005360016000f3",
            60_000,
            False,
            "invalid-prefix",
            "invalid-contract-prefix",
        ),
        (
            "london",
            "6160016000f3",
            6_000_000,
            False,
            "per-byte over-size-limit",
            "out-of-gas after-partial-charge",
        ),
        ("london", "6160016000f3", 100_000, False, "out-of-gas", "out-of-gas"),
        ("london", "6160006000f3", 6_000_000, True, "per-byte", ""),
        ("glamsterdam", "620100016000f3", 300_000, False, "over-size-limit", "out-of-gas"),
        (
            "glamsterdam",
            "60016000f3",
            207_684,
            False,
            "out-of-gas hash-out-of-gas",
            "out-of-gas",
        ),
        (
            "glamsterdam",
            "60016000f3",
            207_685,
            False,
            "out-of-gas hash-per-word state-out-of-gas",
            "out-of-gas after-partial-charge",
        ),
        ("glamsterdam", "60016000f3", 300_000, True, "hash-per-word state-per-byte", ""),
    ],
)
def test_transaction_deposit(
    observer: gas_coverage.Request,
    fork: str,
    init: str,
    gas: int,
    succeeded: bool,
    deposits: str,
    halts: str,
) -> None:
    result = _observe_transaction(observer, fork, b"", bytes.fromhex(init), gas=gas)
    assert result.succeeded is succeeded
    assert {
        k: v for k, v in result.gas_rules.items() if k.startswith(("create.", "halt.", "frame."))
    } == {
        **{f"create.code-deposit.{label}": 1 for label in deposits.split()},
        **{f"halt.{label}": 1 for label in halts.split()},
    }


def test_create2_revert_then_success(observer: gas_coverage.Request) -> None:
    result = _observe_transaction(observer, "berlin", OTHER, accounts=((OTHER, 1, CREATOR),))
    assert result.succeeded
    assert result.gas_rules["create.code-deposit.empty"] == 1
    assert result.gas_rules["frame.return.after-revert"] == 1
    assert result.gas_rules["frame.return.after-success"] == 1
    assert result.gas_rules["halt.revert"] == 1
    assert result.gas_rules["halt.after-partial-charge"] == 0


@pytest.mark.parametrize(("gas", "reservoir"), [(TX_GAS_CAP, 0), (TX_GAS_CAP + 1, 1)])
def test_child_returns_only_reservoir_on_revert(
    observer: gas_coverage.Request, gas: int, reservoir: int
) -> None:
    caller = bytes.fromhex("6000600060006000600060206006f100")
    child = bytes.fromhex("60006000fd")
    accounts = ((OTHER, 0, caller), ((32).to_bytes(20, "big"), 0, child))
    result = _observe_transaction(observer, "glamsterdam", OTHER, gas=gas, accounts=accounts)
    assert result.succeeded
    assert result.gas_rules["frame.return.zero-after-revert"] == 1
    assert result.gas_rules["frame.return.reservoir"] == reservoir
    assert result.gas_rules["halt.revert"] == 1


@pytest.mark.parametrize(
    ("end", "outcome", "refund"),
    [
        ("00", "success", "kept"),
        ("60006000fd", "revert", "dropped"),
        ("fe", "exceptional-halt", "dropped"),
    ],
)
def test_child_refund(observer: gas_coverage.Request, end: str, outcome: str, refund: str) -> None:
    caller = bytes.fromhex("60006000600060006000602061fffff100")
    child = bytes.fromhex("60016000556000600055" + end)
    accounts = ((OTHER, 0, caller), ((32).to_bytes(20, "big"), 0, child))
    result = _observe_transaction(observer, "berlin", OTHER, accounts=accounts)
    assert result.succeeded
    assert result.gas_rules["opcode.sstore.restore-original-refund"] == 1
    assert {k: v for k, v in result.gas_rules.items() if k.startswith("frame.")} == {
        f"frame.return.after-{outcome}": 1,
        f"frame.refund.{refund}": 1,
    }


@pytest.mark.parametrize(
    ("fork", "partial"),
    [("berlin", 1), ("glamsterdam", 0)],
)
def test_static_sstore_charge_order(
    observer: gas_coverage.Request, fork: str, partial: int
) -> None:
    caller = bytes.fromhex("6000600060006000602061fffffa00")
    child = bytes.fromhex("6001600055")
    accounts = ((OTHER, 0, caller), ((32).to_bytes(20, "big"), 0, child))
    result = _observe_transaction(observer, fork, OTHER, accounts=accounts)
    assert result.succeeded
    assert result.gas_rules["frame.return.after-exceptional-halt"] == 1
    assert result.gas_rules["halt.write-in-static-context"] == 1
    assert result.gas_rules["halt.after-partial-charge"] == partial
    assert not any(rule.startswith("opcode.sstore.") for rule in result.gas_rules)


@pytest.mark.parametrize(
    ("fork", "code", "gas", "halt", "partial"),
    [
        ("frontier", "50", 22_000, "stack-underflow", 0),
        ("frontier", "80", 22_000, "stack-underflow", 1),
        ("frontier", "80", 21_002, "out-of-gas", 0),
        pytest.param("frontier", "6000" * 1025, 30_000, "stack-overflow", 1, id="stack-overflow"),
        ("frontier", "fe", 22_000, "invalid-opcode", 0),
        ("frontier", "600056", 22_000, "invalid-jump-dest", 1),
        ("byzantium", "6001600060003e", 21_017, "out-of-gas", 0),
        ("byzantium", "6001600060003e", 21_018, "out-of-bounds-read", 1),
        ("glamsterdam", "e65b", 22_000, "invalid-parameter", 1),
        ("glamsterdam", "6001600055", 50_000, "out-of-gas", 1),
    ],
)
def test_halt_after_charge(
    observer: gas_coverage.Request, fork: str, code: str, gas: int, halt: str, partial: int
) -> None:
    accounts = ((OTHER, 0, bytes.fromhex(code)),)
    result = _observe_transaction(observer, fork, OTHER, gas=gas, accounts=accounts)
    assert not result.succeeded
    assert result.gas_rules[f"halt.{halt}"] == 1
    assert result.gas_rules["halt.after-partial-charge"] == partial
    assert result.gas_rules["opcode.memory.expand"] == 0


@pytest.mark.archive(catalogue.EXECUTION, BERLIN_CALL)
def test_berlin_skipped_call_returns_capped_grant(
    archive: Path, observer: gas_coverage.Request
) -> None:
    # The caller requests GAS for a one-wei transfer its balance cannot fund.
    (name,) = as_object(load(archive / BERLIN_CALL))
    case = Case("execution-spec-tests", "", "Berlin", "state_test", name, BERLIN_CALL)
    rules = gas_coverage.replay_state(archive, case, observer)["berlin"].gas_rules
    assert not any(rule.startswith("frame.") for rule in rules)
    assert {
        rule: count
        for rule, count in rules.items()
        if rule.startswith(("opcode.call.", "opcode.memory."))
    } == {
        "opcode.call.cold-target": 1,
        "opcode.call.value-charge": 1,
        "opcode.call.value-stipend": 1,
        "opcode.call.capped-gas-grant": 1,
        "opcode.call.grant-returned-without-child": 1,
        "opcode.memory.within-size": 1,
    }


@pytest.mark.archive(catalogue.EXECUTION, BERLIN_CALL_NEW_ACCOUNT)
def test_berlin_call_pays_new_account_execution_gas(
    archive: Path, observer: gas_coverage.Request
) -> None:
    # Both value CALLs target the initially absent and warm ECRECOVER account.
    # The first child gets only the stipend and runs out of gas, so the value transfer rolls back.
    name = (
        "tests/spurious_dragon/eip161_state_trie_clearing/test_touched_account_emptiness.py"
        "::test_call_new_account_charge_after_precompile_touch"
        "[fork_Berlin-state_test-touch_none-ecrecover]"
    )
    case = Case("execution-spec-tests", "", "Berlin", "state_test", name, BERLIN_CALL_NEW_ACCOUNT)
    rules = gas_coverage.replay_state(archive, case, observer)["berlin"].gas_rules
    assert {rule: count for rule, count in rules.items() if rule.startswith("opcode.call.")} == {
        "opcode.call.warm-target": 2,
        "opcode.call.value-charge": 2,
        "opcode.call.value-stipend": 2,
        "opcode.call.new-account-execution-charge": 2,
        "opcode.call.requested-gas-grant": 2,
    }


@pytest.mark.archive(catalogue.EXECUTION, AMSTERDAM_CALL)
def test_amsterdam_skipped_call_returns_reservoir(
    archive: Path, observer: gas_coverage.Request
) -> None:
    # The unfunded transfer requests zero gas.
    # The next call requests 12106 and writes a slot.
    (name,) = as_object(load(archive / AMSTERDAM_CALL))
    case = Case("execution-spec-tests", "", "Amsterdam", "state_test", name, AMSTERDAM_CALL)
    rules = gas_coverage.replay_state(archive, case, observer)["glamsterdam"].gas_rules
    assert {
        rule: count
        for rule, count in rules.items()
        if rule.startswith(("opcode.call.", "opcode.memory."))
    } == {
        "opcode.call.cold-target": 2,
        "opcode.call.value-charge": 1,
        "opcode.call.value-stipend": 1,
        "opcode.call.requested-gas-grant": 2,
        "opcode.call.grant-returned-without-child": 1,
        "opcode.memory.within-size": 2,
    }


@pytest.mark.archive(catalogue.EXECUTION, PRAGUE_DEPTH_CALL)
def test_call_at_depth_limit_returns_grant(archive: Path, observer: gas_coverage.Request) -> None:
    # The account holds 1034 wei and calls itself with values from 1 through 1025 wei.
    # The call at depth 1024 returns its grant.
    (name,) = as_object(load(archive / PRAGUE_DEPTH_CALL))
    case = Case("execution-spec-tests", "", "Prague", "state_test", name, PRAGUE_DEPTH_CALL)
    rules = gas_coverage.replay_state(archive, case, observer)["pectra"].gas_rules
    assert {rule: count for rule, count in rules.items() if rule.startswith("opcode.call.")} == {
        "opcode.call.warm-target": 1025,
        "opcode.call.value-charge": 1025,
        "opcode.call.value-stipend": 1025,
        "opcode.call.capped-gas-grant": 1025,
        "opcode.call.grant-returned-without-child": 1,
    }


@pytest.mark.archive(catalogue.EXECUTION, PRAGUE_DELEGATED_CALLS, AMSTERDAM_DELEGATED_CALLS)
@pytest.mark.parametrize("opcode", ["CALL", "CALLCODE", "DELEGATECALL", "STATICCALL"])
def test_calls_report_delegate_access(
    archive: Path, observer: gas_coverage.Request, opcode: str
) -> None:
    for network, fork, path in (
        ("Prague", "pectra", PRAGUE_DELEGATED_CALLS),
        ("Amsterdam", "glamsterdam", AMSTERDAM_DELEGATED_CALLS),
    ):
        prefix = (
            "tests/prague/eip7702_set_code_tx/test_set_code_txs.py"
            "::test_set_code_address_and_authority_warm_state_call_types"
            f"[fork_{network}-call_opcode_{opcode}-state_test-"
        )
        # Authorization warms the authority.
        # The first call or delegate access warms the delegate.
        for order, access in (
            (
                "call_authority_first_then_set_code_address",
                {"opcode.call.warm-target": 2, "opcode.call.cold-delegate": 1},
            ),
            (
                "call_set_code_address_first_then_authority",
                {
                    "opcode.call.cold-target": 1,
                    "opcode.call.warm-target": 1,
                    "opcode.call.warm-delegate": 1,
                },
            ),
        ):
            name = f"{prefix}{order}]"
            case = Case("execution-spec-tests", "", network, "state_test", name, path)
            rules = gas_coverage.replay_state(archive, case, observer)[fork].gas_rules
            assert {
                rule: count for rule, count in rules.items() if rule.startswith("opcode.call.")
            } == {**access, "opcode.call.capped-gas-grant": 2}, name


@pytest.mark.archive(catalogue.EXECUTION, PRAGUE_SELF_DELEGATED_CALL)
def test_call_warms_target_before_self_delegation(
    archive: Path, observer: gas_coverage.Request
) -> None:
    # The target already delegates to itself and is cold when the CALL starts.
    name = (
        "tests/prague/eip7702_set_code_tx/test_gas.py"
        "::test_self_set_code_cost[fork_Prague-state_test-pre_authorized_True]"
    )
    case = Case(
        "execution-spec-tests", "", "Prague", "state_test", name, PRAGUE_SELF_DELEGATED_CALL
    )
    rules = gas_coverage.replay_state(archive, case, observer)["pectra"].gas_rules
    assert {rule: count for rule, count in rules.items() if rule.startswith("opcode.call.")} == {
        "opcode.call.cold-target": 1,
        "opcode.call.warm-delegate": 1,
        "opcode.call.requested-gas-grant": 1,
    }


@pytest.mark.archive(catalogue.EXECUTION, AMSTERDAM_CALL_BOUNDARY)
@pytest.mark.parametrize(("coinbase", "access"), [(False, "cold"), (True, "warm")])
@pytest.mark.parametrize("budget", ["exact_fit", "one_short"])
def test_call_new_account_charge_boundary(
    archive: Path, observer: gas_coverage.Request, coinbase: bool, access: str, budget: str
) -> None:
    name = (
        "tests/amsterdam/eip8037_state_creation_gas_cost_increase/test_state_gas_call.py"
        f"::test_call_new_account_state_gas_boundary[fork_Amsterdam-state_test-"
        f"recipient_is_coinbase_{coinbase}-{budget}]"
    )
    case = Case(
        "execution-spec-tests", "", "Amsterdam", "state_test", name, AMSTERDAM_CALL_BOUNDARY
    )
    counts = gas_coverage.replay_state(archive, case, observer)["glamsterdam"]
    assert counts.state_transactions == 1
    rules = {
        rule: count
        for rule, count in counts.gas_rules.items()
        if rule.startswith(("opcode.call.", "opcode.memory."))
    }
    if budget == "exact_fit":
        # The CALL grants the stipend to an empty child and transfers one wei.
        assert rules == {
            f"opcode.call.{access}-target": 1,
            "opcode.call.value-charge": 1,
            "opcode.call.new-account-state-charge": 1,
            "opcode.call.value-stipend": 1,
            "opcode.call.requested-gas-grant": 1,
            "opcode.memory.within-size": 1,
        }
    else:
        # The caller is one gas short of completing the charge and halts at the CALL.
        args, _ = runners.state_test_input(archive, case)
        call = as_object(parse(transactions.trace_eip3155(*args)[-2]))
        assert (as_int(call, "depth"), as_int(call, "pc"), as_int(call, "op")) == (1, 33, 0xF1)
        assert as_str(call, "error") == "out of gas"
        assert rules == {}


@pytest.mark.archive(catalogue.EXECUTION, AMSTERDAM_JUMPDEST, DENCUN_TLOAD)
def test_fixed_prices_are_counted_separately(archive: Path, observer: gas_coverage.Request) -> None:
    # JUMPDEST costs 1, and TLOAD and TSTORE cost 100 under EIP-1153.
    for network, fork, path, transient_accesses in (
        ("Amsterdam", "glamsterdam", AMSTERDAM_JUMPDEST, 0),
        ("Cancun", "dencun", DENCUN_TLOAD, 3),
    ):
        (name,) = json.loads((archive / path).read_text())
        case = Case("execution-spec-tests", "", network, "state_test", name, path)
        rules = gas_coverage.replay_state(archive, case, observer)[fork].gas_rules
        assert rules["opcode.fixed-price.1"] == 1
        assert rules["opcode.fixed-price.100"] == transient_accesses
        assert rules["opcode.fixed-price.20"] == 0


@pytest.mark.archive(catalogue.EXECUTION, *(case[0] for case in EXTCODECOPY_CASES))
@pytest.mark.parametrize(("path", "network", "fork", "base_price"), EXTCODECOPY_CASES)
def test_pinned_extcodecopy_fixed_charge(
    archive: Path,
    observer: gas_coverage.Request,
    path: str,
    network: str,
    fork: str,
    base_price: int,
) -> None:
    name = (
        "tests/frontier/opcodes/test_extcodecopy.py::"
        f"test_extcodecopy_bounds[fork_{network}-state_test]"
    )
    case = Case("execution-spec-tests", "", network, "state_test", name, path)
    counts = gas_coverage.replay_state(archive, case, observer)[fork]
    # Three copies pay the base charge of the fork and a per-word charge.
    assert counts.gas_rules["opcode.copy.per-word"] == 3
    assert counts.gas_rules[f"opcode.fixed-price.{base_price}"] == 3


@pytest.mark.archive(catalogue.EXECUTION, TRANSITION)
def test_corrupt_pinned_receipt_discards_events(
    archive: Path, observer: gas_coverage.Request, monkeypatch: pytest.MonkeyPatch
) -> None:
    case = transition_case(archive)
    fixtures = json.loads((archive / case.path).read_text())
    fixtures[case.id]["blocks"][-1]["receipts"][0]["rlp"] = "0x00"
    monkeypatch.setattr(runners, "_fixtures", lambda _path: fixtures)
    report = gas_coverage.replay_cases(archive, [case], observer)
    assert report.counts == {}
    assert report.failures == [(case, "block receipt 0 bytes differ")]
