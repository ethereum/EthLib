"""The `ethlib-statetest` command on state tests of the release archive of execution-specs."""

import json
from pathlib import Path
from typing import Any

import pytest

from ethlib.execution.tools.statetest import main
from ethlib.serialization import rlp

ARCHIVE = "execution-specs/tests@v21.0.3/fixtures"
STATE = "fixtures/state_tests"
FIXTURE = f"{STATE}/for_amsterdam/cancun/eip1153_tstore/basic_tload/basic_tload_works.json"
REFUSED = (
    f"{STATE}/for_prague/cancun/eip4844_blobs/blob_txs/invalid_tx_max_fee_per_blob_gas_state.json"
)
TYPED = f"{STATE}/for_prague/berlin/eip2930_access_list/acl/account_storage_warm_cold_state.json"
SET_CODE = f"{STATE}/for_prague/prague/eip7702_set_code_tx/set_code_txs"
EMPTY_AUTHORIZATIONS = f"{SET_CODE}/empty_authorization_list.json"
SET_CODE_CREATE = f"{SET_CODE}/contract_create.json"
# The post state root that the fixture gives for its one entry.
ROOT = "0xb5785c9c56ef8005a6d4826d4e2ade7370b3ddd51276adc6eb814ba864e4dccf"

pytestmark = pytest.mark.archive(
    ARCHIVE, FIXTURE, REFUSED, TYPED, EMPTY_AUTHORIZATIONS, SET_CODE_CREATE
)


def all_entries(test: dict[str, Any]) -> list[dict[str, Any]]:
    """Every post entry of a test."""
    return [e for entries in test["post"].values() for e in entries]


@pytest.mark.parametrize("path", [EMPTY_AUTHORIZATIONS, SET_CODE_CREATE])
@pytest.mark.parametrize("form", ["bytes", "indexed"])
def test_set_code_refusals(archive, tmp_path, capsys, path, form) -> None:
    name, test = load(archive, path)
    assert all("expectException" in e for e in all_entries(test))
    if form == "indexed":
        for e in all_entries(test):
            del e["txbytes"]
    code, results, _ = run(tmp_path, name, test, capsys)
    assert code == 0, results
    assert len(results) == len(all_entries(test))
    assert all(r["pass"] for r in results)


@pytest.mark.parametrize(
    ("network", "exception", "passes"),
    [
        # Cancun has no type 4, so its activation fails before any field is read.
        ("Cancun", "TYPE_4_TX_PRE_FORK", True),
        ("Cancun", "TYPE_4_TX_CONTRACT_CREATION", False),
        ("Prague", "TYPE_4_TX_PRE_FORK", False),
        ("Prague", "TYPE_4_TX_CONTRACT_CREATION", True),
    ],
)
@pytest.mark.parametrize("form", ["bytes", "indexed"])
def test_set_code_creation_by_fork(
    archive, tmp_path, capsys, network, exception, passes, form
) -> None:
    name, test = load(archive, SET_CODE_CREATE)
    entries = test["post"].pop("Prague")
    for e in entries:
        e["expectException"] = f"TransactionException.{exception}"
        if form == "indexed":
            del e["txbytes"]
    test["post"][network] = entries
    code, results, _ = run(tmp_path, name, test, capsys)
    assert code == (0 if passes else 1)
    assert len(results) == len(entries)
    assert all(r["pass"] == passes for r in results)


@pytest.mark.parametrize(
    ("change", "error"),
    [("indexes", "indexes: missing"), ("type", "type: not the type 4 of the fields")],
)
def test_invalid_indexed_form_is_no_refusal(archive, tmp_path, capsys, change, error) -> None:
    name, test = load(archive, SET_CODE_CREATE)
    if change == "type":
        test["transaction"]["type"] = "0x03"
    for e in all_entries(test):
        del e["txbytes"]
        if change == "indexes":
            del e["indexes"]
    # The entries expect the creation refusal, which an unreadable input must not pass.
    code, results, _ = run(tmp_path, name, test, capsys)
    assert code == 1
    assert len(results) == len(all_entries(test))
    assert all(r["error"] == error for r in results)


def test_null_metadata_changes_nothing(archive, tmp_path, capsys) -> None:
    name, test = load(archive, FIXTURE)
    code, results, _ = run(tmp_path, name, test, capsys)
    # Metadata is no input, so a null in it leaves the result as it was.
    test.setdefault("_info", {})["metadata"] = {"optionalLabel": None}
    assert run(tmp_path, name, test, capsys)[:2] == (code, results)
    assert code == 0


@pytest.mark.parametrize(
    ("change", "error"),
    [
        # A required field given as null reads as absent, so it is missing.
        ("null", "currentNumber: missing"),
        ("config", "config: not a JSON object"),
    ],
)
def test_unreadable_test_is_reported(archive, tmp_path, capsys, change, error) -> None:
    name, test = load(archive, FIXTURE)
    if change == "null":
        test["env"]["currentNumber"] = None
    else:
        test["config"] = "text"
    path = tmp_path / "test.json"
    path.write_text(json.dumps({name: test}))
    # The file runs no entry, and the command names the reason, with no traceback.
    assert main([str(path)]) == 1
    out, err = capsys.readouterr()
    assert out == ""
    assert err == f"{path}: {error}\n"


def test_omitted_blob_schedule_passes(archive, tmp_path, capsys) -> None:
    name, test = load(archive, REFUSED)
    del test["config"]["blobSchedule"]
    code, _, _ = run(tmp_path, name, test, capsys)
    assert code == 0


def test_blob_transaction_without_target(archive, tmp_path, capsys) -> None:
    name, test = load(archive, REFUSED)
    # In the indexed form, a blob transaction with an empty `to` creates a contract.
    test["transaction"]["to"] = ""
    del entry(test)["txbytes"]
    entry(test)["expectException"] = "TransactionException.TYPE_3_TX_CONTRACT_CREATION"
    code, _, _ = run(tmp_path, name, test, capsys)
    assert code == 0
    entry(test)["expectException"] = "TransactionException.TYPE_4_TX_CONTRACT_CREATION"
    code, results, _ = run(tmp_path, name, test, capsys)
    assert code == 1
    assert results[0]["error"].endswith("got decoding: field 5: wrongLength 20 0")


def load(archive: Path, path: str) -> tuple[str, dict[str, Any]]:
    """The name and the test of the first test of a fixture file."""
    name, test = next(iter(json.loads((archive / path).read_text()).items()))
    return name, test


def run(tmp_path: Path, name: str, test: dict[str, Any], capsys, *extra: str):
    """Run the command on one test; give its exit code, its results and its trace lines."""
    path = tmp_path / "test.json"
    path.write_text(json.dumps({name: test}))
    code = main([*extra, str(path)])
    out, err = capsys.readouterr()
    return code, json.loads(out), err.splitlines()


def entry(test: dict[str, Any]) -> dict[str, Any]:
    """The one post entry of a test."""
    ((entries),) = test["post"].values()
    (only,) = entries
    return only


def test_reaches_the_root(archive, tmp_path, capsys) -> None:
    code, results, lines = run(tmp_path, *load(archive, FIXTURE), capsys, "--trace")
    assert code == 0
    assert results == [results[0] | {"pass": True, "stateRoot": ROOT, "fork": "Amsterdam"}]
    # The trace ends with the EIP-3155 summary, which gives the same root.
    assert json.loads(lines[-1])["stateRoot"] == ROOT


def test_unreadable_file_fails_and_the_next_runs(archive, tmp_path, capsys) -> None:
    name, test = load(archive, FIXTURE)
    path = tmp_path / "test.json"
    path.write_text(json.dumps({name: test}))
    missing = tmp_path / "missing.json"
    not_utf8 = tmp_path / "not_utf8.json"
    not_utf8.write_bytes(b"\xff")
    code = main([str(missing), str(not_utf8), str(path)])
    out, err = capsys.readouterr()
    assert code == 1
    assert [line.split(":")[0] for line in err.splitlines()] == [str(missing), str(not_utf8)]
    assert [r["stateRoot"] for r in json.loads(out)] == [ROOT]


def test_indexed_transaction_reaches_the_root(archive, tmp_path, capsys) -> None:
    name, test = load(archive, FIXTURE)
    # Without its bytes, the transaction comes from `transaction` and `indexes`, signed by its key.
    del entry(test)["txbytes"]
    code, results, _ = run(tmp_path, name, test, capsys)
    assert code == 0
    assert results[0]["stateRoot"] == ROOT


def test_indexed_typed_transaction_reaches_the_root(archive, tmp_path, capsys) -> None:
    name, test = load(archive, TYPED)
    root = entry(test)["hash"]
    # A transaction of type 1, signed from its parity 0, gives the root of its bytes.
    assert entry(test)["txbytes"].startswith("0x01")
    del entry(test)["txbytes"]
    code, results, _ = run(tmp_path, name, test, capsys)
    assert code == 0
    assert results[0]["stateRoot"] == root


def test_indexed_transaction_of_another_chain(archive, tmp_path, capsys) -> None:
    name, test = load(archive, REFUSED)
    # The transaction keeps its own chain, not that of the test, so the block refuses it.
    test["transaction"]["chainId"] = "0x02"
    del entry(test)["txbytes"]
    code, results, _ = run(tmp_path, name, test, capsys)
    assert code == 1
    assert "wrongChainId" in results[0]["error"]
    entry(test)["expectException"] = "TransactionException.INVALID_CHAINID"
    code, _, _ = run(tmp_path, name, test, capsys)
    assert code == 0


def with_txbytes(test: dict[str, Any], change) -> str:
    """The bytes of a typed transaction of the test, with `change` applied to its fields."""
    raw = bytes.fromhex(entry(test)["txbytes"][2:])
    fields = rlp.decode(raw[1:])
    assert isinstance(fields, list)
    change(fields)
    return "0x" + raw[:1].hex() + rlp.encode(fields).hex()


@pytest.mark.parametrize(
    ("txbytes", "exception", "passes"),
    [
        ("create", "TYPE_3_TX_CONTRACT_CREATION", True),
        ("create", "TYPE_4_TX_CONTRACT_CREATION", False),
        # A target of 19 bytes is malformed, but creates no contract.
        ("short", "TYPE_3_TX_CONTRACT_CREATION", False),
        # An empty legacy list has the wrong field count; it creates no contract.
        ("0xc0", "TYPE_3_TX_CONTRACT_CREATION", False),
        ("0xc0", "TYPE_4_TX_CONTRACT_CREATION", False),
        ("unsigned", "INVALID_SIGNATURE_VRS", True),
    ],
)
def test_decoding_names_its_exception(
    archive, tmp_path, capsys, txbytes, exception, passes
) -> None:
    name, test = load(archive, REFUSED)

    def empty_target(fields: list[Any]) -> None:
        fields[5] = b""

    def short_target(fields: list[Any]) -> None:
        fields[5] = b"\x11" * 19

    def zero_r(fields: list[Any]) -> None:
        fields[-2] = b""

    changes = {"create": empty_target, "short": short_target, "unsigned": zero_r}
    if txbytes in changes:
        txbytes = with_txbytes(test, changes[txbytes])
    entry(test)["txbytes"] = txbytes
    entry(test)["expectException"] = f"TransactionException.{exception}"
    code, results, _ = run(tmp_path, name, test, capsys)
    assert code == (0 if passes else 1)
    if not passes:
        assert results[0]["error"].startswith(f"expected TransactionException.{exception}, got ")


def test_refused_as_expected(archive, tmp_path, capsys) -> None:
    code, results, _ = run(tmp_path, *load(archive, REFUSED), capsys)
    assert code == 0
    assert results[0]["pass"] is True


def test_refused_trace_is_the_root_line(archive, tmp_path, capsys) -> None:
    code, results, lines = run(tmp_path, *load(archive, REFUSED), capsys, "--trace")
    assert code == 0
    # A refused transaction runs no step; its trace is the line of the root alone.
    assert [json.loads(line) for line in lines] == [{"stateRoot": r["stateRoot"]} for r in results]


def test_refused_for_another_exception(archive, tmp_path, capsys) -> None:
    name, test = load(archive, REFUSED)
    entry(test)["expectException"] = "TransactionException.NONCE_MISMATCH_TOO_LOW"
    code, results, _ = run(tmp_path, name, test, capsys)
    assert code == 1
    assert "insufficientMaxFeePerBlobGas" in results[0]["error"]


def test_refused_with_another_root(archive, tmp_path, capsys) -> None:
    name, test = load(archive, REFUSED)
    # A refused transaction leaves the state as it was, so any other root fails.
    entry(test)["hash"] = ROOT
    code, results, _ = run(tmp_path, name, test, capsys)
    assert code == 1
    assert "state root mismatch" in results[0]["error"]


def test_runs_where_an_exception_is_expected(archive, tmp_path, capsys) -> None:
    name, test = load(archive, FIXTURE)
    entry(test)["expectException"] = "TransactionException.NONCE_MISMATCH_TOO_LOW"
    code, results, lines = run(tmp_path, name, test, capsys, "--trace")
    assert code == 1
    assert "the transaction ran" in results[0]["error"]
    # The trace of the run is kept.
    assert json.loads(lines[-1])["stateRoot"] == ROOT


@pytest.mark.parametrize(
    ("receipt", "error"),
    [
        ({"cumulativeGasUsed": "0x1"}, "receipt gas used mismatch"),
        ({"status": False}, "receipt status mismatch"),
        ({"status": 2}, "post.receipt.status: 2 is not 0 or 1"),
        ([], "post.receipt: not a JSON object"),
    ],
)
def test_receipt_is_checked(archive, tmp_path, capsys, receipt, error) -> None:
    name, test = load(archive, FIXTURE)
    entry(test)["receipt"] = receipt
    code, results, _ = run(tmp_path, name, test, capsys)
    assert code == 1
    assert results[0]["error"].startswith(error)


def test_receipt_status_of_one_passes(archive, tmp_path, capsys) -> None:
    name, test = load(archive, FIXTURE)
    entry(test)["receipt"] = {"status": "0x1"}
    code, _, _ = run(tmp_path, name, test, capsys)
    assert code == 0


@pytest.mark.parametrize(
    ("schedule", "error"),
    [
        ("custom", "unsupported blob schedule: config.blobSchedule.Prague is not that of the fork"),
        ("missing", "unsupported blob schedule: config.blobSchedule has no entry for Prague"),
        ([], "config.blobSchedule: not a JSON object"),
        ("text", "config.blobSchedule: not a JSON object"),
        ("entry", "config.blobSchedule.Prague: not a JSON object"),
        # A schedule given as null is given, unlike one that the config leaves out.
        (None, "config.blobSchedule: not a JSON object"),
    ],
)
def test_blob_schedule_is_checked(archive, tmp_path, capsys, schedule, error) -> None:
    name, test = load(archive, REFUSED)
    schedules = test["config"]["blobSchedule"]
    if schedule == "custom":
        schedules["Prague"]["target"] = "0x07"
    elif schedule == "missing":
        del schedules["Prague"]
    elif schedule == "entry":
        schedules["Prague"] = []
    else:
        test["config"]["blobSchedule"] = schedule
    code, results, _ = run(tmp_path, name, test, capsys)
    assert code == 1
    assert results[0]["error"] == error
