"""The `ethlib-t8n` command on blockchain tests of the release archive of execution-specs."""

import json
from pathlib import Path
from typing import Any

import pytest

from ethlib.cryptography.keccak import keccak256
from ethlib.execution import trie
from ethlib.execution.tools.t8n import main
from ethlib.serialization import rlp

ARCHIVE = "execution-specs/tests@v21.0.3/fixtures"
BLOCKCHAIN = "fixtures/blockchain_tests"
FIXTURE = f"{BLOCKCHAIN}/for_prague/cancun/eip1153_tstore/basic_tload/basic_tload_works.json"
LOGS = f"{BLOCKCHAIN}/for_prague/ported_static/stLogTests/log1_caller/log1_caller.json"
BERLIN = (
    f"{BLOCKCHAIN}/for_berlin/berlin/eip2930_access_list/acl/account_storage_warm_cold_state.json"
)

FEE_MARKET = f"{BLOCKCHAIN}/for_prague/ported_static/stExample/basefee_example/basefee_example.json"

pytestmark = pytest.mark.archive(ARCHIVE, FIXTURE, LOGS, BERLIN, FEE_MARKET)


def run(
    tmp_path: Path, alloc: Any, env: Any, txs: Any, *extra: str, fork: str = "Prague"
) -> tuple[int, dict[str, Any], dict[str, Any]]:
    """Run t8n on the three inputs; give its exit code, its result and its alloc."""
    inputs = {"alloc": alloc, "env": env, "txs": txs}
    for name, value in inputs.items():
        (tmp_path / f"{name}.json").write_text(json.dumps(value))
    out = tmp_path / "out"
    args = ["--state.fork", fork, "--output.basedir", str(out), *extra]
    args += [arg for name in inputs for arg in (f"--input.{name}", str(tmp_path / f"{name}.json"))]
    code = main(args)
    if code != 0:
        return code, {}, {}
    return (
        code,
        json.loads((out / "result.json").read_text()),
        json.loads((out / "alloc.json").read_text()),
    )


def block_env(header: dict[str, Any], withdrawals: list[Any]) -> dict[str, Any]:
    """The fields of the environment of a block that `fill` sends besides those of its parent."""
    env = {
        "currentCoinbase": header["coinbase"],
        "currentGasLimit": header["gasLimit"],
        "currentNumber": header["number"],
        "currentTimestamp": header["timestamp"],
        "currentRandom": header["mixHash"],
        "withdrawals": withdrawals,
        "blockHashes": {"0": header["parentHash"]},
    }
    if "parentBeaconBlockRoot" in header:
        env["parentBeaconBlockRoot"] = header["parentBeaconBlockRoot"]
    return env


def parent_env(test: dict[str, Any]) -> dict[str, Any]:
    """The environment of block 1 from the fields of its parent alone, as `fill` sends it."""
    (block,) = test["blocks"]
    parent = test["genesisBlockHeader"]
    env = block_env(block["blockHeader"], block.get("withdrawals", []))
    env |= {
        "parentDifficulty": parent["difficulty"],
        "parentTimestamp": parent["timestamp"],
        "parentUncleHash": parent["uncleHash"],
        "parentGasUsed": parent["gasUsed"],
        "parentGasLimit": parent["gasLimit"],
    }
    for name, field in [
        ("baseFeePerGas", "parentBaseFee"),
        ("blobGasUsed", "parentBlobGasUsed"),
        ("excessBlobGas", "parentExcessBlobGas"),
    ]:
        if name in parent:
            env[field] = parent[name]
    if int(parent["difficulty"], 16) != 0:
        # Before Paris, the mix hash is the proof of work, not a RANDAO value.
        del env["currentRandom"]
    return env


def load(archive: Path, path: str) -> dict[str, Any]:
    (test, *_) = json.loads((archive / path).read_text()).values()
    return test


@pytest.fixture
def test_case(archive) -> dict[str, Any]:
    return load(archive, FIXTURE)


def current_env(test: dict[str, Any]) -> dict[str, Any]:
    """The environment of block 1 with its current fields."""
    (block,) = test["blocks"]
    header = block["blockHeader"]
    return block_env(header, block["withdrawals"]) | {
        "currentDifficulty": header["difficulty"],
        "currentBaseFee": header["baseFeePerGas"],
        "currentExcessBlobGas": header["excessBlobGas"],
    }


def test_reaches_the_header_from_its_parent(test_case, tmp_path) -> None:
    (block,) = test_case["blocks"]
    header = block["blockHeader"]
    # The parent fields alone, as `fill` sends them: t8n derives the base fee and the blob excess.
    code, result, _ = run(tmp_path, test_case["pre"], parent_env(test_case), block["transactions"])
    assert code == 0
    assert result["stateRoot"] == header["stateRoot"]
    assert result["txRoot"] == header["transactionsTrie"]
    assert result["receiptsRoot"] == header["receiptTrie"]
    assert int(result["currentBaseFee"], 16) == int(header["baseFeePerGas"], 16)
    assert result["rejected"] == []


def test_rejects_and_goes_on(test_case, tmp_path) -> None:
    (block,) = test_case["blocks"]
    # The copy of the transaction needs more gas than the block has left, so the block rejects it.
    code, result, _ = run(
        tmp_path, test_case["pre"], current_env(test_case), block["transactions"] * 2
    )
    assert code == 0
    assert [r["index"] for r in result["rejected"]] == [1]
    assert result["stateRoot"] == block["blockHeader"]["stateRoot"]
    assert len(result["receipts"]) == 1


def test_missing_block_hash_is_the_test_convention(test_case, tmp_path) -> None:
    (block,) = test_case["blocks"]
    # From Prague the parent hash enters the state, through the history contract of EIP-2935.
    roots = []
    for hashes in [None, {"0": "0x" + keccak256(b"0").hex()}, {"0": "0x" + "00" * 32}]:
        env = current_env(test_case)
        if hashes is None:
            del env["blockHashes"]
        else:
            env["blockHashes"] = hashes
        (tmp_path / str(len(roots))).mkdir()
        code, result, _ = run(tmp_path / str(len(roots)), test_case["pre"], env, [])
        assert code == 0
        roots.append(result["stateRoot"])
    # A block that `blockHashes` leaves out has the hash of the decimal text of its number.
    assert roots[0] == roots[1] != roots[2]


def test_reward_minus_one_gives_the_genesis_root(test_case, tmp_path) -> None:
    genesis = test_case["genesisBlockHeader"]
    env = {
        "currentCoinbase": genesis["coinbase"],
        "currentGasLimit": genesis["gasLimit"],
        "currentNumber": genesis["number"],
        "currentTimestamp": genesis["timestamp"],
    }
    code, result, _ = run(tmp_path, test_case["pre"], env, [], "--state.reward", "-1")
    assert code == 0
    assert result["stateRoot"] == genesis["stateRoot"]


WITHDRAWAL = {"index": "0x0", "validatorIndex": "0x0", "address": "0x" + "22" * 20, "amount": "0x1"}


def test_receipt_logs_rebuild_the_receipt(archive, tmp_path) -> None:
    test = load(archive, LOGS)
    (block,) = test["blocks"]
    code, result, _ = run(tmp_path, test["pre"], parent_env(test), block["transactions"])
    assert code == 0
    (receipt,) = result["receipts"]
    assert receipt["logs"], "the transaction writes a log"
    # The receipt as the filler rebuilds it from the JSON: status, gas, Bloom filter and logs.
    logs = [
        [
            bytes.fromhex(log["address"][2:]),
            [bytes.fromhex(t[2:]) for t in log["topics"]],
            bytes.fromhex(log["data"][2:]),
        ]
        for log in receipt["logs"]
    ]
    status = b"\x01" if receipt["status"] == "0x1" else b""
    gas = int(receipt["cumulativeGasUsed"], 16)
    encoded = rlp.encode(
        [
            status,
            gas.to_bytes((gas.bit_length() + 7) // 8, "big"),
            bytes.fromhex(receipt["logsBloom"][2:]),
            logs,
        ]
    )
    (expected,) = block["receipts"]
    assert "0x" + encoded.hex() == expected["rlp"]
    assert "0x" + trie.root([(rlp.encode(b""), encoded)]).hex() == result["receiptsRoot"]
    assert result["receiptsRoot"] == block["blockHeader"]["receiptTrie"]


def declined(capsys, code: int, message: str) -> None:
    """Check that t8n declined with exit 1 and wrote `message` to standard error."""
    assert code == 1
    assert message in capsys.readouterr().err


def test_reward_of_the_fork_and_no_other(archive, tmp_path, capsys) -> None:
    test = load(archive, BERLIN)
    (block,) = test["blocks"]
    env, txs = parent_env(test), block["transactions"]
    # Berlin pays 2 ether to the beneficiary, in decimal or hex.
    for reward in ["2000000000000000000", "0x1bc16d674ec80000"]:
        code, result, _ = run(
            tmp_path, test["pre"], env, txs, "--state.reward", reward, fork="Berlin"
        )
        assert code == 0
        assert result["stateRoot"] == block["blockHeader"]["stateRoot"]
    for reward, message in [
        ("0", "--state.reward 0: only the reward of the fork, 2000000000000000000, is supported"),
        ("1", "--state.reward 1: only the reward of the fork"),
        ("two", "--state.reward: not a number"),
    ]:
        code, _, _ = run(tmp_path, test["pre"], env, txs, "--state.reward", reward, fork="Berlin")
        declined(capsys, code, message)


MINUS_ONE = "--state.reward -1 with transactions or withdrawals is not supported"
EARLY = "withdrawals: withdrawals before Shanghai are not supported"


@pytest.mark.parametrize(
    ("fork", "extra", "message"),
    [
        # A withdrawal alone, on each side of Shanghai.
        ("Berlin", (), EARLY),
        ("Shanghai", (), None),
        ("Berlin", ("--state.reward", "-1"), EARLY),
        ("Shanghai", ("--state.reward", "-1"), MINUS_ONE),
    ],
)
def test_withdrawal_alone(test_case, tmp_path, capsys, fork, extra, message) -> None:
    env = current_env(test_case) | {"withdrawals": [WITHDRAWAL]}
    code, result, _ = run(tmp_path, test_case["pre"], env, [], *extra, fork=fork)
    if message is None:
        assert code == 0
        assert (
            result["withdrawalsRoot"]
            != "0x" + "56e81f171bcc55a6ff8345e692c0f86e5b48e01b996cadc001622fb5e363b421"
        )
    else:
        declined(capsys, code, message)


def test_reward_minus_one_declines_transactions(test_case, tmp_path, capsys) -> None:
    (block,) = test_case["blocks"]
    env = current_env(test_case)
    code, _, _ = run(tmp_path, test_case["pre"], env, block["transactions"], "--state.reward", "-1")
    declined(capsys, code, MINUS_ONE)


TOO_WIDE = "the excess blob gas is not below 2^64"


@pytest.mark.parametrize(
    ("change", "message", "fork"),
    [
        (
            {"ommers": [{"delta": 1, "address": "0x" + "11" * 20}]},
            "ommers: ommers are not supported",
            "Prague",
        ),
        ({"ommers": {}}, "ommers: not a JSON array", "Prague"),
        # Shanghai has no blob base fee, so the widest excess runs without its long computation.
        ({"currentExcessBlobGas": hex(2**64 - 1)}, None, "Shanghai"),
        ({"currentExcessBlobGas": hex(2**64)}, f"currentExcessBlobGas: {TOO_WIDE}", "Shanghai"),
        # At Prague an excess near 2^64 makes the blob base fee take about 10^12 steps.
        ({"currentExcessBlobGas": hex(2**32)}, None, "Prague"),
        ({"currentExcessBlobGas": hex(2**64)}, f"currentExcessBlobGas: {TOO_WIDE}", "Prague"),
        # A parent field beyond 64 bits is declined, even where the excess it gives would fit.
        (
            {"parentExcessBlobGas": hex(2**64), "parentBlobGasUsed": "0x0"},
            "parentExcessBlobGas: not below 2^64",
            "Prague",
        ),
        (
            {"parentExcessBlobGas": "0x0", "parentBlobGasUsed": hex(2**64)},
            "parentBlobGasUsed: not below 2^64",
            "Prague",
        ),
        # Parent fields that fit can still give an excess that does not.
        (
            {"parentExcessBlobGas": hex(2**64 - 1), "parentBlobGasUsed": hex(2**64 - 1)},
            "parentExcessBlobGas: the excess blob gas derived from the parent is not below 2^64",
            "Prague",
        ),
        ({"currentTimestamp": hex(2**256 - 1)}, None, "Prague"),
        ({"currentTimestamp": hex(2**256)}, "currentTimestamp: not below 2^256", "Prague"),
        ({"slotNumber": hex(2**64 - 1)}, None, "Prague"),
        ({"slotNumber": hex(2**64)}, "slotNumber: not below 2^64", "Prague"),
    ],
)
def test_environment_bounds(test_case, tmp_path, capsys, change, message, fork) -> None:
    (block,) = test_case["blocks"]
    env = current_env(test_case) | change
    code, _, _ = run(tmp_path, test_case["pre"], env, block["transactions"], fork=fork)
    if message is None:
        assert code == 0
    else:
        declined(capsys, code, message)


@pytest.mark.parametrize(
    ("chain_id", "error"),
    [
        ("1", None),
        ("0x1", None),
        ("one", "--state.chainid: not a number"),
        ("", "--state.chainid: empty"),
    ],
)
def test_chain_id_is_a_quantity(test_case, tmp_path, capsys, chain_id, error) -> None:
    (block,) = test_case["blocks"]
    env = current_env(test_case)
    code, result, _ = run(
        tmp_path, test_case["pre"], env, block["transactions"], "--state.chainid", chain_id
    )
    if error is None:
        # A chain read wrong would reject the transaction and still exit with 0.
        assert code == 0
        assert result["rejected"] == []
        assert result["stateRoot"] == block["blockHeader"]["stateRoot"]
    else:
        declined(capsys, code, error)


def test_mixed_fees_are_declined(test_case, tmp_path, capsys) -> None:
    (block,) = test_case["blocks"]
    (tx,) = block["transactions"]
    mixed = tx | {"maxFeePerGas": "0x0a"}
    code, _, _ = run(tmp_path, test_case["pre"], current_env(test_case), [mixed])
    declined(capsys, code, "gasPrice: given with the fees of EIP-1559")


@pytest.mark.parametrize(
    "field",
    [
        {"blobVersionedHashes": ["0x01" + "00" * 31]},
        {"authorizationList": []},
        {"maxFeePerBlobGas": "0x01"},
    ],
)
def test_gas_price_with_typed_fields_is_declined(test_case, tmp_path, capsys, field) -> None:
    (block,) = test_case["blocks"]
    (tx,) = block["transactions"]
    # A legacy gas price with the fields of type 3 or type 4 is no transaction of either kind.
    code, _, _ = run(tmp_path, test_case["pre"], current_env(test_case), [tx | field])
    declined(capsys, code, "gasPrice: given with the fields of a blob or set-code transaction")


@pytest.mark.parametrize(
    ("fields", "message"),
    [
        (
            {"blobVersionedHashes": ["0x01" + "00" * 31], "authorizationList": []},
            "authorizationList: given with the blob hashes of a blob transaction",
        ),
        (
            {"maxFeePerBlobGas": "0x01"},
            "maxFeePerBlobGas: given without the blob hashes of a blob transaction",
        ),
    ],
)
def test_typed_fields_of_two_types_are_declined(
    test_case, tmp_path, capsys, fields, message
) -> None:
    (block,) = test_case["blocks"]
    (tx,) = block["transactions"]
    # A fee-market transaction, which the fields of another type would otherwise join unread.
    fee_market = {k: v for k, v in tx.items() if k not in ("gasPrice", "type")}
    fee_market |= {"maxFeePerGas": "0x0a", "maxPriorityFeePerGas": "0x00"} | fields
    code, _, _ = run(tmp_path, test_case["pre"], current_env(test_case), [fee_market])
    declined(capsys, code, message)


def run_both(tmp_path: Path, alloc: Any, env: Any, txs: Any, other: tuple[Any, Any]):
    """Run t8n on the inputs and on `other`, its env and txs; give both results and allocs."""
    first = run(tmp_path / "a", alloc, env, txs)
    second = run(tmp_path / "b", alloc, *other)
    return first, second


def test_null_field_is_omitted_field(test_case, tmp_path) -> None:
    (block,) = test_case["blocks"]
    env = current_env(test_case)
    # From Paris, a filler may give the difficulty as null beside `currentRandom`.
    omitted = {k: v for k, v in env.items() if k != "currentDifficulty"}
    (tmp_path / "a").mkdir()
    (tmp_path / "b").mkdir()
    txs = block["transactions"]
    first, second = run_both(
        tmp_path, test_case["pre"], env | {"currentDifficulty": None}, txs, (omitted, txs)
    )
    assert first[0] == second[0] == 0
    assert first[1:] == second[1:]
    assert first[1]["stateRoot"] == block["blockHeader"]["stateRoot"]


def test_null_gas_price_is_omitted_gas_price(archive, tmp_path) -> None:
    test = load(archive, FEE_MARKET)
    (block,) = test["blocks"]
    (tx,) = block["transactions"]
    assert tx["type"] == "0x02"
    env = parent_env(test)
    # A fee-market transaction may carry a null gas price; it is the one without.
    (tmp_path / "a").mkdir()
    (tmp_path / "b").mkdir()
    first, second = run_both(tmp_path, test["pre"], env, [tx | {"gasPrice": None}], (env, [tx]))
    assert first[0] == second[0] == 0
    assert first[1:] == second[1:]
    assert first[1]["rejected"] == []
    assert len(first[1]["receipts"]) == 1
    assert first[1]["stateRoot"] == block["blockHeader"]["stateRoot"]


def test_amsterdam_is_declined(test_case, tmp_path, capsys) -> None:
    code, _, _ = run(tmp_path, test_case["pre"], current_env(test_case), [], fork="Amsterdam")
    declined(capsys, code, "unsupported fork Amsterdam: no blockAccessList in the result")


def test_randao_falls_back_to_the_parent_difficulty(test_case, tmp_path) -> None:
    (block,) = test_case["blocks"]
    (tx,) = block["transactions"]
    # The callee stores PREVRANDAO at slot 0: PREVRANDAO, PUSH0, SSTORE, STOP.
    alloc = dict(test_case["pre"])
    alloc[tx["to"]] = alloc[tx["to"]] | {"code": "0x445f5500"}
    env = current_env(test_case)
    del env["currentRandom"], env["currentDifficulty"]
    env["parentDifficulty"] = "0x1234"
    code, _, post = run(tmp_path, alloc, env, [tx])
    assert code == 0
    assert int(post[tx["to"]]["storage"]["0x" + "00" * 32], 16) == 0x1234
