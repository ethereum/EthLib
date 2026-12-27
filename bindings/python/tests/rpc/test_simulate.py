"""The simulated blocks of eth_simulateV1, its checks, and the overrides of its accounts."""

import dataclasses
import hashlib
import json
from collections.abc import Mapping
from pathlib import Path
from typing import Any, Final

import pytest

from ethlib.cryptography.keccak import keccak256
from ethlib.execution import rpc
from ethlib.serialization import rlp
from ethlib.state import state_root
from json_values import as_int, as_list, as_object, as_str, parse
from raising import raises
from rlp_items import as_list as rlp_list

from .chain import (
    FIXTURES,
    ReplayChain,
    answers_of,
    block_hash,
    fixture_answers,
    genesis_block,
    genesis_state,
    read_fixture,
    replay_chain,
    scalar,
    synthetic_genesis,
)

# The vendored fixtures of the method.
SIMULATE: Final = sorted((FIXTURES / "eth_simulateV1").glob("*.io"))

# The answer of a request that passes every check and runs its blocks.
RESULT: Final = None

# The number and the time of the head of the test chain.
HEAD_NUMBER: Final = 60
HEAD_TIME: Final = 0x258


def _answer_codes(requests: list[str]) -> list[int | None]:
    """The error code of the response of the chain to each request, or None for a result."""
    codes: list[int | None] = []
    for text in replay_chain().serve(requests):
        assert text is not None
        response = as_object(parse(text))
        assert set(response) in ({"jsonrpc", "id", "error"}, {"jsonrpc", "id", "result"})
        codes.append(as_int(response, "error", "code") if "error" in response else RESULT)
    return codes


def _call(call: Mapping[str, Any]) -> dict[str, Any]:
    """A call result without the message of its error, after checking the prefix of a revert."""
    if "error" not in call:
        return dict(call)
    error = dict(call["error"])
    message = error.pop("message")
    # The schema fixes the start of the message of a revert, and leaves the rest to the client.
    assert error["code"] != 3 or message.startswith("execution reverted")
    return {**call, "error": error}


def _blocks(response: Mapping[str, Any]) -> list[dict[str, Any]]:
    """The blocks of a response, without the error messages of their calls."""
    return [
        {**block, "calls": [_call(call) for call in block["calls"]]} for block in response["result"]
    ]


def _request(payload: Mapping[str, Any], *block: str) -> str:
    """The text of an eth_simulateV1 request with the payload and the optional base block."""
    params = [payload, *block]
    return json.dumps({"jsonrpc": "2.0", "id": 1, "method": "eth_simulateV1", "params": params})


def test_every_fixture_is_vendored() -> None:
    """The suite holds every fixture of the method at the pinned commit."""
    assert len(SIMULATE) == 107


@pytest.fixture(scope="module")
def answers() -> dict[str, dict[str, Any]]:
    """The response of the chain to each request of the fixtures, by its text."""
    return fixture_answers(SIMULATE)


@pytest.mark.parametrize("path", SIMULATE, ids=lambda path: path.stem)
def test_fixture(path: Path, answers: dict[str, dict[str, Any]]) -> None:
    """The view answers the code or the blocks of each request; the source fixes no message."""
    for exchange in read_fixture(path).exchanges:
        response = answers[exchange.request]
        if "error" in exchange.response:
            assert response["error"]["code"] == exchange.response["error"]["code"]
        else:
            assert "result" in response, response.get("error")
            assert _blocks(response) == _blocks(exchange.response)


# The identity precompile, an address that it can move to, and code that returns the word 42.
# The sender of the calls, which needs no balance without validation.
CALLER: Final = f"0x{0xC0:040x}"
IDENTITY: Final = f"0x{4:040x}"
MOVED: Final = f"0x{0xC2:040x}"
RETURN_42: Final = "0x602a60005260206000f3"
WORD_42: Final = f"0x{42:064x}"


# Two withdrawals to the same address, of 2 and 3 Gwei.
WITHDRAWALS: Final = [
    {
        "index": f"0x{i:x}",
        "validatorIndex": f"0x{i + 1:x}",
        "address": MOVED,
        "amount": f"0x{i + 2:x}",
    }
    for i in range(2)
]


@pytest.mark.parametrize(
    ("withdrawals", "credited"),
    [(None, 17), ([], 17), (WITHDRAWALS, 5_000_000_017)],
    ids=["omitted", "empty", "credit"],
)
def test_simulate_withdrawals_override(
    withdrawals: list[dict[str, str]] | None, credited: int
) -> None:
    """A withdrawal override credits its address after the calls of its block."""
    call = {"from": CALLER, "to": MOVED, "gas": "0x186a0"}
    # SELFBALANCE, then store and return the 32-byte word.
    first: dict[str, Any] = {
        "stateOverrides": {MOVED: {"balance": hex(17), "code": "0x475f5260205ff3"}},
        "calls": [call],
    }
    if withdrawals is not None:
        first["blockOverrides"] = {"withdrawals": withdrawals}
    request = _request({"blockStateCalls": [first, {"calls": [call]}]})
    blocks = as_list(answers_of([request])[request], "result")
    assert [as_list(block, "withdrawals") for block in blocks] == [withdrawals or [], []]
    # EIP-4895 credits 10^9 wei per Gwei, after the calls of the block.
    for block, balance in zip(blocks, (17, credited), strict=True):
        assert as_str(block, "calls", 0, "status") == "0x1"
        assert as_str(block, "calls", 0, "returnData") == f"0x{balance:064x}"


def _withdrawals(count: int) -> list[dict[str, str]]:
    """Withdrawals of 1 Gwei each to the moved address, with distinct indices."""
    return [
        {"index": hex(i), "validatorIndex": hex(i), "address": MOVED, "amount": "0x1"}
        for i in range(count)
    ]


def test_simulate_withdrawals_at_most_sixteen() -> None:
    """A block override of 16 withdrawals is read, and one of 17 is an invalid parameter."""
    # The schema `Withdrawals` allows at most 16 withdrawals.
    # https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/schemas/withdrawal.yaml#L24-L29
    sixteen = _request({"blockStateCalls": [{"blockOverrides": {"withdrawals": _withdrawals(16)}}]})
    seventeen = _request(
        {"blockStateCalls": [{"blockOverrides": {"withdrawals": _withdrawals(17)}}]}
    )
    answers = answers_of([sixteen, seventeen])
    assert as_list(answers[sixteen], "result", 0, "withdrawals") == _withdrawals(16)
    assert answers[seventeen]["error"] == {
        "code": -32602,
        "message": "Invalid params: withdrawals: more than 16 withdrawals",
    }


@pytest.mark.parametrize("validation", [None, False, True])
def test_simulate_reports_blob_base_fee(validation: bool | None) -> None:
    """BLOBBASEFEE reads the computed blob price even if validation is absent or off."""
    # BLOBBASEFEE; store and return the 32-byte word.
    block: dict[str, Any] = {
        "stateOverrides": {MOVED: {"code": "0x4a5f5260205ff3"}},
        "calls": [{"from": CALLER, "to": MOVED, "gas": "0x186a0"}],
    }
    payload: dict[str, Any] = {"blockStateCalls": [block]}
    if validation is not None:
        payload["validation"] = validation
    if validation is True:
        block["stateOverrides"][CALLER] = {"balance": "0x1000000000000000"}
        block["calls"][0]["maxFeePerGas"] = "0x1000000000"
    request = _request(payload)
    call = as_object(answers_of([request])[request], "result", 0, "calls", 0)
    assert as_str(call, "status") == "0x1"
    # This chain's next block has zero excess blob gas, so EIP-4844 gives 1 wei.
    assert as_str(call, "returnData") == f"0x{1:064x}"


@pytest.mark.parametrize(
    ("prague", "excess_blobs", "blob_fee"),
    [(False, 77, 20), (True, 74, 6)],
    ids=["cancun", "prague-activation"],
)
def test_simulate_uses_the_child_blob_schedule(
    prague: bool, excess_blobs: int, blob_fee: int
) -> None:
    """A block at the Prague activation uses the new target and update fraction."""
    # The fixture gives the request queue contracts that Prague calls.
    state = replay_chain().state
    config = {
        "chainId": 1,
        "depositContractAddress": "0x" + "00" * 20,
        "activations": [["dencun", "block", 0]],
    }
    if prague:
        config["activations"].append(["pectra", "time", 112])
    gas_per_blob = 2**17
    block = rlp_list(rlp.decode(synthetic_genesis("dencun", state)))
    header = rlp_list(block[0])
    # The parent has an excess of 80 blobs and uses no blob gas.
    header[18] = scalar(80 * gas_per_blob)
    block[0] = header
    head = ("dencun", rlp.encode(block))
    chain = ReplayChain(
        config=config,
        state=state,
        blocks=(head,),
        forkchoice=(block_hash(head), bytes(32), bytes(32)),
        network_id=1,
    )
    request = _request(
        {
            "blockStateCalls": [
                {
                    "stateOverrides": {MOVED: {"code": "0x4a5f5260205ff3"}},
                    "calls": [{"from": CALLER, "to": MOVED, "gas": "0x186a0"}],
                }
            ]
        },
        "latest",
    )
    (answer,) = chain.serve([request])
    assert answer is not None
    simulated = as_object(parse(answer), "result", 0)
    assert as_str(simulated, "timestamp") == "0x70"
    # EIP-4844 subtracts three blobs and uses 3338477 in Cancun.
    # EIP-7691 subtracts six blobs and uses 5007716 at Prague.
    assert as_str(simulated, "excessBlobGas") == hex(excess_blobs * gas_per_blob)
    assert as_str(simulated, "calls", 0, "status") == "0x1"
    assert as_str(simulated, "calls", 0, "returnData") == f"0x{blob_fee:064x}"


@pytest.mark.parametrize(
    ("validation", "cap"),
    [
        (False, None),
        (False, "0x0"),
        (False, "0x1"),
        (False, "0x2"),
        (False, "0x5"),
        (True, "0x0"),
        (True, "0x2"),
    ],
)
def test_simulate_applies_blob_fee_cap(validation: bool, cap: str | None) -> None:
    """Without validation a zero or omitted cap waives the blob fee; other caps meet the price."""
    tx: dict[str, Any] = {
        "from": CALLER,
        "to": MOVED,
        "gas": "0x186a0",
        "blobVersionedHashes": ["0x01" + "00" * 31],
    }
    if cap is not None:
        tx["maxFeePerBlobGas"] = cap
    if validation:
        tx["maxFeePerGas"] = "0x1"
    request = _request(
        {
            "validation": validation,
            "blockStateCalls": [
                {
                    "blockOverrides": {"blobBaseFee": "0x2", "baseFeePerGas": "0x0"},
                    "stateOverrides": {
                        CALLER: {"balance": "0x100000"},
                        # Return BLOBBASEFEE and the caller's balance after buying gas.
                        MOVED: {"code": "0x4a5f52333160205260405ff3"},
                    },
                    "calls": [tx],
                },
            ],
        }
    )
    response = answers_of([request])[request]
    capped = int(cap or "0x0", 16)
    # Without validation, a cap of 0 or none is waived; any other cap meets the price.
    if capped < 2 and (validation or capped != 0):
        # EthLib's code for a rule that the method's error list leaves out.
        assert as_int(response, "error", "code") == -32602
        assert as_str(response, "error", "message").endswith(
            f"maximum fee per blob gas {capped} is below the blob gas price 2"
        )
        return
    call = as_object(response, "result", 0, "calls", 0)
    assert as_str(call, "status") == "0x1"
    # A checked cap pays the block's price for one blob of 2^17 blob gas, not the cap.
    paid = 2 * 131_072 if capped else 0
    assert as_str(call, "returnData") == f"0x{2:064x}{0x100000 - paid:064x}"


def _precompile_request(overrides: Mapping[str, Any]) -> str:
    """The request that sends 0x1234 to the identity address and to its destination."""
    calls = [{"from": CALLER, "to": target, "input": "0x1234"} for target in (IDENTITY, MOVED)]
    return _request({"blockStateCalls": [{"stateOverrides": overrides, "calls": calls}]})


# The state override schema moves a precompile before it sets code, and code replaces it.
PRECOMPILE_CODE = [
    pytest.param({}, ["0x1234", "0x"], id="no-override"),
    pytest.param({IDENTITY: {"code": RETURN_42}}, [WORD_42, "0x"], id="code"),
    pytest.param({IDENTITY: {"code": "0x"}}, ["0x", "0x"], id="empty-code"),
    pytest.param({IDENTITY: {"balance": "0x1"}}, ["0x1234", "0x"], id="balance-only"),
    pytest.param({IDENTITY: {"movePrecompileToAddress": MOVED}}, ["0x", "0x1234"], id="move"),
    pytest.param(
        {IDENTITY: {"movePrecompileToAddress": MOVED, "code": RETURN_42}},
        [WORD_42, "0x1234"],
        id="move-then-code",
    ),
    pytest.param(
        {IDENTITY: {"movePrecompileToAddress": MOVED}, MOVED: {"code": RETURN_42}},
        ["0x", WORD_42],
        id="code-at-destination",
    ),
]


@pytest.mark.parametrize(("overrides", "data"), PRECOMPILE_CODE)
def test_precompile_code(
    overrides: Mapping[str, Any], data: list[str], override_answers: dict[str, dict[str, Any]]
) -> None:
    """Calls to the identity address and to its destination run the code or the precompile."""
    calls = as_list(override_answers[_precompile_request(overrides)], "result", 0, "calls")
    assert [as_str(call, "returnData") for call in calls] == data


# An account that delegates to the SHA-256 precompile, and a proxy whose code calls that account.
# The proxy returns what its call returns.
SHA256: Final = f"0x{2:040x}"
DELEGATOR: Final = f"0x{0xC3:040x}"
PROXY: Final = f"0x{0xC4:040x}"
DELEGATION: Final = f"0xef0100{SHA256[2:]}"
CALL_DELEGATOR: Final = f"0x6000600060006000600073{DELEGATOR[2:]}5af1503d600060003e3d6000f3"
SHA256_1234: Final = f"0x{hashlib.sha256(bytes.fromhex('1234')).hexdigest()}"


def _delegation_request(overrides: list[Mapping[str, Any]]) -> str:
    """The request that calls the delegator, the proxy and SHA-256 in each block."""
    # The first block also sets the delegation of the delegator and the code of the proxy.
    accounts = {DELEGATOR: {"code": DELEGATION}, PROXY: {"code": CALL_DELEGATOR}}
    calls = [{"from": CALLER, "to": to, "input": "0x1234"} for to in (DELEGATOR, PROXY, SHA256)]
    blocks = [
        {"stateOverrides": {**(accounts if number == 0 else {}), **override}, "calls": calls}
        for number, override in enumerate(overrides)
    ]
    return _request({"blockStateCalls": blocks})


# Code replaces a precompile only in its block, and the code stays in the state after it.
DELEGATION_TO_PRECOMPILE = [
    pytest.param([{}], [["0x", "0x", SHA256_1234]], id="no-override"),
    pytest.param([{SHA256: {"code": RETURN_42}}], [[WORD_42, WORD_42, WORD_42]], id="code"),
    pytest.param(
        [{SHA256: {"code": RETURN_42}}, {}],
        [[WORD_42, WORD_42, WORD_42], ["0x", "0x", SHA256_1234]],
        id="code-in-earlier-block",
    ),
]


@pytest.fixture(scope="module")
def override_answers() -> dict[str, dict[str, Any]]:
    """The responses to both sets of precompile overrides, from one replay."""
    requests = []
    for case in PRECOMPILE_CODE:
        accounts = case.values[0]
        assert isinstance(accounts, dict)
        requests.append(_precompile_request(accounts))
    for case in DELEGATION_TO_PRECOMPILE:
        blocks = case.values[0]
        assert isinstance(blocks, list)
        requests.append(_delegation_request(blocks))
    return answers_of(requests)


@pytest.mark.parametrize(("overrides", "data"), DELEGATION_TO_PRECOMPILE)
def test_delegation_to_precompile(
    overrides: list[Mapping[str, Any]],
    data: list[list[str]],
    override_answers: dict[str, dict[str, Any]],
) -> None:
    """A delegation to a precompile runs the code that replaces it in its block, else empty code.

    This holds for the first frame and for an inner CALL, also when an earlier block set the code.
    """
    blocks = as_list(override_answers[_delegation_request(overrides)], "result")
    assert [
        [as_str(call, "returnData") for call in as_list(block, "calls")] for block in blocks
    ] == data


# The blocks between the override block and the call block, and the fields of the call block.
# An empty block and the gap blocks in front of a later number must keep the precompile running.
AFTER_DELEGATION = [
    pytest.param([], {}, id="next-block"),
    pytest.param([{}], {}, id="after-empty-block"),
    pytest.param([], {"blockOverrides": {"number": hex(HEAD_NUMBER + 4)}}, id="after-gap-blocks"),
]


@pytest.mark.parametrize(("between", "call_block"), AFTER_DELEGATION)
def test_precompile_runs_again_after_delegation(
    between: list[dict[str, Any]], call_block: dict[str, Any]
) -> None:
    """A later block runs the precompile again, though its address still holds a delegation."""
    overrides = {
        SHA256: {"code": "0xef0100" + "11" * 20},
        # The proxy calls SHA-256 with no input.
        PROXY: {"code": CALL_DELEGATOR.replace(DELEGATOR[2:], SHA256[2:])},
    }
    calls = [{"from": CALLER, "to": to, "input": "0x" + "22" * 32} for to in (SHA256, PROXY)]
    blocks = [{"stateOverrides": overrides}, *between, {**call_block, "calls": calls}]
    request = _request({"blockStateCalls": blocks})
    # Gap blocks count in the result, so the calls are in its last block.
    results = as_list(as_list(answers_of([request])[request], "result")[-1], "calls")
    data = [as_str(call, "returnData") for call in results]
    assert data == [f"0x{hashlib.sha256(i).hexdigest()}" for i in (b"\x22" * 32, b"")]


def test_moved_precompile_follows_delegation() -> None:
    """A move's destination follows its delegation, though an earlier block set precompile code."""
    target, delegate = f"0x{0xC5:040x}", f"0x{0xC6:040x}"
    earlier = {
        f"0x{5:040x}": {"code": RETURN_42},
        target: {"code": "0xef0100" + delegate[2:]},
        delegate: {"code": RETURN_42},
    }
    later = {
        "stateOverrides": {SHA256: {"movePrecompileToAddress": target}},
        "calls": [{"from": CALLER, "to": target, "input": "0x1234"}],
    }
    request = _request({"blockStateCalls": [{"stateOverrides": earlier}, later]})
    results = as_list(answers_of([request])[request], "result", 1, "calls")
    assert [as_str(call, "returnData") for call in results] == [WORD_42]


# Requests that pass every check before the execution, and requests that fail one.
CHECKS = [
    pytest.param({"blockStateCalls": [{}]}, RESULT, id="one-empty-block"),
    # The schema asks for at least one block.
    pytest.param({"blockStateCalls": []}, -32602, id="no-block"),
    # A gap counts toward the limit of 256 blocks: 256 blocks fit, 257 do not.
    pytest.param(
        {"blockStateCalls": [{"blockOverrides": {"number": hex(HEAD_NUMBER + 256)}}]},
        RESULT,
        id="gap-to-limit",
    ),
    pytest.param(
        {"blockStateCalls": [{"blockOverrides": {"number": hex(HEAD_NUMBER + 257)}}]},
        -38026,
        id="gap-above-limit",
    ),
    pytest.param(
        {"blockStateCalls": [{"blockOverrides": {"number": hex(HEAD_NUMBER)}}]},
        -38020,
        id="number-of-base",
    ),
    pytest.param(
        {"blockStateCalls": [{"blockOverrides": {"time": hex(HEAD_TIME)}}]},
        -38021,
        id="time-of-base",
    ),
    # A block without a time comes 12 seconds later, which must stay below 2^64.
    pytest.param(
        {"blockStateCalls": [{"blockOverrides": {"time": hex(2**64 - 13)}}, {}]},
        RESULT,
        id="default-time-at-uint64-max",
    ),
    pytest.param(
        {"blockStateCalls": [{"blockOverrides": {"time": hex(2**64 - 1)}}, {}]},
        -38021,
        id="default-time-above-uint64",
    ),
    # A block without a number after the number 2^64 - 1 leaves a gap past the limit first.
    pytest.param(
        {"blockStateCalls": [{"blockOverrides": {"number": hex(2**64 - 1)}}, {}]},
        -38026,
        id="default-number-above-uint64",
    ),
    pytest.param(
        {"blockStateCalls": [{"blockOverrides": {"Number": "0x3d"}}]}, -32602, id="key-in-case"
    ),
    pytest.param(
        {"blockStateCalls": [{"blockOverrides": {"number": hex(2**64)}}]},
        -32602,
        id="number-above-uint64",
    ),
    # The precompile of ECRECOVER moves to another address, or to its own.
    pytest.param(
        {
            "blockStateCalls": [
                {"stateOverrides": {f"0x{1:040x}": {"movePrecompileToAddress": f"0x{0xC2:040x}"}}}
            ]
        },
        RESULT,
        id="move-precompile",
    ),
    pytest.param(
        {
            "blockStateCalls": [
                {"stateOverrides": {f"0x{1:040x}": {"movePrecompileToAddress": f"0x{1:040x}"}}}
            ]
        },
        -38022,
        id="move-precompile-to-itself",
    ),
]


@pytest.fixture(scope="module")
def check_codes() -> dict[str, int | None]:
    """The error code of each validation case, or None for a result, by request text."""
    requests = []
    for case in CHECKS:
        payload = case.values[0]
        assert isinstance(payload, dict)
        requests.append(_request(payload))
    return dict(zip(requests, _answer_codes(requests), strict=True))


@pytest.mark.parametrize(("payload", "code"), CHECKS)
def test_checks(
    payload: Mapping[str, Any], code: int | None, check_codes: dict[str, int | None]
) -> None:
    """A request on the head gets the code of the first check that it fails."""
    assert check_codes[_request(payload)] == code


def test_item_cap_with_validation() -> None:
    """A gas limit of 1004 fits no item of the block access list, which only validation checks."""
    blocks = [{"blockOverrides": {"gasLimit": hex(1004)}}]
    requests = [
        _request({"blockStateCalls": blocks}),
        _request({"blockStateCalls": blocks, "validation": True}),
    ]
    assert _answer_codes(requests) == [RESULT, -32603]


# Code that returns the gas left, as one 32-byte word.
RETURN_GAS: Final = "0x5a60005260206000f3"

# The global gas budget of a simulation, the value that the fixtures take.
GAS_BUDGET: Final = 50_000_000


def _gas_calls(gases: list[int], *, validation: bool) -> dict[str, Any]:
    """The response to one block of calls that name `gases` and return the gas left."""
    calls = [{"from": CALLER, "to": MOVED, "gas": hex(gas)} for gas in gases]
    block = {
        # A base fee of 0, so that a call without a fee passes the checks of validation.
        "blockOverrides": {"gasLimit": hex(2**63), "baseFeePerGas": "0x0"},
        "stateOverrides": {MOVED: {"code": RETURN_GAS}},
        "calls": calls,
    }
    payload = {"blockStateCalls": [block], "validation": validation}
    (text,) = replay_chain().serve([_request(payload)])
    assert text is not None
    return json.loads(text)


def test_call_gas_capped_at_budget() -> None:
    """Without validation, a call that names more gas than the budget left runs with the budget."""
    capped = _gas_calls([2**62], validation=False)["result"][0]["calls"]
    # GAS reads the same gas left as for a call that names exactly the budget.
    assert capped == _gas_calls([GAS_BUDGET], validation=False)["result"][0]["calls"]
    assert int(capped[0]["returnData"], 16) < GAS_BUDGET


def test_call_gas_above_budget_left_with_validation() -> None:
    """With validation, a call that names more gas than the budget left gets code -38026."""
    (first, _) = _gas_calls([100_000, 100_000], validation=True)["result"][0]["calls"]
    left = GAS_BUDGET - int(first["gasUsed"], 16)
    # The budget left after the first call is the most gas that the second call may name.
    assert "result" in _gas_calls([100_000, left], validation=True)
    assert _gas_calls([100_000, left + 1], validation=True)["error"] == {
        "code": -38026,
        "message": "Client adjustable limit exceeded: gas budget exceeded",
    }


# A Prague block and a BPO1 block, after the base blocks 45 and 50, with a gas limit above 2^24.
PRAGUE_BASE: Final = hex(45)
FUSAKA_BASE: Final = hex(50)
BLOCK_GAS_LIMIT: Final = 30_000_000

# The time at which the test chain activates Osaka, the execution side of Fusaka.
OSAKA_TIME: Final = json.loads((FIXTURES / "genesis.json").read_text())["config"]["osakaTime"]

# The cap of EIP-7825 on the gas limit of a transaction, from Fusaka to BPO5.
TX_GAS_CAP: Final = 2**24


def _gas_call(base: str, gas: int | None, *, validation: bool) -> dict[str, Any]:
    """The response to one call after `base` that returns the gas left, with `gas` if any."""
    call: dict[str, Any] = {"from": CALLER, "to": MOVED}
    if gas is not None:
        call["gas"] = hex(gas)
    block = {
        "blockOverrides": {"gasLimit": hex(BLOCK_GAS_LIMIT), "baseFeePerGas": "0x0"},
        "stateOverrides": {MOVED: {"code": RETURN_GAS}},
        "calls": [call],
    }
    payload = {"blockStateCalls": [block], "validation": validation}
    (text,) = replay_chain().serve([_request(payload, base)])
    assert text is not None
    return json.loads(text)


# The gas that a call runs with: the gas it names, else its default, around the cap of EIP-7825.
CALL_GAS = [
    # Before Fusaka no cap exists, even with validation.
    pytest.param(PRAGUE_BASE, TX_GAS_CAP + 1, True, TX_GAS_CAP + 1, id="prague-above-cap"),
    pytest.param(PRAGUE_BASE, None, True, BLOCK_GAS_LIMIT, id="prague-default"),
    # From Fusaka to BPO5 with validation: the cap itself fits, and the default stays under it.
    pytest.param(FUSAKA_BASE, TX_GAS_CAP, True, TX_GAS_CAP, id="fusaka-validation-at-cap"),
    pytest.param(FUSAKA_BASE, None, True, TX_GAS_CAP, id="fusaka-validation-default"),
    # Without validation the cap is lifted, and the default is the gas that the block has left.
    pytest.param(FUSAKA_BASE, TX_GAS_CAP + 1, False, TX_GAS_CAP + 1, id="fusaka-above-cap"),
    pytest.param(FUSAKA_BASE, None, False, BLOCK_GAS_LIMIT, id="fusaka-default"),
]


@pytest.mark.parametrize(("base", "gas", "validation", "limit"), CALL_GAS)
def test_call_gas_around_the_cap(base: str, gas: int | None, validation: bool, limit: int) -> None:
    """A call runs with the gas that it names, else its default, before Amsterdam."""
    (block,) = _gas_call(base, gas, validation=validation)["result"]
    time = int(block["timestamp"], 16)
    assert (time < OSAKA_TIME) if base == PRAGUE_BASE else (OSAKA_TIME <= time < AMSTERDAM_TIME)
    (call,) = block["calls"]
    # GAS reads the gas limit of the call minus 21000 for the call and 2 for itself.
    assert int(call["returnData"], 16) == limit - 21_000 - 2


def test_fusaka_gas_above_cap_with_validation() -> None:
    """With validation, a BPO1 call that names more gas than 2^24 gets code -32602."""
    # The source gives this rule no code, so EthLib reads it as invalid parameters.
    assert _gas_call(FUSAKA_BASE, TX_GAS_CAP + 1, validation=True)["error"] == {
        "code": -32602,
        "message": (
            f"Invalid params: gas limit {TX_GAS_CAP + 1} is above the limit of a transaction"
        ),
    }


def test_fee_recipient_defaults() -> None:
    """A block takes the fee recipient of the block before it, the base block for the first one."""
    # The base block is the genesis block alone, with a fee recipient that is not zero.
    chain = replay_chain()
    genesis = genesis_block(chain.config, bytes.fromhex("c5" * 20))
    head = block_hash(genesis)
    base = dataclasses.replace(chain, blocks=(genesis,), forkchoice=(head, head, head))
    override = "0x" + "c6" * 20
    # Blocks 2 and 3 are gap blocks before block 4, which sets the fee recipient.
    overrides = {"number": "0x4", "feeRecipient": override}
    payload = {"blockStateCalls": [{}, {"blockOverrides": overrides}, {}]}
    (text,) = base.serve([_request(payload)])
    assert text is not None
    miners = [block["miner"] for block in json.loads(text)["result"]]
    assert miners == ["0x" + "c5" * 20] * 3 + [override] * 2


def test_base_block_is_latest_by_default() -> None:
    """Without a base block, the request runs on the head, as with the tag latest."""
    payload = {"blockStateCalls": [{"blockOverrides": {"number": hex(HEAD_NUMBER)}}]}
    requests = [
        _request(payload),
        _request(payload, "latest"),
        _request(payload, hex(HEAD_NUMBER - 1)),
    ]
    assert _answer_codes(requests) == [-38020, -38020, RESULT]


def test_equal_times_message() -> None:
    """Two blocks with the time 612 get -38021 with the message that the source lists."""
    blocks = [{"blockOverrides": {"time": hex(612)}}, {"blockOverrides": {"time": hex(612)}}]
    (text,) = replay_chain().serve([_request({"blockStateCalls": blocks})])
    assert text is not None
    assert json.loads(text)["error"] == {
        "code": -38021,
        "message": "Block timestamp in sequence did not increase: 612 <= 612",
    }


def test_default_time_above_uint64_message() -> None:
    """A default time of 2^64 or more gets -38021, with the time and the bound in the message."""
    blocks = [{"blockOverrides": {"time": hex(2**64 - 1)}}, {}]
    (text,) = replay_chain().serve([_request({"blockStateCalls": blocks})])
    assert text is not None
    assert json.loads(text)["error"] == {
        "code": -38021,
        "message": f"Block timestamp in sequence did not increase: {2**64 + 11} >= {2**64}",
    }


def test_gap_time_at_uint64_bound() -> None:
    """A gap block at the time 2^64 - 2 runs, and a gap block that would reach 2^64 gets -38021."""
    # The notes of the method reject a gap block whose time passes 2^64 - 1, with -38021.
    # The first block takes the number after the head, and the second skips one number.
    # A first block at 2^64 - 14 puts the gap block 12 seconds later, at 2^64 - 2.
    # A gap block needs a later block, so 2^64 - 2 is the latest time that it can take.
    # A first block at 2^64 - 12 puts the gap block at 2^64, which no 64-bit time holds.
    # The next block then cannot be later either, which the order of times answers with -38021 too.
    limit = 2**64
    requests = [
        _request(
            {
                "blockStateCalls": [
                    {"blockOverrides": {"time": hex(first_time)}},
                    {"blockOverrides": {"number": hex(HEAD_NUMBER + 3), "time": hex(limit - 1)}},
                ]
            }
        )
        for first_time in (limit - 14, limit - 12)
    ]
    valid, invalid = replay_chain().serve(requests)
    assert valid is not None and invalid is not None
    result = json.loads(valid)["result"]
    assert [int(block["number"], 16) for block in result] == [
        HEAD_NUMBER + 1,
        HEAD_NUMBER + 2,
        HEAD_NUMBER + 3,
    ]
    assert [int(block["timestamp"], 16) for block in result] == [limit - 14, limit - 2, limit - 1]
    # The source lists the code and this message, and EthLib appends the two times that it compares.
    error = json.loads(invalid)["error"]
    assert error["code"] == -38021
    assert error["message"].startswith("Block timestamp in sequence did not increase")


# A call of each kind with a large nonce, and the error that the request gets.
# The schema of a call types the nonce `uint64`, so a nonce of 2^64 is an invalid parameter.
# A nonce of 2^64 - 1 reaches the rule of EIP-2681, which simulation answers as an internal error.
LARGE_NONCES = [
    pytest.param(
        4,
        2**64,
        {"code": -32602, "message": "Invalid params: nonce: above 2^64"},
        id="set-code-2^64",
    ),
    pytest.param(
        4,
        2**64 - 1,
        {
            "code": -32603,
            "message": "Internal error: the nonce 18446744073709551615 is at least 2^64 - 1",
        },
        id="set-code-2^64-1",
    ),
    pytest.param(
        2,
        2**64,
        {"code": -32602, "message": "Invalid params: nonce: above 2^64"},
        id="fee-market-2^64",
    ),
]


@pytest.mark.parametrize(("kind", "nonce", "error"), LARGE_NONCES)
def test_large_call_nonce(kind: int, nonce: int, error: dict[str, Any]) -> None:
    """A call that gives a nonce of 2^64 - 1 or more fails, as its schema or EIP-2681 asks."""
    call: dict[str, Any] = {"type": hex(kind), "to": ADDRESS, "nonce": hex(nonce)}
    if kind == 4:
        call["authorizationList"] = []
    (text,) = replay_chain().serve([_request({"blockStateCalls": [{"calls": [call]}]})])
    assert text is not None
    assert json.loads(text)["error"] == error


# Each number of a call with the bound of its type in the schema `GenericCallTransaction`.
# https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/schemas/execute.yaml#L242-L318
CALL_NUMBER_BOUNDS = [
    ("gas", 64),
    ("value", 256),
    ("gasPrice", 256),
    ("maxPriorityFeePerGas", 256),
    ("maxFeePerGas", 256),
    ("maxFeePerBlobGas", 256),
]


@pytest.mark.parametrize(("field", "bits"), CALL_NUMBER_BOUNDS)
def test_call_number_above_its_type(field: str, bits: int) -> None:
    """A number of a call at the bound of its type in the schema is an invalid parameter."""
    call = {"to": ADDRESS, field: hex(2**bits)}
    (text,) = replay_chain().serve([_request({"blockStateCalls": [{"calls": [call]}]})])
    assert text is not None
    assert json.loads(text)["error"] == {
        "code": -32602,
        "message": f"Invalid params: {field}: above 2^{bits}",
    }


# Keys that `GenericCallTransaction` does not name: `data`, an alias of the input elsewhere, is one.
@pytest.mark.parametrize("key", ["unknownField", "data", "chainId", "blobs"])
def test_call_ignores_a_field_outside_the_schema(key: str) -> None:
    """The schema of a call allows other fields, so a call with one gets the answer without it."""
    call = {"to": ADDRESS}
    plain = _request({"blockStateCalls": [{"calls": [call]}]})
    extra = _request({"blockStateCalls": [{"calls": [{**call, key: "0x1234"}]}]})
    answers = answers_of([plain, extra])
    assert "result" in answers[plain]
    assert answers[extra] == answers[plain]


@pytest.mark.parametrize(
    ("validation", "second_nonce"), [(True, None), (False, None), (False, "0x0")]
)
@pytest.mark.parametrize("gap", [False, True], ids=["same-block", "after-gap"])
def test_simulate_sender_reaches_nonce_limit(
    validation: bool, second_nonce: str | None, gap: bool
) -> None:
    """Once the sender reaches 2^64 - 1, its next call ends the simulation with an error."""
    # Both calls omit the sender, so they use the zero address.
    # The notes of the method state the nonce limit:
    # https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/docs-api/docs/ethsimulatev1-notes.mdx#nonce-limit
    limit = 2**64 - 1
    sender = "0x" + "00" * 20
    call = {"to": MOVED, "gas": "0x186a0"}

    # With validation off, an explicit zero isolates the sender limit from the transaction limit.
    next_call = call if second_nonce is None else {**call, "nonce": second_nonce}

    def request(nonce: int, *, second: bool = True) -> str:
        """Build one or two calls from the same sender with a given initial nonce."""
        calls = [call]
        blocks = [
            {
                "blockOverrides": {"baseFeePerGas": "0x0"},
                "stateOverrides": {sender: {"nonce": hex(nonce), "balance": hex(10**18)}},
                "calls": calls,
            }
        ]
        if second and gap:
            overrides = {"number": hex(HEAD_NUMBER + 3), "baseFeePerGas": "0x0"}
            blocks.append({"blockOverrides": overrides, "calls": [next_call]})
        elif second:
            calls.append(next_call)
        return _request(
            {"blockStateCalls": blocks, "validation": validation, "returnFullTransactions": True},
            "latest",
        )

    first = request(limit - 1, second=False)
    both = request(limit - 2)
    overflow = request(limit - 1)
    responses = answers_of([first, both, overflow])
    assert as_str(responses[first], "result", 0, "calls", 0, "status") == "0x1"
    assert as_str(responses[first], "result", 0, "transactions", 0, "nonce") == hex(limit - 1)
    blocks = as_list(responses[both], "result")
    assert [len(as_list(block, "calls")) for block in blocks] == ([1, 0, 1] if gap else [2])
    nonces = [as_str(tx, "nonce") for block in blocks for tx in as_list(block, "transactions")]
    assert nonces == [hex(limit - 2), second_nonce or hex(limit - 1)]
    assert "result" not in responses[overflow]
    # EthLib includes the sender's nonce in its message.
    assert str(limit) in as_str(responses[overflow], "error", "message")


def test_gap_block_times() -> None:
    """A gap block comes a block time after the block before, and the next block comes after it."""
    base = hex(HEAD_NUMBER - 1)
    (text,) = replay_chain().serve(
        [
            json.dumps(
                {
                    "jsonrpc": "2.0",
                    "id": 1,
                    "method": "eth_getBlockByNumber",
                    "params": [base, False],
                }
            )
        ]
    )
    assert text is not None
    time = int(as_str(parse(text), "result", "timestamp"), 16)
    # On block 59, block 61 leaves a gap of one block, 12 seconds after block 59.
    requests = []
    for offset in (12, 13):
        overrides = {"number": hex(HEAD_NUMBER + 1), "time": hex(time + offset)}
        payload = {"blockStateCalls": [{"blockOverrides": overrides}]}
        requests.append(_request(payload, base))
    assert _answer_codes(requests) == [-38021, RESULT]


# An account with a nonce, a balance, code and two slots, and the address of another account.
ADDRESS: Final = f"0x{0xC0:040x}"
OTHER: Final = f"0x{0xC1:040x}"
ALLOC: Final = {
    ADDRESS: {"nonce": 1, "balance": 5, "code": "0x6000", "storage": {"0x01": 7, "0x02": 8}},
    OTHER: {"balance": 3},
}


def _slot(key: int) -> str:
    """A storage key or value as the 32-byte hex string of the schema."""
    return f"0x{key:064x}"


def _root(alloc: Mapping[str, Mapping[str, Any]]) -> bytes:
    """The state root of an allocation."""
    return state_root(genesis_state(alloc))


def _with(**account: Any) -> dict[str, dict[str, Any]]:
    """The allocation with the account at the address changed."""
    return {**ALLOC, ADDRESS: {**ALLOC[ADDRESS], **account}}


OVERRIDES = [
    pytest.param({"balance": "0x9"}, _with(balance=9), id="balance"),
    pytest.param({"nonce": "0x4"}, _with(nonce=4), id="nonce"),
    pytest.param({"code": "0x6001"}, _with(code="0x6001"), id="code"),
    pytest.param(
        {"stateDiff": {_slot(2): _slot(9), _slot(3): _slot(4)}},
        _with(storage={"0x01": 7, "0x02": 9, "0x03": 4}),
        id="stateDiff-keeps-other-slots",
    ),
    pytest.param(
        {"state": {_slot(2): _slot(9)}}, _with(storage={"0x02": 9}), id="state-clears-other-slots"
    ),
    pytest.param({"state": {}}, _with(storage={}), id="state-empty"),
    pytest.param({"movePrecompileToAddress": f"0x{0xC2:040x}"}, ALLOC, id="move-changes-nothing"),
    pytest.param({}, ALLOC, id="empty"),
    pytest.param(
        {"nonce": "0x4", "balance": "0x9", "code": "0x6001", "stateDiff": {_slot(3): _slot(4)}},
        _with(nonce=4, balance=9, code="0x6001", storage={"0x01": 7, "0x02": 8, "0x03": 4}),
        id="every-field",
    ),
]


@pytest.mark.parametrize(("override", "after"), OVERRIDES)
def test_override(override: Mapping[str, Any], after: Mapping[str, Mapping[str, Any]]) -> None:
    """An override sets the fields that it gives, and keeps the others and the other account."""
    state = genesis_state(ALLOC)
    assert rpc.apply_overrides(state, {ADDRESS: override}) == _root(after)


def test_override_creates_account() -> None:
    """An override of an address without an account creates it, unless it only moves it."""
    state = genesis_state(ALLOC)
    absent = f"0x{0xC3:040x}"
    created = {**ALLOC, absent: {"nonce": 2}}
    assert rpc.apply_overrides(state, {absent: {"nonce": "0x2"}}) == _root(created)
    moved = {absent: {"movePrecompileToAddress": OTHER}}
    assert rpc.apply_overrides(state, moved) == _root(ALLOC)


# An address that has no account on the test chain.
ABSENT: Final = f"0x{0xC3:040x}"


def _absent_override(override: Mapping[str, Any]) -> tuple[str, str]:
    """The state root and the hash of a simulated block that overrides the absent account."""
    payload = {"blockStateCalls": [{"stateOverrides": {ABSENT: override}}]}
    (text,) = replay_chain().serve([_request(payload)])
    assert text is not None
    (block,) = json.loads(text)["result"]
    root, hash_ = block["stateRoot"], block["hash"]
    assert isinstance(root, str)
    assert isinstance(hash_, str)
    return root, hash_


@pytest.mark.parametrize("field", ["state", "stateDiff"])
def test_zero_slots_create_no_account(field: str) -> None:
    """An override of only zero slots at an address without an account leaves no account."""
    untouched = _absent_override({})
    # From Spurious Dragon, an override removes an account that it creates and leaves empty.
    assert _absent_override({"state": {}}) == untouched
    assert _absent_override({field: {_slot(1): _slot(0), _slot(2): _slot(0)}}) == untouched


REJECTED = [
    pytest.param(
        {ADDRESS: {"balance": "0x1", "bogusField": "0x1"}},
        "account override: unknown key bogusField",
        id="unknown-key",
    ),
    pytest.param(
        {ADDRESS: {"Balance": "0x1"}}, "account override: unknown key Balance", id="key-in-case"
    ),
    pytest.param(
        {ADDRESS: {"state": {}, "stateDiff": {}}},
        "account override: both state and stateDiff",
        id="state-and-stateDiff",
    ),
    pytest.param(
        {ADDRESS: {"state": {}, "stateDiff": None}},
        "account override: both state and stateDiff",
        id="state-and-null-stateDiff",
    ),
    pytest.param(
        {ADDRESS: {}, ADDRESS.upper().replace("0X", "0x"): {}},
        "stateOverrides: an address twice",
        id="address-twice",
    ),
    pytest.param(
        {
            ADDRESS: {
                "stateDiff": {
                    _slot(0xAB): _slot(1),
                    _slot(0xAB).upper().replace("0X", "0x"): _slot(2),
                }
            }
        },
        "stateDiff: a slot twice",
        id="slot-twice",
    ),
    pytest.param({ADDRESS: {"nonce": hex(2**64)}}, "nonce: above 2^64", id="nonce-above-uint64"),
    pytest.param([], "stateOverrides: not an object", id="not-an-object"),
    pytest.param({ADDRESS: 1}, "account override: not an object", id="account-not-an-object"),
    pytest.param({ADDRESS: {"state": []}}, "state: not an object", id="state-not-an-object"),
    pytest.param({ADDRESS: {"code": b"\x00"}}, "stateOverrides: not a JSON value", id="bytes"),
]


@pytest.mark.parametrize(("overrides", "reason"), REJECTED)
def test_rejected_override(overrides: object, reason: str) -> None:
    """An object outside the schema raises the code of invalid parameters, with its reason."""
    with raises(rpc.RpcError, reason) as error:
        rpc.apply_overrides(genesis_state(ALLOC), overrides)
    assert error.value.code == 32602


# The sender and the recipient of the example of "ETH transfer logs" in the notes of the method.
SENDER: Final = "0xc000000000000000000000000000000000000000"
RECIPIENT: Final = "0xc100000000000000000000000000000000000000"

# An account that the code of the recipient pays, without a balance in the genesis file.
THIRD: Final = "0xc200000000000000000000000000000000000000"

# The address of the logs that tracing adds before EIP-7708, and the system address of EIP-7708.
TRACE_ADDRESS: Final = "0x" + "ee" * 20
SYSTEM_ADDRESS: Final = "0x" + "ff" * 19 + "fe"

# The Keccak-256 hash of `Transfer(address,address,uint256)`, the first topic of a transfer log.
TRANSFER_TOPIC: Final = "0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef"

# The time at which the test chain activates Amsterdam, and a block before it.
AMSTERDAM_TIME: Final = json.loads((FIXTURES / "genesis.json").read_text())["config"][
    "amsterdamTime"
]
BEFORE_AMSTERDAM: Final = hex(50)

# The three accounts as topics: 32-byte words with zeros in front.
SENDER_TOPIC: Final = "0x000000000000000000000000c000000000000000000000000000000000000000"
RECIPIENT_TOPIC: Final = "0x000000000000000000000000c100000000000000000000000000000000000000"
THIRD_TOPIC: Final = "0x000000000000000000000000c200000000000000000000000000000000000000"

# The topics and the data of the transfer of 0x3e8 wei from the sender to the recipient.
TRANSFER: Final = (
    [TRANSFER_TOPIC, SENDER_TOPIC, RECIPIENT_TOPIC],
    "0x00000000000000000000000000000000000000000000000000000000000003e8",
)

# The topics and the data of the transfer of 0x1f4 wei from the recipient to the third account.
FORWARDED: Final = (
    [TRANSFER_TOPIC, RECIPIENT_TOPIC, THIRD_TOPIC],
    "0x00000000000000000000000000000000000000000000000000000000000001f4",
)

# PUSH1 0 four times, PUSH2 0x1f4, PUSH20 the third account, GAS, CALL, STOP.
FORWARD: Final = "0x60006000600060006101f473" + THIRD[2:] + "5af100"

# PUSH1 0, PUSH1 0, REVERT.
REVERT: Final = "0x60006000fd"


def _transfer_block(
    trace: bool,
    base: str,
    code: str | None = None,
    extra: Mapping[str, dict[str, str]] | None = None,
    calls: int = 1,
    *,
    recipient: str = RECIPIENT,
) -> dict[str, Any]:
    """The simulated block of transfers of 0x3e8 wei, with the code of the recipient if any."""
    overrides: dict[str, dict[str, str]] = {SENDER: {"balance": hex(10**18)}, **(extra or {})}
    if code is not None:
        overrides[RECIPIENT] = {"code": code}
    call = {"from": SENDER, "to": recipient, "value": "0x3e8"}
    payload = {
        "blockStateCalls": [{"stateOverrides": overrides, "calls": [call] * calls}],
        "traceTransfers": trace,
    }
    (text,) = replay_chain().serve([_request(payload, base)])
    assert text is not None
    (block,) = json.loads(text)["result"]
    return block


def _logs(call: Mapping[str, Any]) -> list[tuple[str, list[str], str, str]]:
    """The address, the topics, the data and the index of each log of a call result."""
    return [(log["address"], log["topics"], log["data"], log["logIndex"]) for log in call["logs"]]


def test_transfer_log_before_amsterdam() -> None:
    """Before Amsterdam, a traced transfer reports the log of the example of the notes."""
    block = _transfer_block(True, BEFORE_AMSTERDAM)
    (call,) = block["calls"]
    assert (call["status"], call["gasUsed"]) == ("0x1", "0x5208")
    assert _logs(call) == [(TRACE_ADDRESS, *TRANSFER, "0x0")]
    (log,) = call["logs"]
    assert (log["blockNumber"], log["blockHash"]) == (block["number"], block["hash"])
    assert (log["transactionIndex"], log["removed"]) == ("0x0", False)


def test_no_transfer_log_without_trace() -> None:
    """Without tracing, a transfer before Amsterdam reports no log."""
    (call,) = _transfer_block(False, BEFORE_AMSTERDAM)["calls"]
    assert call["status"] == "0x1"
    assert _logs(call) == []


def test_no_transfer_log_on_revert() -> None:
    """A transfer whose call reverts reports no log."""
    (call,) = _transfer_block(True, BEFORE_AMSTERDAM, REVERT)["calls"]
    assert call["status"] == "0x0"
    assert _logs(call) == []


def test_transfer_log_numbered_with_code_logs() -> None:
    """A transfer log is numbered with the logs of the code, in the order they are written."""
    # PUSH1 0, PUSH1 0, LOG0: a log with no topic and no data.
    (call,) = _transfer_block(True, BEFORE_AMSTERDAM, "0x60006000a0")["calls"]
    assert _logs(call) == [(TRACE_ADDRESS, *TRANSFER, "0x0"), (RECIPIENT, [], "0x", "0x1")]


def test_transfer_log_of_inner_call() -> None:
    """A CALL with value inside the code logs its transfer after the transfer of the call."""
    (call,) = _transfer_block(True, BEFORE_AMSTERDAM, FORWARD)["calls"]
    assert call["status"] == "0x1"
    assert _logs(call) == [(TRACE_ADDRESS, *TRANSFER, "0x0"), (TRACE_ADDRESS, *FORWARDED, "0x1")]


def test_no_transfer_log_of_reverted_inner_call() -> None:
    """The transfer of an inner call that reverts is not logged; the outer transfer is."""
    block = _transfer_block(True, BEFORE_AMSTERDAM, FORWARD, {THIRD: {"code": REVERT}})
    (call,) = block["calls"]
    assert call["status"] == "0x1"
    assert _logs(call) == [(TRACE_ADDRESS, *TRANSFER, "0x0")]


def test_transfer_log_of_selfdestruct() -> None:
    """A SELFDESTRUCT that sends the balance of the code logs that transfer."""
    # PUSH20 the third account, SELFDESTRUCT: the recipient sends the 0x3e8 wei it received.
    (call,) = _transfer_block(True, BEFORE_AMSTERDAM, "0x73" + THIRD[2:] + "ff")["calls"]
    sent = ([TRANSFER_TOPIC, RECIPIENT_TOPIC, THIRD_TOPIC], TRANSFER[1])
    assert _logs(call) == [(TRACE_ADDRESS, *TRANSFER, "0x0"), (TRACE_ADDRESS, *sent, "0x1")]


def test_transfer_log_to_itself_before_amsterdam() -> None:
    """Before Amsterdam, a traced transfer from an account to itself is logged too."""
    (call,) = _transfer_block(True, BEFORE_AMSTERDAM, recipient=SENDER)["calls"]
    assert call["status"] == "0x1"
    to_itself = ([TRANSFER_TOPIC, SENDER_TOPIC, SENDER_TOPIC], TRANSFER[1])
    assert _logs(call) == [(TRACE_ADDRESS, *to_itself, "0x0")]


def test_no_transfer_log_to_itself_from_amsterdam() -> None:
    """From Amsterdam, EIP-7708 logs no transfer from an account to itself."""
    (call,) = _transfer_block(True, hex(HEAD_NUMBER), recipient=SENDER)["calls"]
    assert call["status"] == "0x1"
    assert _logs(call) == []


def test_transfer_log_of_inner_call_to_itself() -> None:
    """A CALL with value from the code to its own account logs that transfer."""
    # CALLVALUE, PUSH2 0x3e8, EQ, PUSH1 9, JUMPI, STOP, JUMPDEST: only the first frame goes on.
    # Then PUSH1 0 four times, PUSH2 0x1f4, PUSH20 the recipient, GAS, CALL, STOP.
    code = "0x346103e814600957005b60006000600060006101f473" + RECIPIENT[2:] + "5af100"
    (call,) = _transfer_block(True, BEFORE_AMSTERDAM, code)["calls"]
    assert call["status"] == "0x1"
    to_itself = ([TRANSFER_TOPIC, RECIPIENT_TOPIC, RECIPIENT_TOPIC], FORWARDED[1])
    assert _logs(call) == [(TRACE_ADDRESS, *TRANSFER, "0x0"), (TRACE_ADDRESS, *to_itself, "0x1")]


def test_no_transfer_log_of_callcode() -> None:
    """A CALLCODE with value keeps the value at the current account, and logs no transfer."""
    # PUSH1 0 four times, PUSH2 0x1f4, PUSH20 the third account, GAS, CALLCODE, STOP.
    code = "0x60006000600060006101f473" + THIRD[2:] + "5af200"
    (call,) = _transfer_block(True, BEFORE_AMSTERDAM, code)["calls"]
    assert call["status"] == "0x1"
    assert _logs(call) == [(TRACE_ADDRESS, *TRANSFER, "0x0")]


def test_no_transfer_log_of_delegatecall() -> None:
    """A DELEGATECALL moves no value, so it logs no transfer."""
    # PUSH1 0 four times, PUSH20 the third account, GAS, DELEGATECALL, STOP.
    code = "0x6000600060006000" + "73" + THIRD[2:] + "5af400"
    (call,) = _transfer_block(True, BEFORE_AMSTERDAM, code)["calls"]
    assert call["status"] == "0x1"
    assert _logs(call) == [(TRACE_ADDRESS, *TRANSFER, "0x0")]


def test_no_transfer_log_of_selfdestruct_without_balance() -> None:
    """A SELFDESTRUCT of an account that holds no ether logs no transfer."""
    # PUSH1 0 five times, PUSH20 the third account, GAS, CALL, STOP: a call without value.
    code = "0x6000600060006000600073" + THIRD[2:] + "5af100"
    # PUSH20 the third account, SELFDESTRUCT: the third account names itself, with 0 wei.
    destruct = {THIRD: {"code": "0x73" + THIRD[2:] + "ff"}}
    (call,) = _transfer_block(True, BEFORE_AMSTERDAM, code, destruct)["calls"]
    assert call["status"] == "0x1"
    assert _logs(call) == [(TRACE_ADDRESS, *TRANSFER, "0x0")]


def test_transfer_log_of_selfdestruct_to_itself() -> None:
    """A SELFDESTRUCT whose beneficiary is its own account logs that transfer."""
    # PUSH20 the recipient, SELFDESTRUCT: the recipient names itself for the 0x3e8 wei it holds.
    (call,) = _transfer_block(True, BEFORE_AMSTERDAM, "0x73" + RECIPIENT[2:] + "ff")["calls"]
    assert call["status"] == "0x1"
    to_itself = ([TRANSFER_TOPIC, RECIPIENT_TOPIC, RECIPIENT_TOPIC], TRANSFER[1])
    assert _logs(call) == [(TRACE_ADDRESS, *TRANSFER, "0x0"), (TRACE_ADDRESS, *to_itself, "0x1")]


def test_transfer_log_index_continues_across_calls() -> None:
    """The second call of a block numbers its transfer log after the log of the first call."""
    first, second = _transfer_block(True, BEFORE_AMSTERDAM, calls=2)["calls"]
    assert _logs(first) == [(TRACE_ADDRESS, *TRANSFER, "0x0")]
    assert _logs(second) == [(TRACE_ADDRESS, *TRANSFER, "0x1")]
    assert second["logs"][0]["transactionIndex"] == "0x1"


def test_header_does_not_depend_on_trace() -> None:
    """The header of a simulated block, with its bloom, is the same with tracing or without."""
    blocks = [_transfer_block(trace, BEFORE_AMSTERDAM) for trace in (False, True)]
    headers = [{key: value for key, value in block.items() if key != "calls"} for block in blocks]
    assert headers[0] == headers[1]
    assert int(headers[0]["logsBloom"], 16) == 0


def test_trace_changes_nothing_from_amsterdam() -> None:
    """From Amsterdam, the protocol logs the transfer itself, so tracing changes nothing."""
    blocks = [_transfer_block(trace, hex(HEAD_NUMBER)) for trace in (False, True)]
    assert blocks[0] == blocks[1]
    assert int(blocks[0]["logsBloom"], 16) != 0
    (call,) = blocks[0]["calls"]
    assert _logs(call) == [(SYSTEM_ADDRESS, *TRANSFER, "0x0")]


def test_transfer_logs_across_amsterdam() -> None:
    """One simulation logs through tracing just before Amsterdam and through EIP-7708 from it."""
    call = {"from": SENDER, "to": RECIPIENT, "value": "0x3e8"}
    payload = {
        "blockStateCalls": [
            {
                "blockOverrides": {"time": hex(AMSTERDAM_TIME - 1)},
                "stateOverrides": {SENDER: {"balance": hex(10**18)}},
                "calls": [call],
            },
            {"blockOverrides": {"time": hex(AMSTERDAM_TIME)}, "calls": [call]},
        ],
        "traceTransfers": True,
    }
    (text,) = replay_chain().serve([_request(payload, BEFORE_AMSTERDAM)])
    assert text is not None
    before, after = json.loads(text)["result"]
    assert [_logs(c) for c in before["calls"]] == [[(TRACE_ADDRESS, *TRANSFER, "0x0")]]
    assert [_logs(c) for c in after["calls"]] == [[(SYSTEM_ADDRESS, *TRANSFER, "0x0")]]


# The fields of a header object from Amsterdam, in the order of its RLP list, the slot last.
HEADER_FIELDS: Final = (
    "parentHash",
    "sha3Uncles",
    "miner",
    "stateRoot",
    "transactionsRoot",
    "receiptsRoot",
    "logsBloom",
    "difficulty",
    "number",
    "gasLimit",
    "gasUsed",
    "timestamp",
    "extraData",
    "mixHash",
    "nonce",
    "baseFeePerGas",
    "withdrawalsRoot",
    "blobGasUsed",
    "excessBlobGas",
    "parentBeaconBlockRoot",
    "requestsHash",
    "blockAccessListHash",
    "slotNumber",
)

# The fields of a header object that are quantities, written without leading zero bytes in RLP.
QUANTITIES: Final = {
    "difficulty",
    "number",
    "gasLimit",
    "gasUsed",
    "timestamp",
    "baseFeePerGas",
    "blobGasUsed",
    "excessBlobGas",
    "slotNumber",
}

# NUMBER, PUSH1 1, SWAP1, SUB, BLOCKHASH, then return the word: the hash of the parent.
PARENT_HASH_CODE: Final = "0x4360019003405f5260205ff3"


def _header_hash(block: Mapping[str, Any]) -> str:
    """The Keccak-256 hash of the RLP list of the header fields that the block object holds."""
    fields = [
        scalar(block[name]) if name in QUANTITIES else bytes.fromhex(block[name][2:])
        for name in HEADER_FIELDS
        if name in block
    ]
    return "0x" + keccak256(rlp.encode(fields)).hex()


def _slot_blocks(base: int) -> list[dict[str, Any]]:
    """Two simulated blocks at Amsterdam after block `base`, the second reading the first's hash."""
    # Block `n` of the test chain is at the time `10 n`, so these times follow the base.
    time = max(10 * base + 10, AMSTERDAM_TIME)
    calls = [{"from": CALLER, "to": MOVED}]
    blocks = [
        {"blockOverrides": {"time": hex(time)}},
        {
            "blockOverrides": {"time": hex(time + 10)},
            "stateOverrides": {MOVED: {"code": PARENT_HASH_CODE}},
            "calls": calls,
        },
    ]
    (text,) = replay_chain().serve([_request({"blockStateCalls": blocks}, hex(base))])
    assert text is not None
    return [as_object(block) for block in as_list(parse(text), "result")]


def test_no_slot_after_a_base_without_one() -> None:
    """After a base before Amsterdam, the blocks omit slotNumber, and their hash leaves it out."""
    # The base block 56 is at the time 560, before Amsterdam at 570, so it has no slot.
    first, second = _slot_blocks(56)
    assert "slotNumber" not in first
    assert "slotNumber" not in second
    assert "blockAccessListHash" in first
    # The hash is that of the RLP list of the other fields.
    assert first["hash"] == _header_hash(first)
    assert second["hash"] == _header_hash(second)
    # The second block links to the first, and BLOCKHASH reads that same hash.
    assert second["parentHash"] == first["hash"]
    assert second["calls"][0]["returnData"] == first["hash"]


# SLOTNUM, PUSH0, MSTORE, PUSH1 32, PUSH0, RETURN: the slot of the block as a word.
SLOT_CODE: Final = "0x4b5f5260205ff3"


def test_slotnum_reads_zero_without_a_slot() -> None:
    """After a base before Amsterdam, SLOTNUM reads 0 in every block, not a count of blocks."""
    # The base block 56 is at the time 560, before Amsterdam at 570, so it has no slot.
    calls = [{"from": CALLER, "to": MOVED}]
    blocks: list[dict[str, Any]] = [
        {
            "blockOverrides": {"time": hex(AMSTERDAM_TIME)},
            "stateOverrides": {MOVED: {"code": SLOT_CODE}},
        },
        {"blockOverrides": {"time": hex(AMSTERDAM_TIME + 10)}, "calls": calls},
        {"blockOverrides": {"time": hex(AMSTERDAM_TIME + 20)}, "calls": calls},
    ]
    (text,) = replay_chain().serve([_request({"blockStateCalls": blocks}, hex(56))])
    assert text is not None
    _, second, third = (as_object(block) for block in as_list(parse(text), "result"))
    for block in (second, third):
        assert "slotNumber" not in block
        assert as_str(block, "calls", 0, "returnData") == f"0x{0:064x}"


def test_slot_after_a_base_with_one() -> None:
    """After a base from Amsterdam, each block takes the slot after that of its parent."""
    request = {
        "jsonrpc": "2.0",
        "id": 1,
        "method": "eth_getBlockByNumber",
        "params": ["0x39", False],
    }
    (text,) = replay_chain().serve([json.dumps(request)])
    assert text is not None
    base = as_object(parse(text), "result")
    first, second = _slot_blocks(57)
    assert int(first["slotNumber"], 16) == int(as_str(base, "slotNumber"), 16) + 1
    assert int(second["slotNumber"], 16) == int(first["slotNumber"], 16) + 1
    assert first["hash"] == _header_hash(first)
    assert second["parentHash"] == first["hash"]
    assert second["calls"][0]["returnData"] == first["hash"]
