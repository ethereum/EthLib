"""The fee methods `eth_feeHistory`, `eth_baseFee` and `eth_blobBaseFee` on the test chain."""

import json
import math
from typing import Any, Final

import pytest

import json_values
from ethlib import engine
from ethlib.cryptography.keccak import keccak256
from ethlib.cryptography.secp256k1 import address, sign
from ethlib.serialization import rlp
from ethlib.serialization.rlp import Item
from rlp_items import as_int, as_list

from .chain import (
    FIXTURES,
    ReplayChain,
    answers_of,
    block_hash,
    genesis_state,
    read_fixture,
    replay_chain,
    request_text,
    scalar,
    synthetic_genesis,
    with_detail,
)

GENESIS: Final = json_values.as_object(json_values.load(FIXTURES / "genesis.json"), "config")

# The number of the London block of the test chain.
LONDON: Final[int] = json_values.as_int(GENESIS, "londonBlock")

# The time from which each blob schedule of the chain holds, by its name in the configuration.
BLOB_SCHEDULE_TIMES: Final = {
    name: json_values.as_int(GENESIS, f"{name}Time")
    for name in json_values.as_object(GENESIS, "blobSchedule")
}

# The blob gas of one blob, from EIP-4844.
GAS_PER_BLOB: Final = 2**17


def _head() -> int:
    return len(replay_chain().blocks) - 1


def _block(number: int) -> list[Item]:
    _, raw = replay_chain().blocks[number]
    return as_list(rlp.decode(raw))


def _header(number: int) -> tuple[int, int, int]:
    """The gas limit, the gas used and the base fee of a block, 0 before London."""
    header = as_list(_block(number)[0])
    # The base fee is the sixteenth field of the header, from London on.
    base_fee = as_int(header[15]) if number >= LONDON else 0
    return as_int(header[9]), as_int(header[10]), base_fee


def _blob_schedule_at(timestamp: int) -> dict[str, int] | None:
    """The blob schedule of the chain at a time, or None before Cancun."""
    reached = [name for name, time in BLOB_SCHEDULE_TIMES.items() if time <= timestamp]
    if not reached:
        return None
    name = max(reached, key=BLOB_SCHEDULE_TIMES.__getitem__)
    blob_schedule = json_values.as_object(GENESIS, "blobSchedule", name)
    return {field: json_values.as_int(value) for field, value in blob_schedule.items()}


def _fake_exponential(factor: int, numerator: int, denominator: int) -> int:
    """The approximation of `factor * e ** (numerator / denominator)` of EIP-4844."""
    i, output, accumulator = 1, 0, factor * denominator
    while accumulator > 0:
        output += accumulator
        accumulator = accumulator * numerator // (denominator * i)
        i += 1
    return output // denominator


def _blob_fields(number: int) -> tuple[int, float]:
    """The base fee per blob gas of a block and its blob gas ratio, both 0 before Cancun."""
    header = as_list(_block(number)[0])
    blob_schedule = _blob_schedule_at(as_int(header[11]))
    if blob_schedule is None:
        return 0, 0
    # From Cancun, the blob gas used and the excess blob gas are fields 17 and 18 of the header.
    fee = _fake_exponential(1, as_int(header[18]), blob_schedule["baseFeeUpdateFraction"])
    return fee, as_int(header[17]) / (blob_schedule["max"] * GAS_PER_BLOB)


def _tips(number: int) -> list[int]:
    """The tip per gas of each transaction of a block, from its decoded transactions."""
    base_fee = _header(number)[2]
    tips = []
    for item in as_list(_block(number)[1]):
        # A legacy transaction is a list, and its gas price is its second field.
        if isinstance(item, list):
            tips.append(as_int(item[1]) - base_fee)
            continue
        fields = as_list(rlp.decode(item[1:]))
        if item[0] == 1:
            tips.append(as_int(fields[2]) - base_fee)
        else:
            priority, cap = as_int(fields[2]), as_int(fields[3])
            tips.append(min(priority, cap - base_fee))
    return tips


def _next_base_fee(gas_limit: int, gas_used: int, base_fee: int) -> int:
    """The base fee of a child of a London block, as EIP-1559 computes it."""
    target = gas_limit // 2
    if gas_used == target:
        return base_fee
    if gas_used > target:
        return base_fee + max(base_fee * (gas_used - target) // target // 8, 1)
    return base_fee - base_fee * (target - gas_used) // target // 8


def _serve_text(method: str, params: list[object]) -> str:
    (response,) = replay_chain().serve([request_text(method, params)])
    assert response is not None
    return response


def _serve(method: str, params: list[object]) -> dict[str, Any]:
    return json.loads(_serve_text(method, params))


def _result(method: str, params: list[object]) -> Any:
    return _result_of(_serve(method, params))


def _result_of(answer: dict[str, Any]) -> Any:
    assert set(answer) == {"jsonrpc", "id", "result"}
    return answer["result"]


@pytest.fixture(scope="module")
def answers() -> dict[str, dict[str, Any]]:
    """The response of the chain to each request of the parametrized tests, by its text."""
    # Each call of `serve` replays the whole chain, so one call answers them all.
    return answers_of(
        [
            *(
                request_text("eth_feeHistory", ["0x1", hex(number), []])
                for number in NEXT_BASE_FEE_BLOCKS
            ),
            *(request_text("eth_feeHistory", _first_value(case)) for case in RANGES),
            *(
                request_text("eth_feeHistory", ["0x1", "latest", percentiles])
                for percentiles in ACCEPTED
            ),
            *(request_text("eth_feeHistory", _first_value(case)) for case in FAILURES),
        ]
    )


def _first_value(case: pytest.ParameterSet) -> list[object]:
    """The parameters of a request, which each case of `RANGES` and `FAILURES` gives first."""
    params = case.values[0]
    assert isinstance(params, list)
    return list[object](params)


def test_fee_history_fixture() -> None:
    """The fee history fixture gets the values of block 27 and its child, and its checks pass."""
    fixture = read_fixture(FIXTURES / "eth_feeHistory/fee-history.io")
    (exchange,) = fixture.exchanges
    (response,) = replay_chain().serve([exchange.request])
    assert response is not None
    got = json.loads(response)["result"]
    # The fixture is marked speconly, so the expected values come from block 27 and EIP-1559.
    gas_limit, gas_used, base_fee = _header(LONDON)
    assert (gas_limit, gas_used, base_fee) == (200_000_000, 261_514, 10**9)
    (tip,) = set(_tips(LONDON))
    assert got == {
        "oldestBlock": hex(LONDON),
        "baseFeePerGas": [hex(base_fee), hex(_next_base_fee(gas_limit, gas_used, base_fee))],
        "baseFeePerBlobGas": ["0x0", "0x0"],
        "gasUsedRatio": [0.00130757],
        "blobGasUsedRatio": [0],
        "reward": [[hex(tip), hex(tip)]],
    }
    assert got["baseFeePerGas"] == ["0x3b9aca00", "0x342c6dad"]
    # The validation script of the fixture asks for one reward list, whose first tip is 1.
    assert len(got["reward"]) == 1
    assert got["reward"][0][0] == "0x1"


def test_base_fee_fixture() -> None:
    """The fixture of `eth_baseFee` gets the base fee that the head gives to its child."""
    fixture = read_fixture(FIXTURES / "eth_baseFee/get-current-basefee.io")
    (exchange,) = fixture.exchanges
    (response,) = replay_chain().serve([exchange.request])
    assert response is not None
    assert json.loads(response) == exchange.response
    assert exchange.response["result"] == hex(_next_base_fee(*_header(_head())))


def test_whole_history() -> None:
    """The history of the whole chain has the fees and ratios of each block, then the next fees."""
    head = _head()
    got = _result("eth_feeHistory", [hex(head + 1), "latest", []])
    assert got["oldestBlock"] == "0x0"
    assert "reward" not in got
    headers = [_header(number) for number in range(head + 1)]
    next_fee = hex(_next_base_fee(*headers[-1]))
    assert got["baseFeePerGas"] == [*(hex(fee) for _, _, fee in headers), next_fee]
    # Each gas ratio is exact here: it has at most 18 decimal places.
    assert got["gasUsedRatio"] == [used / limit for limit, used, _ in headers]
    blobs = [_blob_fields(number) for number in range(head + 1)]
    # The head is in a blob schedule, so its child has a blob base fee too.
    assert got["baseFeePerBlobGas"][:-1] == [hex(fee) for fee, _ in blobs]
    assert len(got["blobGasUsedRatio"]) == len(blobs)
    for ratio, (_, expected) in zip(got["blobGasUsedRatio"], blobs, strict=True):
        assert math.isclose(ratio, expected, rel_tol=1e-15)
    # The chain has blocks with one blob in four blob schedules, so each maximum is used.
    assert sum(1 for _, ratio in blobs if ratio) == 6


def test_ratio_digits() -> None:
    """A ratio is written with 18 decimal places, rounded down."""
    # Block 42 carries one blob under the Cancun blob schedule, whose most is six blobs.
    text = _serve_text("eth_feeHistory", ["0x1", "0x2a", []])
    assert '"blobGasUsedRatio":[0.166666666666666666]' in text


# Each block from London whose child is in the chain: the head of the test chain is block 60.
NEXT_BASE_FEE_BLOCKS: Final = range(LONDON, 60)


@pytest.mark.parametrize("number", NEXT_BASE_FEE_BLOCKS)
def test_next_base_fee(number: int, answers: dict[str, dict[str, Any]]) -> None:
    """The base fee that a history derives for the next block is the one in its header."""
    got = _result_of(answers[request_text("eth_feeHistory", ["0x1", hex(number), []])])
    assert got["baseFeePerGas"] == [hex(_header(number)[2]), hex(_header(number + 1)[2])]


def test_next_base_fee_before_london() -> None:
    """A block before London has no base fee, and the next block gets the initial one at London."""
    assert _result("eth_feeHistory", ["0x1", hex(LONDON - 2), []])["baseFeePerGas"] == [
        "0x0",
        "0x0",
    ]
    assert _result("eth_feeHistory", ["0x1", hex(LONDON - 1), []])["baseFeePerGas"] == [
        "0x0",
        hex(10**9),
    ]


def test_next_blob_base_fee_before_cancun() -> None:
    """The next block takes the fork at the newest block's time, so a later Cancun is not seen."""
    # Block 41 is the last before Cancun, and block 42 has a blob base fee of 1.
    got = _result("eth_feeHistory", ["0x1", "0x29", []])
    assert got["baseFeePerBlobGas"] == ["0x0", "0x0"]
    assert _blob_fields(42)[0] == 1


def test_rewards() -> None:
    """Each reward is a tip of the block, and the rewards do not decrease along the percentiles."""
    percentiles = [0, 2.5, 10, 50, 99.5, 100]
    got = _result("eth_feeHistory", [hex(_head() + 1), "latest", percentiles])
    for number, rewards in enumerate(got["reward"]):
        tips = _tips(number)
        assert len(rewards) == len(percentiles)
        values = [int(reward, 16) for reward in rewards]
        # An empty block has rewards of 0; the genesis block is one.
        if tips:
            assert set(values) <= set(tips)
        else:
            assert values == [0] * len(percentiles)
        assert values == sorted(values)
    assert _tips(0) == []


def _fee_transaction(key: bytes, nonce: int, tip: int, gas_limit: int, data: bytes) -> bytes:
    """A signed type 2 transaction on chain 1."""
    # The fields of a type 2 transaction, EIP-1559, Specification.
    # The fee cap of 2 gwei covers the base fee plus either tip.
    fields: list[Item] = [
        scalar(1),
        scalar(nonce),
        scalar(tip),
        scalar(2 * 10**9),
        scalar(gas_limit),
        b"\x11" * 20,
        b"",
        data,
        [],
    ]
    signature = sign(key, keccak256(b"\x02" + rlp.encode(fields)))
    r, s, parity = signature[:32], signature[32:64], signature[64]
    return b"\x02" + rlp.encode(fields + [scalar(parity), r.lstrip(b"\0"), s.lstrip(b"\0")])


def _two_tip_chain(
    high_limit: int, low_limit: int, *, data: bytes = b"", code: str = "0x"
) -> ReplayChain:
    """One block with the higher tip first, so the order of the answer comes from the sort."""
    # The pinned execution-apis chain has only one effective tip, so build a block with two.
    key = bytes(31) + b"\x01"
    state = genesis_state({address(key).hex(): {"balance": 10**18}, "11" * 20: {"code": code}})
    config = {
        "chainId": 1,
        "depositContractAddress": "0x" + "00" * 20,
        "activations": [["paris", "block", 0]],
    }
    genesis = synthetic_genesis("paris", state)
    header = rlp.encode(as_list(rlp.decode(genesis), 0))
    block, _, _, _ = engine.build_payload(
        config,
        state,
        [("paris", header, [])],
        "engine_forkchoiceUpdatedV1",
        {
            "timestamp": "0x65",
            "prevRandao": "0x" + "00" * 32,
            "suggestedFeeRecipient": "0x" + "00" * 20,
        },
        fee_recipient=bytes(20),
        extra_data=b"",
        target_gas_limit=30_000_000,
        transactions=[
            _fee_transaction(key, 0, 9, high_limit, data),
            _fee_transaction(key, 1, 1, low_limit, b""),
        ],
    )
    head = ("paris", block)
    return ReplayChain(
        config=config,
        state=state,
        blocks=(("paris", genesis), head),
        forkchoice=(block_hash(head), bytes(32), bytes(32)),
        network_id=1,
    )


# See execution-apis, src/eth/fee_market.yaml lines 79-88, at the pin in fixtures/README.md.
def test_rewards_weighted_by_gas_used() -> None:
    """The lower tip covers the first 21000 gas, including thresholds truncated to 21000."""
    # EIP-1559, Specification: the intrinsic gas is 21000 plus 16 per nonzero data byte.
    # Every data byte here is nonzero.
    # The recipient has no code and there is no access list, so only intrinsic gas is spent.
    # Paris has no calldata floor, so the first transaction uses 21000 + 16 * 2625 = 63000 gas.
    # The second uses 21000 gas, and both gas limits are 63000.
    chain = _two_tip_chain(63_000, 63_000, data=b"\x01" * 2625)
    # Of 84000 gas, 25.0001 percent gives 21000.084 and 25.002 percent gives 21001.68.
    percentiles = [0, 25, 25.0001, 25.002, 50, 100]
    (reply,) = chain.serve([request_text("eth_feeHistory", ["0x1", "latest", percentiles])])
    assert reply is not None
    rewards = json_values.as_list(json_values.parse(reply), "result", "reward")
    assert rewards == [["0x1", "0x1", "0x1", "0x9", "0x9", "0x9"]]


@pytest.mark.parametrize(
    ("total", "low_gas", "percentile", "above"),
    [
        # 100000 * 32.05 / 100 in binary64 is 32049.999999999996, whereas the exact share is 32050.
        (100_000, 32_049, 32.05, 32.0501),
        # 62000 * 64.35 / 100 gives 39896.99999999999, while either division first gives 39897.
        (62_000, 39_896, 64.35, 64.3501),
    ],
)
def test_rewards_binary64(total: int, low_gas: int, percentile: float, above: float) -> None:
    """The rounded product and quotient put two nearby percentiles on opposite sides of a tip."""
    # Python floats are binary64, so they compute the threshold as the source specifies.
    assert int(total * percentile / 100) == low_gas < int(total * above / 100)
    # INVALID consumes the whole gas limit of each call (Yellow Paper §8 and Appendix H.2).
    chain = _two_tip_chain(total - low_gas, low_gas, code="0xfe")
    receipts, reply = chain.serve(
        [
            request_text("eth_getBlockReceipts", ["latest"]),
            request_text("eth_feeHistory", ["0x1", "latest", [percentile, above]]),
        ]
    )
    assert receipts is not None and reply is not None
    entries = json_values.as_list(json_values.parse(receipts), "result")
    assert [json_values.as_str(entry, "gasUsed") for entry in entries] == [
        hex(total - low_gas),
        hex(low_gas),
    ]
    assert json_values.as_list(json_values.parse(reply), "result", "reward") == [["0x1", "0x9"]]


def test_empty_range() -> None:
    """A count of 0 gives no block, starts after the newest block, and keeps the next base fee."""
    head = _head()
    got = _result("eth_feeHistory", ["0x0", "latest", [50]])
    assert got == {
        "oldestBlock": hex(head + 1),
        "baseFeePerGas": [hex(_next_base_fee(*_header(head)))],
        "baseFeePerBlobGas": ["0x1"],
        "gasUsedRatio": [],
        "blobGasUsedRatio": [],
        "reward": [],
    }


# Each request whose range the chain clips or not, with its oldest block and its block count.
RANGES = [
    pytest.param(["0x64", "0x5", []], 0, 6, id="clipped-at-genesis"),
    pytest.param(["0x3", "0x20", []], 0x1E, 3, id="inside-the-chain"),
    pytest.param(["0x2", "earliest", []], 0, 1, id="earliest"),
    pytest.param(["0x2", "finalized", []], 59, 2, id="finalized"),
]


@pytest.mark.parametrize(("params", "oldest", "count"), RANGES)
def test_range(
    params: list[object], oldest: int, count: int, answers: dict[str, dict[str, Any]]
) -> None:
    """The range ends at the newest block and holds at most the count of blocks of the node."""
    got = _result_of(answers[request_text("eth_feeHistory", params)])
    assert got["oldestBlock"] == hex(oldest)
    assert len(got["gasUsedRatio"]) == count
    assert len(got["baseFeePerGas"]) == count + 1


# Each list of percentiles that a request accepts, at the bounds and across decimal places.
ACCEPTED = [[0, 100], [100.0], [2.5, 10], [0.5, 1e1, 99.99]]


@pytest.mark.parametrize("percentiles", ACCEPTED)
def test_percentiles_accepted(percentiles: list[float], answers: dict[str, dict[str, Any]]) -> None:
    """Percentiles from 0 to 100 that strictly increase give one reward each."""
    got = _result_of(answers[request_text("eth_feeHistory", ["0x1", "latest", percentiles])])
    assert len(got["reward"][0]) == len(percentiles)


def test_percentile_with_a_huge_exponent() -> None:
    """A percentile with a negative exponent of 2^32 is tiny, and reads at once."""
    # JSON text, since a Python float of this size is zero.
    request = (
        '{"jsonrpc": "2.0", "id": 1, "method": "eth_feeHistory", "params": ["0x1", "latest", %s]}'
    )
    tiny, small, equal, large = replay_chain().serve(
        [
            request % "[1e-4294967296, 1e-4294967295, 50]",
            request % "[1e-9, 1e-8, 50]",
            request % "[1e-4294967296, 1e-4294967296]",
            request % "[1000e-4294967296]",
        ]
    )
    assert tiny is not None and small is not None
    assert json_values.parse(tiny) == json_values.parse(small)
    # Equal tiny percentiles still compare, and a large mantissa is still below 100.
    assert equal is not None and large is not None
    assert json_values.as_object(json_values.parse(equal), "error") == with_detail(
        INVALID_PARAMS, "rewardPercentiles: not strictly increasing"
    )
    assert "result" in json_values.as_object(json_values.parse(large))


INVALID_PARAMS: Final = {"code": -32602, "message": "Invalid params"}

# Each request that fails, with its whole error object.
FAILURES = [
    pytest.param(
        ["0x1", "latest", [50, 50]],
        with_detail(INVALID_PARAMS, "rewardPercentiles: not strictly increasing"),
        id="percentiles-equal",
    ),
    pytest.param(
        ["0x1", "latest", [20, 2.5]],
        with_detail(INVALID_PARAMS, "rewardPercentiles: not strictly increasing"),
        id="percentiles-decreasing",
    ),
    pytest.param(
        ["0x1", "latest", [100.0000001]],
        with_detail(INVALID_PARAMS, "rewardPercentile: above 100"),
        id="percentile-above-100",
    ),
    pytest.param(
        ["0x1", "latest", [-1]],
        with_detail(INVALID_PARAMS, "rewardPercentile: below 0"),
        id="percentile-negative",
    ),
    pytest.param(
        ["0x1", "latest", ["50"]],
        with_detail(INVALID_PARAMS, "rewardPercentile: not a number"),
        id="percentile-string",
    ),
    pytest.param(
        ["0x1", "latest"],
        with_detail(INVALID_PARAMS, "missing parameter"),
        id="missing-percentiles",
    ),
    pytest.param(
        ["0x1", "0x3d", []],
        {"code": -32001, "message": "Resource not found: newest block not found"},
        id="unknown-block",
    ),
]


@pytest.mark.parametrize(("params", "error"), FAILURES)
def test_fee_history_failure(
    params: list[object], error: dict[str, object], answers: dict[str, dict[str, Any]]
) -> None:
    """A bad percentile list or an unknown block fails with its error object."""
    answer = answers[request_text("eth_feeHistory", params)]
    assert answer == {"jsonrpc": "2.0", "id": 1, "error": error}


def test_base_fee_takes_no_parameter() -> None:
    """`eth_baseFee` rejects a parameter."""
    error = with_detail(INVALID_PARAMS, "the method takes no parameter")
    assert _serve("eth_baseFee", ["latest"]) == {"jsonrpc": "2.0", "id": 1, "error": error}


@pytest.mark.parametrize(
    ("excess_blobs", "next_fork", "expected"),
    [(20, False, ["0x2", "0x1"]), (40, True, ["0x4", "0x4"])],
    ids=["child-fee-differs", "use-head-timestamp"],
)
def test_blob_base_fee_is_for_child_of_head(
    excess_blobs: int, next_fork: bool, expected: list[str]
) -> None:
    """`eth_blobBaseFee` gives the blob fee of the head's child, under the head's blob schedule."""
    state = genesis_state({})
    config = {
        "chainId": 1,
        "depositContractAddress": "0x" + "00" * 20,
        "activations": [["dencun", "block", 0]],
    }
    if next_fork:
        # The head is at time 100. Using Prague at time 101 would give 2 wei, not 4.
        config["activations"].append(["pectra", "time", 101])
    block = as_list(rlp.decode(synthetic_genesis("dencun", state)))
    header = as_list(block[0])
    # An empty Cancun block consumes no blob gas, so the child loses three blobs of excess.
    header[18] = scalar(excess_blobs * GAS_PER_BLOB)
    block[0] = header
    head = ("dencun", rlp.encode(block))
    chain = ReplayChain(
        config=config,
        state=state,
        blocks=(head,),
        forkchoice=(block_hash(head), bytes(32), bytes(32)),
        network_id=1,
    )
    history, blob_fee, bad_params = chain.serve(
        [
            request_text("eth_feeHistory", ["0x1", "latest", []]),
            request_text("eth_blobBaseFee", []),
            request_text("eth_blobBaseFee", ["latest"]),
        ]
    )
    assert history is not None and blob_fee is not None and bad_params is not None
    assert _result_of(json.loads(history))["baseFeePerBlobGas"] == expected
    assert _result_of(json.loads(blob_fee)) == expected[-1]
    assert json.loads(bad_params)["error"] == with_detail(
        INVALID_PARAMS, "the method takes no parameter"
    )


def test_blob_base_fee_before_cancun() -> None:
    """Before Cancun, `eth_blobBaseFee` returns 0, as the last entry of the fee history does."""
    state = genesis_state({})
    head = ("paris", synthetic_genesis("paris", state))
    chain = ReplayChain(
        config={
            "chainId": 1,
            "depositContractAddress": "0x" + "00" * 20,
            "activations": [["paris", "block", 0], ["dencun", "time", 101]],
        },
        state=state,
        blocks=(head,),
        forkchoice=(block_hash(head), bytes(32), bytes(32)),
        network_id=1,
    )
    history, blob_fee = chain.serve(
        [
            request_text("eth_feeHistory", ["0x1", "latest", []]),
            request_text("eth_blobBaseFee", []),
        ]
    )
    assert history is not None and blob_fee is not None
    assert _result_of(json.loads(history))["baseFeePerBlobGas"] == ["0x0", "0x0"]
    assert _result_of(json.loads(blob_fee)) == "0x0"


def test_blob_base_fee_uses_latest_not_safe_or_finalized() -> None:
    """`eth_blobBaseFee` agrees with the history of `latest`, not of `safe` or `finalized`."""
    state = genesis_state({})
    config = {
        "chainId": 1,
        "depositContractAddress": "0x" + "00" * 20,
        "activations": [["dencun", "block", 0]],
    }
    genesis = as_list(rlp.decode(synthetic_genesis("dencun", state)))
    header = as_list(genesis[0])
    # Each empty Cancun block reduces its child's excess by the target of three blobs.
    header[18] = scalar(23 * GAS_PER_BLOB)
    genesis[0] = header
    parent = ("dencun", rlp.encode(genesis))
    block, _, _, _ = engine.build_payload(
        config,
        state,
        [("dencun", rlp.encode(header), [])],
        "engine_forkchoiceUpdatedV3",
        {
            "timestamp": "0x65",
            "prevRandao": "0x" + "00" * 32,
            "suggestedFeeRecipient": "0x" + "00" * 20,
            "withdrawals": [],
            "parentBeaconBlockRoot": "0x" + "00" * 32,
        },
        fee_recipient=bytes(20),
        extra_data=b"",
        target_gas_limit=30_000_000,
        transactions=[],
    )
    latest = ("dencun", block)
    parent_hash = block_hash(parent)
    chain = ReplayChain(
        config=config,
        state=state,
        blocks=(parent, latest),
        forkchoice=(block_hash(latest), parent_hash, parent_hash),
        network_id=1,
    )
    histories = [
        request_text("eth_feeHistory", ["0x1", tag, []]) for tag in ("latest", "safe", "finalized")
    ]
    latest_fee, safe_fee, finalized_fee, blob_fee = chain.serve(
        [*histories, request_text("eth_blobBaseFee", [])]
    )
    assert latest_fee is not None and safe_fee is not None and finalized_fee is not None
    assert blob_fee is not None
    assert _result_of(json.loads(latest_fee))["baseFeePerBlobGas"][-1] == "0x1"
    assert _result_of(json.loads(safe_fee))["baseFeePerBlobGas"][-1] == "0x2"
    assert _result_of(json.loads(finalized_fee))["baseFeePerBlobGas"][-1] == "0x2"
    assert _result_of(json.loads(blob_fee)) == "0x1"


@pytest.mark.parametrize(
    ("base_fee", "next_excess_blobs"),
    [(10**9, 80), (128, 74)],
    ids=["reserve-price-keeps-excess", "no-reserve-price"],
)
def test_blob_base_fee_reserve_price_from_osaka(base_fee: int, next_excess_blobs: int) -> None:
    """From Osaka, `eth_blobBaseFee` applies the reserve price of EIP-7918 to the child's excess."""
    state = genesis_state({})
    config = {
        "chainId": 1,
        "depositContractAddress": "0x" + "00" * 20,
        "activations": [["fusaka", "block", 0]],
    }
    block = as_list(rlp.decode(synthetic_genesis("fusaka", state)))
    header = as_list(block[0])
    header[15] = scalar(base_fee)
    header[18] = scalar(80 * GAS_PER_BLOB)
    block[0] = header
    head = ("fusaka", rlp.encode(block))
    chain = ReplayChain(
        config=config,
        state=state,
        blocks=(head,),
        forkchoice=(block_hash(head), bytes(32), bytes(32)),
        network_id=1,
    )
    (blob_fee,) = chain.serve([request_text("eth_blobBaseFee", [])])
    assert blob_fee is not None
    # The Osaka blob schedule keeps the target of 6 blobs and the update fraction of Prague.
    head_fee = _fake_exponential(1, 80 * GAS_PER_BLOB, 5007716)
    # The reserve price holds when 2^13 gas at the base fee costs more than a blob at the blob fee.
    assert (2**13 * base_fee > GAS_PER_BLOB * head_fee) == (next_excess_blobs == 80)
    expected = _fake_exponential(1, next_excess_blobs * GAS_PER_BLOB, 5007716)
    assert _result_of(json.loads(blob_fee)) == hex(expected)
