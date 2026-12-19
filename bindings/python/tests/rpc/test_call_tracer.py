"""The frames of the call tracer that the official fixtures miss, through debug_traceCall."""

from copy import deepcopy
from typing import Any, Final

import pytest

from ethlib.cryptography.keccak import keccak256
from ethlib.serialization import rlp

from .chain import answers_of, check_call_frame, request_text

# The first Osaka block of the test chain, before the creation checks of EIP-8037.
OSAKA: Final = "0x30"

# The sender of the official fixtures, the account that runs the code, and the account it calls.
SENDER: Final = "0x0c2c51a0990aee1d73c1228de158688341557508"
CALLER: Final = "0x00000000000000000000000000000000000000c1"
CALLEE: Final = "0x00000000000000000000000000000000000000c2"

# The gas limit of the official fixtures, and the gas of the message past the intrinsic 21000.
GAS: Final = 0x100000
START: Final = GAS - 21000


def _trace_request(
    overrides: dict[str, Any],
    *,
    with_log: bool = False,
    block: str = OSAKA,
    block_overrides: dict[str, Any] | None = None,
) -> str:
    """The text of a call trace request from the sender to the caller, with the state overrides."""
    config: dict[str, Any] = {"stateOverrides": overrides, "tracer": "callTracer"}
    if with_log:
        config["tracerConfig"] = {"withLog": True}
    if block_overrides is not None:
        config["blockOverrides"] = block_overrides
    call = {"from": SENDER, "gas": hex(GAS), "to": CALLER}
    return request_text("debug_traceCall", [call, block, config])


def _trace(answers: dict[str, dict[str, Any]], request: str) -> dict[str, Any]:
    """The call trace that answers the request, as a copy the test may change."""
    answer = answers[request]
    assert set(answer) == {"jsonrpc", "id", "result"}
    # The answers are shared by the module, and tests pop fields from nested frames.
    result = deepcopy(answer["result"])
    # Every trace fits the schema of a frame, with its frames.
    check_call_frame(result)
    assert isinstance(result, dict)
    return result


def _first_created(creator: str) -> str:
    """The address of the first account that the creator makes with CREATE, at nonce 0."""
    # The last 20 bytes of keccak256(rlp([creator, 0])).
    return "0x" + keccak256(rlp.encode([bytes.fromhex(creator[2:]), b""]))[12:].hex()


def _create_gas(steps: int) -> int:
    """The gas of the message of CREATE after `steps` gas of pushes, by EIP-150 from Osaka."""
    # CREATE of empty init code costs 32000 and no memory, then passes all but one 64th.
    left = START - steps - 32000
    return left - left // 64


def _collision_request(block: str, gas: int) -> str:
    """The request of a callee whose CREATE collides with exactly `gas` given to its frame."""
    # CREATE(value 0, empty init code), STOP: the three pushes and CREATE take all of `gas`.
    callee = "0x600060006000f000"
    # CALL(gas, CALLEE), POP, STOP.
    caller = f"0x6000600060006000600060c262{gas:06x}f15000"
    overrides = {
        CALLER: {"code": caller},
        CALLEE: {"code": callee},
        _first_created(CALLEE): {"nonce": "0x1"},
    }
    return _trace_request(overrides, block=block)


# CALL(gas 0x1000, CALLEE, value 1, no input, no output), POP, STOP.
CALL_WITHOUT_THE_VALUE: Final = _trace_request(
    {CALLER: {"code": "0x6000600060006000600160c2611000f15000"}}
)

# CREATE(value 0, empty init code), POP, STOP.
CREATE_AT_THE_GREATEST_NONCE: Final = _trace_request(
    {CALLER: {"code": "0x600060006000f05000", "nonce": hex(2**64 - 1)}}
)

# CREATE(value 0, empty init code), POP, STOP, where the account it makes already has a nonce.
CREATE_AT_AN_ADDRESS_WITH_A_NONCE: Final = _trace_request(
    {CALLER: {"code": "0x600060006000f05000"}, _first_created(CALLER): {"nonce": "0x1"}}
)

# MSTORE(0, 0x4e487b71 << 224), MSTORE(4, 0x11), REVERT(0, 36).
PANIC_REVERT_REASON: Final = _trace_request(
    {CALLER: {"code": "0x634e487b7160e01b600052601160045260246000fd"}}
)

# The caller runs CALL(gas 0x1000, CALLEE), POP, LOG0, STOP; the callee runs LOG0, INVALID.
LOGS_OF_A_HALTED_FRAME: Final = _trace_request(
    {
        CALLER: {"code": "0x6000600060006000600060c2611000f15060006000a000"},
        CALLEE: {"code": "0x60006000a0fe"},
    },
    with_log=True,
)

# MSTORE(0, 0x08c379a0 << 224), MSTORE(4, 0x20), REVERT(0, 68): an offset, then a length of 0.
EMPTY_ERROR_STRING: Final = _trace_request(
    {CALLER: {"code": "0x6308c379a060e01b600052602060045260446000fd"}}
)

# The caller runs CALL(gas 0x8000, CALLEE), POP, STOP.
# The callee runs CALL(gas 0x1000, 0xc3), POP, REVERT(0, 0).
# The account 0xc3 runs LOG0, STOP.
LOGS_UNDER_A_REVERTED_FRAME: Final = _trace_request(
    {
        CALLER: {"code": "0x6000600060006000600060c2618000f15000"},
        CALLEE: {"code": "0x6000600060006000600060c3611000f15060006000fd"},
        "0x00000000000000000000000000000000000000c3": {"code": "0x60006000a000"},
    },
    with_log=True,
)

# The gas of the callee at Osaka and at the latest block, which its pushes and CREATE use up.
COLLISIONS: Final = {
    "osaka": _collision_request(OSAKA, 32009),
    "latest": _collision_request("latest", 12009),
}

# BASEFEE, PUSH1 0, MSTORE, PUSH1 32, PUSH1 0, RETURN: returns the 32-byte base fee.
BASE_FEE_OVERRIDE: Final = _trace_request(
    {CALLER: {"code": "0x4860005260206000f3"}},
    block_overrides={"baseFeePerGas": "0x1234"},
)
BASE_FEE_DEFAULT: Final = _trace_request({CALLER: {"code": "0x4860005260206000f3"}})


@pytest.fixture(scope="module")
def answers() -> dict[str, dict[str, Any]]:
    """The answers to the call trace requests of the module, from one replay of the chain."""
    return answers_of(
        [
            CALL_WITHOUT_THE_VALUE,
            CREATE_AT_THE_GREATEST_NONCE,
            CREATE_AT_AN_ADDRESS_WITH_A_NONCE,
            PANIC_REVERT_REASON,
            LOGS_OF_A_HALTED_FRAME,
            EMPTY_ERROR_STRING,
            LOGS_UNDER_A_REVERTED_FRAME,
            *COLLISIONS.values(),
            BASE_FEE_OVERRIDE,
            BASE_FEE_DEFAULT,
        ]
    )


def test_call_without_the_value(answers: dict[str, dict[str, Any]]) -> None:
    """A CALL whose caller lacks the value has a frame with its grant and stipend, using none."""
    (frame,) = _trace(answers, CALL_WITHOUT_THE_VALUE)["calls"]
    error = frame.pop("error")
    assert isinstance(error, str) and error
    # The grant of 0x1000 with the stipend of 2300 comes back, so the frame uses none.
    assert frame == {
        "type": "CALL",
        "from": CALLER,
        "to": CALLEE,
        "value": "0x1",
        "gas": hex(0x1000 + 2300),
        "gasUsed": "0x0",
        "input": "0x",
    }


def test_create_at_the_greatest_nonce(answers: dict[str, dict[str, Any]]) -> None:
    """Before Glamsterdam, a CREATE stopped by the nonce of EIP-2681 has a frame using no gas."""
    (frame,) = _trace(answers, CREATE_AT_THE_GREATEST_NONCE)["calls"]
    error = frame.pop("error")
    assert isinstance(error, str) and error
    # The three pushes cost 9 gas; a failed creation names no account.
    assert frame == {
        "type": "CREATE",
        "from": CALLER,
        "value": "0x0",
        "gas": hex(_create_gas(9)),
        "gasUsed": "0x0",
        "input": "0x",
    }


def test_create_at_an_address_with_a_nonce(answers: dict[str, dict[str, Any]]) -> None:
    """A CREATE whose address collides, by EIP-684, has a frame that uses all its gas."""
    (frame,) = _trace(answers, CREATE_AT_AN_ADDRESS_WITH_A_NONCE)["calls"]
    error = frame.pop("error")
    assert isinstance(error, str) and error
    assert frame == {
        "type": "CREATE",
        "from": CALLER,
        "value": "0x0",
        "gas": hex(_create_gas(9)),
        "gasUsed": hex(_create_gas(9)),
        "input": "0x",
    }


def test_panic_revert_reason(answers: dict[str, dict[str, Any]]) -> None:
    """A revert with the data of Panic(uint256) has a revert reason, whose text is free."""
    root = _trace(answers, PANIC_REVERT_REASON)
    assert root["error"] == "execution reverted"
    assert root["output"] == "0x4e487b71" + "11".rjust(64, "0")
    reason = root["revertReason"]
    assert isinstance(reason, str) and reason


def test_logs_of_a_halted_frame(answers: dict[str, dict[str, Any]]) -> None:
    """A frame that halts with an error other than a revert keeps no log, nor takes an index."""
    root = _trace(answers, LOGS_OF_A_HALTED_FRAME)
    (frame,) = root["calls"]
    assert "logs" not in frame
    assert frame["gasUsed"] == frame["gas"] == "0x1000"
    # The log of the caller follows its one frame, and is the first log that takes effect.
    assert root["logs"] == [
        {"address": CALLER, "topics": [], "data": "0x", "position": "0x1", "index": "0x0"}
    ]


def test_empty_error_string(answers: dict[str, dict[str, Any]]) -> None:
    """A revert with the data of Error(string) for an empty string has no revert reason."""
    root = _trace(answers, EMPTY_ERROR_STRING)
    assert root["error"] == "execution reverted"
    assert root["output"] == "0x08c379a0" + "20".rjust(64, "0") + "0" * 64
    assert "revertReason" not in root


def test_logs_under_a_reverted_frame(answers: dict[str, dict[str, Any]]) -> None:
    """A frame that succeeds keeps no log when a frame that made it reverts."""
    root = _trace(answers, LOGS_UNDER_A_REVERTED_FRAME)
    (frame,) = root["calls"]
    (child,) = frame["calls"]
    assert frame["error"] == "execution reverted"
    assert "error" not in child
    assert "logs" not in root
    assert "logs" not in frame
    assert "logs" not in child


@pytest.mark.parametrize("trace_request", COLLISIONS.values(), ids=COLLISIONS.keys())
def test_collision_with_no_gas_left(answers: dict[str, dict[str, Any]], trace_request: str) -> None:
    """A collision that leaves no gas to pass on still has its frame, at every fork."""
    (frame,) = _trace(answers, trace_request)["calls"]
    (create,) = frame["calls"]
    error = create.pop("error")
    assert isinstance(error, str) and error
    assert create == {
        "type": "CREATE",
        "from": CALLEE,
        "value": "0x0",
        "gas": "0x0",
        "gasUsed": "0x0",
        "input": "0x",
    }


def test_base_fee_override_without_fee_fields(answers: dict[str, dict[str, Any]]) -> None:
    """An explicit blockOverrides.baseFeePerGas is preserved on a fee-free debug_traceCall."""
    assert _trace(answers, BASE_FEE_OVERRIDE)["output"] == "0x" + "1234".rjust(64, "0")
    assert _trace(answers, BASE_FEE_DEFAULT)["output"] == "0x" + "00" * 32
