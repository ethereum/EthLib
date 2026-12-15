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


def _trace_request(overrides: dict[str, Any], *, with_log: bool = False, block: str = OSAKA) -> str:
    """The request for a call trace with the given state overrides."""
    config = {"stateOverrides": overrides, "tracer": "callTracer"}
    if with_log:
        config["tracerConfig"] = {"withLog": True}
    call = {"from": SENDER, "gas": hex(GAS), "to": CALLER}
    return request_text("debug_traceCall", [call, block, config])


def _trace(answers: dict[str, dict[str, Any]], request: str) -> dict[str, Any]:
    answer = answers[request]
    assert set(answer) == {"jsonrpc", "id", "result"}
    # Each test owns its result, including the nested frames it may modify.
    result = deepcopy(answer["result"])
    check_call_frame(result)
    assert isinstance(result, dict)
    return result


def _create_gas(steps: int) -> int:
    """The gas of the message of CREATE after `steps` gas of pushes, by EIP-150 from Osaka."""
    # CREATE of empty init code costs 32000 and no memory, then passes all but one 64th.
    left = START - steps - 32000
    return left - left // 64


def _call_without_the_value_request() -> str:
    # CALL(gas 0x1000, CALLEE, value 1, no input, no output), POP, STOP.
    code = "0x6000600060006000600160c2611000f15000"
    return _trace_request({CALLER: {"code": code}})


def _create_at_the_greatest_nonce_request() -> str:
    # CREATE(value 0, empty init code), POP, STOP.
    code = "0x600060006000f05000"
    return _trace_request({CALLER: {"code": code, "nonce": hex(2**64 - 1)}})


def _create_at_an_address_with_a_nonce_request() -> str:
    # CREATE(value 0, empty init code), POP, STOP.
    code = "0x600060006000f05000"
    # The address of the creation: the last 20 bytes of keccak256(rlp([CALLER, 0])).
    address = keccak256(rlp.encode([bytes.fromhex(CALLER[2:]), b""]))[12:]
    collided = "0x" + address.hex()
    return _trace_request({CALLER: {"code": code}, collided: {"nonce": "0x1"}})


def _panic_revert_reason_request() -> str:
    # MSTORE(0, 0x4e487b71 << 224), MSTORE(4, 0x11), REVERT(0, 36).
    code = "0x634e487b7160e01b600052601160045260246000fd"
    return _trace_request({CALLER: {"code": code}})


def _logs_of_a_halted_frame_request() -> str:
    # The callee writes LOG0 then halts on INVALID.
    callee = "0x60006000a0fe"
    # CALL(gas 0x1000, CALLEE), POP, LOG0, STOP.
    caller = "0x6000600060006000600060c2611000f15060006000a000"
    return _trace_request({CALLER: {"code": caller}, CALLEE: {"code": callee}}, with_log=True)


def _empty_error_string_request() -> str:
    # MSTORE(0, 0x08c379a0 << 224), MSTORE(4, 0x20), REVERT(0, 68): an offset, then a length of 0.
    code = "0x6308c379a060e01b600052602060045260446000fd"
    return _trace_request({CALLER: {"code": code}})


def _logs_under_a_reverted_frame_request() -> str:
    third = "0x00000000000000000000000000000000000000c3"
    # The third account writes LOG0 and stops.
    leaf = "0x60006000a000"
    # CALL(gas 0x1000, third), POP, REVERT(0, 0).
    middle = "0x6000600060006000600060c3611000f15060006000fd"
    # CALL(gas 0x8000, CALLEE), POP, STOP.
    caller = "0x6000600060006000600060c2618000f15000"
    overrides = {CALLER: {"code": caller}, CALLEE: {"code": middle}, third: {"code": leaf}}
    return _trace_request(overrides, with_log=True)


def _collision_with_no_gas_left_request(block: str, gas: int) -> str:
    # CREATE(value 0, empty init code), STOP: the three pushes and CREATE take all of `gas`.
    callee = "0x600060006000f000"
    # CALL(gas, CALLEE), POP, STOP.
    caller = f"0x6000600060006000600060c262{gas:06x}f15000"
    # The address of the creation: the last 20 bytes of keccak256(rlp([CALLEE, 0])).
    address = keccak256(rlp.encode([bytes.fromhex(CALLEE[2:]), b""]))[12:]
    overrides = {
        CALLER: {"code": caller},
        CALLEE: {"code": callee},
        "0x" + address.hex(): {"nonce": "0x1"},
    }
    return _trace_request(overrides, block=block)


CALL_WITHOUT_THE_VALUE_REQUEST: Final = _call_without_the_value_request()
CREATE_AT_THE_GREATEST_NONCE_REQUEST: Final = _create_at_the_greatest_nonce_request()
CREATE_AT_AN_ADDRESS_WITH_A_NONCE_REQUEST: Final = _create_at_an_address_with_a_nonce_request()
PANIC_REVERT_REASON_REQUEST: Final = _panic_revert_reason_request()
LOGS_OF_A_HALTED_FRAME_REQUEST: Final = _logs_of_a_halted_frame_request()
EMPTY_ERROR_STRING_REQUEST: Final = _empty_error_string_request()
LOGS_UNDER_A_REVERTED_FRAME_REQUEST: Final = _logs_under_a_reverted_frame_request()

COLLISION_REQUESTS: Final = (
    _collision_with_no_gas_left_request(OSAKA, 32009),
    _collision_with_no_gas_left_request("latest", 12009),
)


@pytest.fixture(scope="module")
def answers() -> dict[str, dict[str, Any]]:
    """The answers to the call tracer requests, with one replay of the chain."""
    return answers_of(
        [
            CALL_WITHOUT_THE_VALUE_REQUEST,
            CREATE_AT_THE_GREATEST_NONCE_REQUEST,
            CREATE_AT_AN_ADDRESS_WITH_A_NONCE_REQUEST,
            PANIC_REVERT_REASON_REQUEST,
            LOGS_OF_A_HALTED_FRAME_REQUEST,
            EMPTY_ERROR_STRING_REQUEST,
            LOGS_UNDER_A_REVERTED_FRAME_REQUEST,
            *COLLISION_REQUESTS,
        ]
    )


def test_call_without_the_value(answers: dict[str, dict[str, Any]]) -> None:
    """A CALL whose caller lacks the value has a frame with its grant and stipend, using none."""
    (frame,) = _trace(answers, CALL_WITHOUT_THE_VALUE_REQUEST)["calls"]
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
    (frame,) = _trace(answers, CREATE_AT_THE_GREATEST_NONCE_REQUEST)["calls"]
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
    (frame,) = _trace(answers, CREATE_AT_AN_ADDRESS_WITH_A_NONCE_REQUEST)["calls"]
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
    root = _trace(answers, PANIC_REVERT_REASON_REQUEST)
    assert root["error"] == "execution reverted"
    assert root["output"] == "0x4e487b71" + "11".rjust(64, "0")
    reason = root["revertReason"]
    assert isinstance(reason, str) and reason


def test_logs_of_a_halted_frame(answers: dict[str, dict[str, Any]]) -> None:
    """A frame that halts with an error other than a revert keeps no log, nor takes an index."""
    root = _trace(answers, LOGS_OF_A_HALTED_FRAME_REQUEST)
    (frame,) = root["calls"]
    assert "logs" not in frame
    assert frame["gasUsed"] == frame["gas"] == "0x1000"
    # The log of the caller follows its one frame, and is the first log that takes effect.
    assert root["logs"] == [
        {"address": CALLER, "topics": [], "data": "0x", "position": "0x1", "index": "0x0"}
    ]


def test_empty_error_string(answers: dict[str, dict[str, Any]]) -> None:
    """A revert with the data of Error(string) for an empty string has no revert reason."""
    root = _trace(answers, EMPTY_ERROR_STRING_REQUEST)
    assert root["error"] == "execution reverted"
    assert root["output"] == "0x08c379a0" + "20".rjust(64, "0") + "0" * 64
    assert "revertReason" not in root


def test_logs_under_a_reverted_frame(answers: dict[str, dict[str, Any]]) -> None:
    """A frame that succeeds keeps no log when a frame that made it reverts."""
    root = _trace(answers, LOGS_UNDER_A_REVERTED_FRAME_REQUEST)
    (frame,) = root["calls"]
    (child,) = frame["calls"]
    assert frame["error"] == "execution reverted"
    assert "error" not in child
    assert "logs" not in root
    assert "logs" not in frame
    assert "logs" not in child


@pytest.mark.parametrize("trace_request", COLLISION_REQUESTS, ids=["osaka", "latest"])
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
