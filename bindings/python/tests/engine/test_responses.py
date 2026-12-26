"""The decoders of payload statuses and forkchoice responses, against `tests/engine`."""

from typing import get_args

import pytest

from ethlib import JsonValue, engine
from json_values import as_object, as_optional_str, as_str
from raising import raises

from .cases import Case, Example, config, new_payload_cases, openrpc_examples

PAYLOADS = new_payload_cases()
EXAMPLES = openrpc_examples()

# The methods whose result holds a payload status of version 1.
STATUS_METHODS = {f"engine_newPayloadV{v}" for v in range(1, 6)}
RESPONSE_METHODS = {f"engine_forkchoiceUpdatedV{v}" for v in range(1, 5)}
STATUS_EXAMPLES = [c for c in EXAMPLES if c.method in STATUS_METHODS]
RESPONSE_EXAMPLES = [c for c in EXAMPLES if c.method in RESPONSE_METHODS]

_INVALID = "engine error: EthLib.Engine.EngineError.invalidParams "
_HASH = "0x" + "ab" * 32


def _data(value: JsonValue) -> bytes | None:
    text = as_optional_str(value)
    return None if text is None else bytes.fromhex(text.removeprefix("0x"))


def _fields(status: dict[str, JsonValue]) -> tuple[str, bytes | None, str | None]:
    # The fields of a status as the decoder returns them: a name, bytes or None, text or None.
    return (
        as_str(status["status"]),
        _data(status["latestValidHash"]),
        as_optional_str(status, "validationError"),
    )


def test_example_counts() -> None:
    """The OpenRPC file has 6 status examples of version 1 and 4 forkchoice responses."""
    assert (len(STATUS_EXAMPLES), len(RESPONSE_EXAMPLES)) == (6, 4)


@pytest.mark.parametrize("case", STATUS_EXAMPLES, ids=[case.label for case in STATUS_EXAMPLES])
def test_status_example(case: Example) -> None:
    """Each payload status of an OpenRPC example decodes to its three fields."""
    status = as_object(case.result)
    assert engine.read_payload_status(status) == _fields(status)


@pytest.mark.parametrize("case", RESPONSE_EXAMPLES, ids=[case.label for case in RESPONSE_EXAMPLES])
def test_response_example(case: Example) -> None:
    """Each forkchoice response of an OpenRPC example decodes to its status and its payload ID."""
    response = as_object(case.result)
    assert engine.read_forkchoice_response(response) == (
        *_fields(as_object(response["payloadStatus"])),
        _data(response["payloadId"]),
    )


STATUS_CASES = [case for case in PAYLOADS if case.error_code is None]


@pytest.mark.parametrize("case", STATUS_CASES, ids=[case.label for case in STATUS_CASES])
def test_new_payload_status(case: Case) -> None:
    """The status of each fixture request of engine_newPayload without an error reads back."""
    status = engine.new_payload(config(case.network), case.method, case.params)
    assert engine.read_payload_status(status) == _fields(status)


def test_restricted_statuses() -> None:
    """A forkchoice response reads each of its three statuses, and an absent ID as None."""
    for name in ["VALID", "INVALID", "SYNCING"]:
        response = {
            "payloadStatus": {"status": name, "latestValidHash": _HASH, "validationError": "x"}
        }
        expected = (name, bytes.fromhex("ab" * 32), "x", None)
        assert engine.read_forkchoice_response(response) == expected


@pytest.mark.parametrize(
    ("response", "message"),
    [
        (
            {"payloadStatus": {"status": "VALID"}, "payloadId": None, "x": 1},
            _INVALID + '"forkchoiceUpdatedResponse: unknown field"',
        ),
        ({"payloadId": None}, _INVALID + '"forkchoiceUpdatedResponse: no field payloadStatus"'),
        (
            {"payloadStatus": {"status": "VALID"}, "payloadId": "0x" + "00" * 7},
            _INVALID + '"payloadId: 7 bytes, not 8"',
        ),
    ],
)
def test_malformed_response(response: dict[str, object], message: str) -> None:
    """A response with an unknown field, no status, or an ID of the wrong length is invalid."""
    with raises(engine.EngineError, message) as error:
        engine.read_forkchoice_response(response)
    assert error.value.code == 32602


def test_uppercase_hash() -> None:
    """A latest valid hash in uppercase hex reads as its bytes, as the Engine encoding allows."""
    status = {"status": "VALID", "latestValidHash": "0x" + "AB" * 32}
    assert engine.read_payload_status(status) == ("VALID", b"\xab" * 32, None)


def test_absent_fields() -> None:
    """A status without its hash and its error, or with them `null`, reads them as absent."""
    expected = ("SYNCING", None, None)
    assert engine.read_payload_status({"status": "SYNCING"}) == expected
    assert (
        engine.read_payload_status(
            {"status": "SYNCING", "latestValidHash": None, "validationError": None}
        )
        == expected
    )


@pytest.mark.parametrize(
    ("status", "message"),
    [
        ({"status": "VALIDATED"}, _INVALID + '"payloadStatus: no status VALIDATED"'),
        ({"status": "valid"}, _INVALID + '"payloadStatus: no status valid"'),
        ({"latestValidHash": _HASH}, _INVALID + '"payloadStatus: no field status"'),
        ({"status": "VALID", "extra": 1}, _INVALID + '"payloadStatus: unknown field"'),
        (
            {"status": "VALID", "latestValidHash": "0x" + "ab" * 31},
            _INVALID + '"latestValidHash: 31 bytes, not 32"',
        ),
        ({"status": "VALID", "validationError": 7}, _INVALID + '"validationError: not a string"'),
    ],
)
def test_malformed_status(status: dict[str, object], message: str) -> None:
    """An unknown name or field, no status, a short hash or a non-string error is invalid."""
    with raises(engine.EngineError, message) as error:
        engine.read_payload_status(status)
    assert error.value.code == 32602


@pytest.mark.parametrize("name", ["ACCEPTED", "INVALID_BLOCK_HASH"])
def test_unrestricted_status(name: str) -> None:
    """A status may be ACCEPTED or INVALID_BLOCK_HASH, but a forkchoice response may not."""
    assert engine.read_payload_status({"status": name}) == (name, None, None)
    with raises(engine.EngineError, _INVALID + '"payloadStatus: not a status of the method"'):
        engine.read_forkchoice_response({"payloadStatus": {"status": name}, "payloadId": None})


def test_status_names_are_those_of_the_engine_api() -> None:
    """The status types hold the names of the Engine API, and the forkchoice type three of them."""
    # The enums of PayloadStatusV1 and RestrictedPayloadStatusV1 of the Engine API.
    #
    # Repository: ethereum/execution-apis
    # Commit: 074c220c6a19b89f5c75642c23a44e036c35a60c
    # File: src/engine/openrpc/schemas/payload.yaml
    payload = {"VALID", "INVALID", "SYNCING", "ACCEPTED", "INVALID_BLOCK_HASH"}
    forkchoice = {"VALID", "INVALID", "SYNCING"}
    assert set(get_args(engine.PayloadStatusName)) == payload
    assert set(get_args(engine.ForkchoiceStatusName)) == forkchoice


@pytest.mark.parametrize("name", get_args(engine.PayloadStatusName))
def test_status_name_type(name: str) -> None:
    """Each name that the status type admits decodes to itself."""
    assert engine.read_payload_status({"status": name}) == (name, None, None)
