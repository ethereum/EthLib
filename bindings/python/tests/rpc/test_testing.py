"""The testing methods of ethereum/execution-apis against the fixtures of its test chain."""

import json
from pathlib import Path
from typing import Any, Final

import pytest

from ethlib.execution import rpc

from .chain import FIXTURES, read_fixture, replay_chain

# The vendored fixtures of the build; the README says which one is left out.
BUILD: Final = sorted((FIXTURES / "testing_buildBlockV1").glob("*.io"))

# The fixture that builds an empty block on the head.
EMPTY: Final = FIXTURES / "testing_buildBlockV1" / "build-block-empty-transactions.io"


def _serve(requests: list[str]) -> list[dict[str, Any]]:
    """The responses of the test chain to requests, with the testing methods."""
    chain = replay_chain()
    texts = rpc.serve_testing(
        chain.config,
        chain.state,
        chain.blocks,
        chain.forkchoice,
        chain.network_id,
        requests,
        check_seal=False,
    )
    responses = []
    for text in texts:
        assert text is not None
        responses.append(json.loads(text))
    return responses


@pytest.mark.parametrize("path", BUILD, ids=[path.stem for path in BUILD])
def test_build_fixture(path: Path) -> None:
    """The view answers each request of the fixture as the fixture expects."""
    fixture = read_fixture(path)
    responses = _serve([exchange.request for exchange in fixture.exchanges])
    for exchange, got in zip(fixture.exchanges, responses, strict=True):
        expected = exchange.response
        assert got["id"] == expected["id"]
        if "error" in expected:
            # The source fixes the code of an error, not its message.
            assert set(got) == {"jsonrpc", "id", "error"}
            assert got["error"]["code"] == expected["error"]["code"]
        else:
            assert got == expected


def test_build_leaves_the_head() -> None:
    """A build answers with the block after the head, and the head stays the latest block."""
    (empty,) = read_fixture(EMPTY).exchanges
    latest = json.dumps({"jsonrpc": "2.0", "id": 2, "method": "eth_blockNumber", "params": []})
    built, number = _serve([empty.request, latest])
    assert built["result"]["executionPayload"]["blockNumber"] == "0x3d"
    assert number["result"] == "0x3c"


def test_build_on_an_unknown_parent() -> None:
    """A parent hash that names no canonical block of the view is an invalid parameter."""
    (empty,) = read_fixture(EMPTY).exchanges
    request = json.loads(empty.request)
    request["params"][0] = "0x" + "11" * 32
    (got,) = _serve([json.dumps(request)])
    assert got["error"]["code"] == -32602


def test_build_with_too_much_extra_data() -> None:
    """Extra data of more than 32 bytes is an invalid parameter, since a block holds at most 32."""
    (empty,) = read_fixture(EMPTY).exchanges
    request = json.loads(empty.request)
    request["params"][3] = "0x" + "ab" * 33
    (got,) = _serve([json.dumps(request)])
    assert got["error"]["code"] == -32602
