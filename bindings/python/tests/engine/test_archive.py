"""The Engine API methods against every engine blockchain test of the release archive."""

from collections import Counter
from collections.abc import Iterator
from pathlib import Path

import pytest

from ethlib import JsonValue, engine
from json_values import as_list, as_object, as_optional_str, as_str, load
from parity.runners import run_engine_chain

from .cases import MAINNET_TERMINAL_TOTAL_DIFFICULTY, check, config

ARCHIVE = "execution-specs/tests@v21.0.3/fixtures"

DIRECTORY = "fixtures/blockchain_tests_engine"

pytestmark = pytest.mark.archive(ARCHIVE, DIRECTORY)

ZERO = "0x" + "00" * 32


def _fixtures(archive: Path) -> Iterator[dict[str, JsonValue]]:
    """Every fixture from Paris to BPO2; Amsterdam, the next fork, has version 5 of the method."""
    for path in sorted((archive / DIRECTORY).rglob("*.json")):
        for value in as_object(load(path)).values():
            fixture = as_object(value)
            if "Amsterdam" not in as_str(fixture, "network"):
                yield fixture


def _payloads(fixture: dict[str, JsonValue]) -> list[dict[str, JsonValue]]:
    """The engine_newPayload requests of a fixture, in order."""
    return [as_object(payload) for payload in as_list(fixture, "engineNewPayloads")]


def test_every_payload(archive: Path) -> None:
    """Every payload from Paris to BPO2 gets the outcome that its fixture expects."""
    kinds: Counter[str] = Counter()
    for fixture in _fixtures(archive):
        for payload in _payloads(fixture):
            method = f"engine_newPayloadV{payload['newPayloadVersion']}"
            kinds[
                check(
                    as_str(fixture, "network"),
                    method,
                    as_list(payload, "params"),
                    as_optional_str(payload.get("validationError")),
                    as_optional_str(payload.get("errorCode")),
                )
            ] += 1
    # Without the parent's state, a payload that fails only in execution is syncing.
    assert kinds == {"valid": 63286, "error": 46, "invalid": 51, "execution": 4997}


def test_every_chain(archive: Path) -> None:
    """On every chain, each valid payload becomes the head, and the last one is the last block."""
    chains = 0
    for fixture in _fixtures(archive):
        header = as_object(fixture, "genesisBlockHeader")
        genesis = as_str(header, "hash")
        chain_config = config(as_str(fixture, "network"))
        # The genesis header writes 0 as `0x00`, which is no Engine API quantity.
        tree: list[dict[str, JsonValue]] = [
            {
                "blockHash": genesis,
                "parentHash": ZERO,
                "valid": True,
                "number": hex(int(as_str(header, "number"), 16)),
                "timestamp": hex(int(as_str(header, "timestamp"), 16)),
            }
        ]
        head = genesis
        for payload in _payloads(fixture):
            if (
                as_optional_str(payload.get("validationError")) is not None
                or "errorCode" in payload
            ):
                continue
            block = as_object(payload, "params", 0)
            tree.append(
                {
                    "blockHash": block["blockHash"],
                    "parentHash": block["parentHash"],
                    "valid": True,
                    "number": block["blockNumber"],
                    "timestamp": block["timestamp"],
                }
            )
            state: dict[str, JsonValue] = {
                "headBlockHash": block["blockHash"],
                "safeBlockHash": genesis,
                "finalizedBlockHash": genesis,
            }
            method = f"engine_forkchoiceUpdatedV{payload['forkchoiceUpdatedVersion']}"
            response = engine.forkchoice_updated(
                chain_config,
                tree,
                method,
                [state, None],
                terminal_total_difficulty=MAINNET_TERMINAL_TOTAL_DIFFICULTY,
            )
            assert response["payloadStatus"]["status"] == "VALID"
            head = as_str(block, "blockHash")
        assert head == fixture["lastblockhash"]
        chains += 1
    assert chains == 56609


def test_every_payload_on_chain(archive: Path) -> None:
    """With the parent's state, each payload is valid or invalid as its fixture expects."""
    kinds: Counter[str] = Counter()
    for fixture in _fixtures(archive):
        pre, genesis = as_object(fixture, "pre"), as_object(fixture, "genesisBlockHeader")
        kinds += run_engine_chain(fixture, pre, genesis)
    # The payloads that fail only in execution are now invalid, not syncing.
    assert kinds == {"valid": 63286, "error": 46, "invalid": 51, "execution": 4997}
