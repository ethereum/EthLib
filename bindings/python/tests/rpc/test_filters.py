"""The filters of a node across a reorg, polled through a sequence of chains."""

from typing import Any

from ethlib.execution import rpc
from json_values import as_object, parse

from .chain import block_hash, replay_chain, request_text

# Two pool arrivals: hashes the node reports, which no block needs to hold.
_FIRST = bytes([1]) * 32
_SECOND = bytes([2]) * 32


def _step(
    length: int, arrivals: list[bytes], requests: list[tuple[str, list[object]]]
) -> rpc.FilterStep:
    """The step whose chain is the first blocks of the test chain, with no safe or final block."""
    blocks = replay_chain().blocks[:length]
    head = block_hash(blocks[-1])
    return rpc.FilterStep(
        blocks=blocks,
        forkchoice=(head, bytes(32), bytes(32)),
        arrivals=arrivals,
        requests=[request_text(method, params) for method, params in requests],
    )


def _answers(steps: list[rpc.FilterStep]) -> list[list[dict[str, Any]]]:
    chain = replay_chain()
    responses = rpc.serve_filters(
        chain.config, chain.state, chain.network_id, steps, check_seal=False
    )
    return [[as_object(parse(text)) for text in step if text is not None] for step in responses]


def test_filters_across_a_reorg() -> None:
    """A poll reports the logs of the blocks that left as removed, and then those that came back."""
    full = len(replay_chain().blocks)
    # Blocks 58 to 60 leave in the shorter chain, and 58 and 59 hold one and five logs.
    log_filter = {"fromBlock": "0x3a"}
    install, removed, added = _answers(
        [
            _step(
                full,
                [],
                [
                    ("eth_newFilter", [log_filter]),
                    ("eth_newBlockFilter", []),
                    ("eth_newPendingTransactionFilter", []),
                    ("eth_getLogs", [log_filter]),
                ],
            ),
            _step(
                full - 3,
                [_FIRST],
                [
                    ("eth_getFilterChanges", ["0x0"]),
                    ("eth_getFilterChanges", ["0x1"]),
                    ("eth_getFilterChanges", ["0x2"]),
                    ("eth_getFilterLogs", ["0x0"]),
                    ("eth_getLogs", [log_filter]),
                ],
            ),
            _step(
                full,
                [_FIRST, _SECOND],
                [
                    ("eth_getFilterChanges", ["0x0"]),
                    ("eth_getFilterChanges", ["0x1"]),
                    ("eth_getFilterChanges", ["0x2"]),
                    ("eth_getFilterChanges", ["0x0"]),
                    ("eth_uninstallFilter", ["0x2"]),
                    ("eth_uninstallFilter", ["0x2"]),
                    ("eth_getFilterChanges", ["0x2"]),
                    ("eth_getFilterLogs", ["0x1"]),
                ],
            ),
        ]
    )
    # Each install returns a fresh identifier.
    assert [answer["result"] for answer in install[:3]] == ["0x0", "0x1", "0x2"]
    logs = install[3]["result"]
    assert len(logs) == 6
    assert all(log["removed"] is False for log in logs)
    # The shorter chain: the logs of the blocks that left, as removed, and nothing new.
    assert removed[0]["result"] == [{**log, "removed": True} for log in logs]
    assert removed[1]["result"] == []
    assert removed[2]["result"] == ["0x" + _FIRST.hex()]
    # The logs of the filter are those of the same query, here past the head.
    assert removed[3]["error"] == removed[4]["error"]
    # The full chain again: the same logs, now added, and the three blocks that entered.
    hashes = ["0x" + block_hash(block).hex() for block in replay_chain().blocks[full - 3 :]]
    assert added[0]["result"] == logs
    assert added[1]["result"] == hashes
    assert added[2]["result"] == ["0x" + _SECOND.hex()]
    # A second poll with no change reports nothing.
    assert added[3]["result"] == []
    # The first uninstall finds the filter, the second does not, and its identifier is unknown.
    assert added[4]["result"] is True
    assert added[5]["result"] is False
    assert added[6]["error"]["code"] == -32001
    # A block filter has no logs.
    assert added[7]["error"]["code"] == -32001
