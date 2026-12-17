"""The filters of a node across a reorg, polled through a sequence of chains."""

import json
from typing import Any

from ethlib.execution import blocks, rpc
from ethlib.serialization import rlp
from json_values import as_object, parse
from rlp_items import as_list

from .chain import block_hash, replay_chain, request_text

# Pool arrivals: hashes the node reports, which no block needs to hold.
_EARLY = bytes([3]) * 32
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
            # An arrival before the install is never reported.
            _step(
                full,
                [_EARLY],
                [
                    ("eth_newFilter", [log_filter]),
                    ("eth_newBlockFilter", []),
                    ("eth_newPendingTransactionFilter", []),
                    ("eth_getLogs", [log_filter]),
                    ("eth_newFilter", [{"fromBlock": "0x3b"}]),
                    ("eth_newFilter", [{"fromBlock": "0x3a", "toBlock": "0x3a"}]),
                ],
            ),
            _step(
                full - 3,
                [_EARLY, _FIRST],
                [
                    ("eth_getFilterChanges", ["0x0"]),
                    ("eth_getFilterChanges", ["0x1"]),
                    ("eth_getFilterChanges", ["0x2"]),
                    ("eth_getFilterLogs", ["0x0"]),
                    ("eth_getLogs", [log_filter]),
                    ("eth_getFilterChanges", ["0x3"]),
                    ("eth_getFilterChanges", ["0x4"]),
                ],
            ),
            _step(
                full,
                [_EARLY, _FIRST, _SECOND],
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
    # A number bound leaves out the blocks beyond it: block 58 holds the first log.
    assert [answer["result"] for answer in install[4:]] == ["0x3", "0x4"]
    assert removed[5]["result"] == [{**log, "removed": True} for log in logs[1:]]
    assert removed[6]["result"] == [{**log, "removed": True} for log in logs[:1]]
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


def _sibling(block: rpc.ChainBlock) -> rpc.ChainBlock:
    """The same block with other extra data, so another hash at the same height."""
    fork, raw = block
    item = as_list(rlp.decode(raw))
    header = as_list(item[0])
    # The extra data is the thirteenth field of the header.
    header[12] = b"sibling"
    item[0] = header
    return (fork, rlp.encode(item))


def _chain_step(
    chain: list[rpc.ChainBlock], requests: list[tuple[str, list[object]]]
) -> rpc.FilterStep:
    return rpc.FilterStep(
        blocks=chain,
        forkchoice=(block_hash(chain[-1]), bytes(32), bytes(32)),
        arrivals=[],
        requests=[request_text(method, params) for method, params in requests],
    )


def test_filters_across_a_sibling() -> None:
    """A reorg to a sibling block reports its old logs as removed, then its new logs as added."""
    blocks = list(replay_chain().blocks)
    # Block 59 holds five logs; its sibling holds the same logs under another block hash.
    old, new = blocks[:60], [*blocks[:59], _sibling(blocks[59])]
    old_hash = "0x" + block_hash(old[-1]).hex()
    since = {"fromBlock": "0x3b"}
    install, poll = _answers(
        [
            _chain_step(
                old,
                [
                    ("eth_newFilter", [since]),
                    ("eth_newFilter", [{"blockHash": old_hash}]),
                    # The tag earliest fixes the last bound at block 0, so this range reads none.
                    ("eth_newFilter", [{"fromBlock": "0x3b", "toBlock": "earliest"}]),
                    # A failed install changes no filter, so the next one takes identifier 3.
                    ("eth_newFilter", ["0x1"]),
                    ("eth_newBlockFilter", []),
                    ("eth_getLogs", [since]),
                    ("eth_getFilterLogs", ["0x0"]),
                ],
            ),
            _chain_step(
                new,
                [
                    ("eth_getFilterChanges", ["0x0"]),
                    ("eth_getFilterChanges", ["0x1"]),
                    ("eth_getFilterChanges", ["0x2"]),
                    ("eth_getFilterChanges", ["0x3"]),
                    ("eth_getLogs", [since]),
                ],
            ),
        ]
    )
    assert [answer["result"] for answer in install[:3]] == ["0x0", "0x1", "0x2"]
    assert install[3]["error"]["code"] == -32602
    assert install[4]["result"] == "0x3"
    left, entered = install[5]["result"], poll[4]["result"]
    assert len(left) == len(entered) == 5
    assert {log["blockHash"] for log in left} == {old_hash}
    # The logs of a log filter are those of the same query.
    assert install[6]["result"] == left
    assert {log["blockHash"] for log in entered} == {"0x" + block_hash(new[-1]).hex()}
    # One poll: the removed logs first, then the added ones.
    assert poll[0]["result"] == [{**log, "removed": True} for log in left] + entered
    # The hash filter reads only the block of its hash.
    assert poll[1]["result"] == [{**log, "removed": True} for log in left]
    assert poll[2]["result"] == []
    assert poll[3]["result"] == ["0x" + block_hash(new[-1]).hex()]


def _lone_block(number: int) -> rpc.ChainBlock:
    """An empty block of the given number, with no block before it in the view."""
    genesis = blocks.genesis_block(
        "dencun",
        rlp.encode([]),
        timestamp=100,
        coinbase=bytes(20),
        difficulty=0,
        gas_limit=30000000,
        extra_data=b"",
        mix_hash=bytes(32),
        nonce=bytes(8),
    )
    item = as_list(rlp.decode(genesis))
    header = as_list(item[0])
    # The parent hash is the first field of the header, and the number the ninth.
    header[0] = bytes([0x11]) * 32
    header[8] = number.to_bytes(1, "big")
    item[0] = header
    return ("dencun", rlp.encode(item))


def test_filters_across_pruned_views() -> None:
    """A block below the lowest block of the earlier view does not enter, and notifications run."""
    config = {
        "chainId": 1,
        "depositContractAddress": "0x" + "00" * 20,
        "activations": [["dencun", "block", 0]],
    }
    notification = json.dumps({"jsonrpc": "2.0", "method": "eth_newBlockFilter", "params": []})
    later, earlier = _lone_block(101), _lone_block(100)
    first, second = rpc.serve_filters(
        config,
        rlp.encode([]),
        1,
        [
            rpc.FilterStep(
                blocks=[later],
                forkchoice=(block_hash(later), bytes(32), bytes(32)),
                arrivals=[],
                requests=[notification, request_text("eth_newBlockFilter", [])],
            ),
            rpc.FilterStep(
                blocks=[earlier],
                forkchoice=(block_hash(earlier), bytes(32), bytes(32)),
                arrivals=[],
                requests=[
                    request_text("eth_getFilterChanges", ["0x0"]),
                    request_text("eth_getFilterChanges", ["0x1"]),
                ],
            ),
        ],
        check_seal=False,
    )
    # The notification gets no response, but it installs filter 0.
    assert first[0] is None
    assert as_object(parse(first[1] or ""))["result"] == "0x1"
    # Block 100 is below block 101, the lowest block of the view of the install, so it is pruned.
    for text in second:
        assert as_object(parse(text or ""))["result"] == []
